//! Zero-dependency, `#![forbid(unsafe_code)]` terminal I/O driver backing
//! KikkoScript's `std.term` TUI capability (`Host::with_posix_term` and
//! deterministic `Host::with_term_driver` / [`MockTermDriver`]).
//!
//! Uses POSIX `stty -g` / `stty -icanon -echo -isig -ixon -ixoff min 0 time 1`
//! / `stty size` (preserving `OPOST`/`ONLCR` so `\n` renders cleanly on Linux
//! virtual terminals) with guaranteed RAII `Drop` restoration, a cleanly
//! stoppable stdin reader feeding a bounded `mpsc` byte channel for exact
//! `read_event(timeout_ms)` semantics (including `-1` blocking wait and
//! periodic resize detection), and a zero-dependency UTF-8 + ANSI CSI / SS3 /
//! Alt / Ctrl key decoder.

use std::{
    collections::VecDeque,
    fmt,
    io::{self, IsTerminal, Read, Write},
    process::Command,
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc::{self, Receiver, RecvTimeoutError, TryRecvError},
        Arc, Condvar, Mutex,
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

pub use crate::kernel::{TermEvent, TermKey};

/// Thin, boxed `Send + Sync` error returned by [`TermDriver`] operations.
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::box_collection)] // Keeps `TermError` thin (<= 8 bytes).
pub struct TermError(Box<String>);

const _: () = assert!(core::mem::size_of::<TermError>() <= 8);

impl TermError {
    pub fn new(message: impl Into<String>) -> Self {
        TermError(Box::new(message.into()))
    }

    pub fn message(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for TermError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for TermError {}

impl From<String> for TermError {
    fn from(s: String) -> Self {
        TermError::new(s)
    }
}

impl From<&str> for TermError {
    fn from(s: &str) -> Self {
        TermError::new(s)
    }
}

/// Pluggable terminal backend trait for `std.term` effects (`#![forbid(unsafe_code)]`).
pub trait TermDriver: Send {
    fn enter_raw(&mut self) -> Result<(), TermError>;
    fn exit_raw(&mut self) -> Result<(), TermError>;
    fn enter_alt(&mut self) -> Result<(), TermError>;
    fn exit_alt(&mut self) -> Result<(), TermError>;
    fn hide_cursor(&mut self) -> Result<(), TermError>;
    fn show_cursor(&mut self) -> Result<(), TermError>;
    fn size(&mut self) -> Result<(i64, i64), TermError>;
    fn write(&mut self, data: &str) -> Result<(), TermError>;
    fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, TermError>;
}

impl<T: TermDriver + ?Sized> TermDriver for &mut T {
    fn enter_raw(&mut self) -> Result<(), TermError> {
        (**self).enter_raw()
    }
    fn exit_raw(&mut self) -> Result<(), TermError> {
        (**self).exit_raw()
    }
    fn enter_alt(&mut self) -> Result<(), TermError> {
        (**self).enter_alt()
    }
    fn exit_alt(&mut self) -> Result<(), TermError> {
        (**self).exit_alt()
    }
    fn hide_cursor(&mut self) -> Result<(), TermError> {
        (**self).hide_cursor()
    }
    fn show_cursor(&mut self) -> Result<(), TermError> {
        (**self).show_cursor()
    }
    fn size(&mut self) -> Result<(i64, i64), TermError> {
        (**self).size()
    }
    fn write(&mut self, data: &str) -> Result<(), TermError> {
        (**self).write(data)
    }
    fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, TermError> {
        (**self).read_event(timeout_ms)
    }
}

/// Deterministic in-memory [`TermDriver`] for headless TUI unit testing.
#[derive(Debug, Default)]
pub struct MockTermDriver {
    pub cols: i64,
    pub rows: i64,
    pub raw_mode: bool,
    pub alt_screen: bool,
    pub cursor_hidden: bool,
    pub frames: Vec<String>,
    pub events: VecDeque<TermEvent>,
}

impl MockTermDriver {
    pub fn new(cols: i64, rows: i64, events: impl IntoIterator<Item = TermEvent>) -> Self {
        Self {
            cols,
            rows,
            raw_mode: false,
            alt_screen: false,
            cursor_hidden: false,
            frames: Vec::new(),
            events: events.into_iter().collect(),
        }
    }
}

impl TermDriver for MockTermDriver {
    fn enter_raw(&mut self) -> Result<(), TermError> {
        self.raw_mode = true;
        Ok(())
    }

    fn exit_raw(&mut self) -> Result<(), TermError> {
        self.raw_mode = false;
        Ok(())
    }

    fn enter_alt(&mut self) -> Result<(), TermError> {
        self.alt_screen = true;
        Ok(())
    }

    fn exit_alt(&mut self) -> Result<(), TermError> {
        self.alt_screen = false;
        Ok(())
    }

    fn hide_cursor(&mut self) -> Result<(), TermError> {
        self.cursor_hidden = true;
        Ok(())
    }

    fn show_cursor(&mut self) -> Result<(), TermError> {
        self.cursor_hidden = false;
        Ok(())
    }

    fn size(&mut self) -> Result<(i64, i64), TermError> {
        Ok((self.cols, self.rows))
    }

    fn write(&mut self, data: &str) -> Result<(), TermError> {
        self.frames.push(data.to_string());
        Ok(())
    }

    fn read_event(&mut self, _timeout_ms: i64) -> Result<TermEvent, TermError> {
        Ok(self.events.pop_front().unwrap_or(TermEvent::Eof))
    }
}

const RESIZE_POLL_INTERVAL: Duration = Duration::from_millis(200);
const READ_SLICE_DURATION: Duration = Duration::from_millis(100);
const READER_STOP_TIMEOUT: Duration = Duration::from_millis(300);

struct SignalOnDrop(Arc<(Mutex<bool>, Condvar)>);

impl Drop for SignalOnDrop {
    fn drop(&mut self) {
        let (lock, cvar) = &*self.0;
        let mut done = lock.lock().unwrap_or_else(|e| e.into_inner());
        *done = true;
        cvar.notify_all();
    }
}

enum ByteWait {
    Byte(u8),
    Eof,
    Timeout,
}

fn check_tty_raw_precondition(is_tty: bool, in_raw: bool) -> Result<(), TermError> {
    if is_tty && !in_raw {
        return Err(TermError::new(
            "Term-Read-Event on a TTY requires Term-Enter-Raw first",
        ));
    }
    Ok(())
}

/// Pure safe-Rust POSIX terminal driver backed by `stty` + `mpsc` byte pump +
/// ANSI CSI/SS3/UTF-8 decoder, with RAII `Drop` cleanup guaranteeing terminal
/// restoration and bounded reader shutdown even on panics or early exits.
pub struct PosixTermDriver {
    saved_stty: Option<String>,
    in_raw: bool,
    in_alt: bool,
    cursor_hidden: bool,
    rx: Option<Receiver<Option<u8>>>,
    stop: Option<Arc<AtomicBool>>,
    vtime_raw: Arc<AtomicBool>,
    reader_done: Option<Arc<(Mutex<bool>, Condvar)>>,
    reader_handle: Option<JoinHandle<()>>,
    last_size: Option<(i64, i64)>,
    last_size_poll: Option<Instant>,
    buf: VecDeque<u8>,
}

impl fmt::Debug for PosixTermDriver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PosixTermDriver")
            .field("in_raw", &self.in_raw)
            .field("in_alt", &self.in_alt)
            .field("cursor_hidden", &self.cursor_hidden)
            .field("reader_started", &self.rx.is_some())
            .field("last_size", &self.last_size)
            .field("buffered_bytes", &self.buf.len())
            .finish_non_exhaustive()
    }
}

impl Default for PosixTermDriver {
    fn default() -> Self {
        Self::new()
    }
}

impl PosixTermDriver {
    pub fn new() -> Self {
        Self {
            saved_stty: None,
            in_raw: false,
            in_alt: false,
            cursor_hidden: false,
            rx: None,
            stop: None,
            vtime_raw: Arc::new(AtomicBool::new(false)),
            reader_done: None,
            reader_handle: None,
            last_size: None,
            last_size_poll: None,
            buf: VecDeque::new(),
        }
    }

    fn ensure_reader(&mut self) -> Result<(), TermError> {
        if self.rx.is_some() {
            return Ok(());
        }
        // Refuse to spawn a background stdin reader on a live canonical TTY:
        // canonical `read(0)` blocks with `MAX_SCHEDULE_TIMEOUT` and on Linux
        // is not woken by a later `stty min 0 time 1`.
        check_tty_raw_precondition(io::stdin().is_terminal(), self.in_raw)?;
        const MAX_TERM_INPUT_QUEUE: usize = 4096;
        let (tx, rx) = mpsc::sync_channel::<Option<u8>>(MAX_TERM_INPUT_QUEUE);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_flag = Arc::clone(&stop);
        let vtime_flag = Arc::clone(&self.vtime_raw);
        let done = Arc::new((Mutex::new(false), Condvar::new()));
        let done_signal = Arc::clone(&done);
        let handle = thread::Builder::new()
            .name("kk-term-stdin".to_string())
            .spawn(move || {
                // Declared first so Drop notifies waiters only AFTER `stdin`
                // (`StdinLock`) and `tx` have been released.
                let _done_guard = SignalOnDrop(done_signal);
                let tx = tx;
                let is_tty = io::stdin().is_terminal();
                let mut stdin = io::stdin().lock();
                let mut byte = [0u8; 1];
                let mut fast_zero_reads = 0u8;
                loop {
                    if stop_flag.load(Ordering::Acquire) {
                        break;
                    }
                    let started = Instant::now();
                    match stdin.read(&mut byte) {
                        Ok(0) => {
                            if stop_flag.load(Ordering::Acquire) {
                                break;
                            }
                            if is_tty && vtime_flag.load(Ordering::Acquire) {
                                if !io::stdin().is_terminal() {
                                    let _ = tx.send(None);
                                    break;
                                }
                                // In POSIX `min 0 time 1` mode, VTIME ticks elapse ~100 ms.
                                // Repeated near-instant `Ok(0)` returns indicate a hung-up
                                // PTY on BSD/macOS rather than a VTIME poll timeout.
                                if started.elapsed() < Duration::from_millis(15) {
                                    fast_zero_reads = fast_zero_reads.saturating_add(1);
                                    if fast_zero_reads >= 8 {
                                        let _ = tx.send(None);
                                        break;
                                    }
                                } else {
                                    fast_zero_reads = 0;
                                }
                                continue;
                            }
                            let _ = tx.send(None);
                            break;
                        }
                        Ok(_) => {
                            fast_zero_reads = 0;
                            if tx.send(Some(byte[0])).is_err() {
                                break;
                            }
                        }
                        Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                        Err(_) => {
                            let _ = tx.send(None);
                            break;
                        }
                    }
                }
            })
            .map_err(|e| TermError::new(format!("Unable to spawn terminal stdin reader: {}", e)))?;
        self.rx = Some(rx);
        self.stop = Some(stop);
        self.reader_done = Some(done);
        self.reader_handle = Some(handle);
        Ok(())
    }

    /// Signals the background stdin reader thread to stop, drops the channel
    /// receiver to unblock any pending send, and when `wait_for_exit` is `true`
    /// waits up to `timeout` on the completion condvar before joining. If the
    /// thread has not signaled exit before `timeout` (for example if a child
    /// altered TTY mode to a blocking read), detaches cleanly without blocking.
    fn stop_reader_with_timeout(&mut self, wait_for_exit: bool, timeout: Duration) -> bool {
        if let Some(stop) = self.stop.take() {
            stop.store(true, Ordering::Release);
        }
        // Drop receiver before waiting so a full bounded channel never deadlocks shutdown.
        self.rx.take();
        self.buf.clear();
        let done_signal = self.reader_done.take();
        let Some(handle) = self.reader_handle.take() else {
            return true;
        };
        if !wait_for_exit {
            if handle.is_finished() {
                let _ = handle.join();
                return true;
            }
            return false;
        }
        let mut exited = handle.is_finished();
        if !exited {
            if let Some(done_pair) = done_signal {
                let (lock, cvar) = &*done_pair;
                let deadline = Instant::now() + timeout;
                let mut done = lock.lock().unwrap_or_else(|e| e.into_inner());
                while !*done {
                    let now = Instant::now();
                    if now >= deadline {
                        break;
                    }
                    let (guard, wait_res) = cvar
                        .wait_timeout(done, deadline.saturating_duration_since(now))
                        .unwrap_or_else(|e| e.into_inner());
                    done = guard;
                    if wait_res.timed_out() {
                        break;
                    }
                }
                exited = *done;
            }
        }
        if exited || handle.is_finished() {
            let _ = handle.join();
            true
        } else {
            false
        }
    }

    fn stop_reader(&mut self, wait_for_exit: bool) -> bool {
        self.stop_reader_with_timeout(wait_for_exit, READER_STOP_TIMEOUT)
    }

    fn next_byte(&mut self, deadline: Option<Instant>) -> Result<ByteWait, TermError> {
        if let Some(b) = self.buf.pop_front() {
            return Ok(ByteWait::Byte(b));
        }
        self.ensure_reader()?;
        let Some(ref rx) = self.rx else {
            return Ok(ByteWait::Eof);
        };
        match deadline {
            None => match rx.recv() {
                Ok(Some(b)) => Ok(ByteWait::Byte(b)),
                Ok(None) | Err(_) => Ok(ByteWait::Eof),
            },
            Some(dl) => {
                let now = Instant::now();
                if now >= dl {
                    return match rx.try_recv() {
                        Ok(Some(b)) => Ok(ByteWait::Byte(b)),
                        Ok(None) | Err(TryRecvError::Disconnected) => Ok(ByteWait::Eof),
                        Err(TryRecvError::Empty) => Ok(ByteWait::Timeout),
                    };
                }
                match rx.recv_timeout(dl.saturating_duration_since(now)) {
                    Ok(Some(b)) => Ok(ByteWait::Byte(b)),
                    Ok(None) | Err(RecvTimeoutError::Disconnected) => Ok(ByteWait::Eof),
                    Err(RecvTimeoutError::Timeout) => Ok(ByteWait::Timeout),
                }
            }
        }
    }

    fn exit_raw_with<F>(&mut self, run_stty: F) -> Result<(), TermError>
    where
        F: FnMut(&[&str]) -> Result<String, String>,
    {
        if !self.in_raw {
            return Ok(());
        }
        // Wait bounded time (<= 300 ms) for `kk-term-stdin` to exit and release
        // `io::stdin().lock()` while `VTIME = 1` is active, then unconditionally
        // restore `stty` even if the reader timed out so the terminal is never
        // left stuck in `-isig` raw mode.
        let _ = self.stop_reader(true);
        self.vtime_raw.store(false, Ordering::Release);
        let res = restore_stty_with_fallback(self.saved_stty.as_deref(), run_stty);
        self.in_raw = false;
        res.map_err(TermError::from)
    }

    fn query_stty_size() -> Result<(i64, i64), String> {
        let out = Self::run_stty(&["size"])?;
        parse_stty_size(&out).ok_or_else(|| format!("Malformed `stty size` output: {}", out))
    }

    fn poll_resize_if_due(&mut self) -> Option<(i64, i64)> {
        if !self.in_raw && !io::stdin().is_terminal() {
            return None;
        }
        if let Some(last_poll) = self.last_size_poll {
            if last_poll.elapsed() < RESIZE_POLL_INTERVAL {
                return None;
            }
        }
        self.last_size_poll = Some(Instant::now());
        let current = Self::query_stty_size().ok()?;
        detect_size_change(&mut self.last_size, current)
    }

    fn write_stdout(s: &str) -> Result<(), String> {
        if s.len() > crate::kernel::MAX_EXEC_OUTPUT_BYTES {
            return Err(format!(
                "Term-Write output exceeded maximum limit of {} bytes",
                crate::kernel::MAX_EXEC_OUTPUT_BYTES
            ));
        }
        let mut out = io::stdout().lock();
        out.write_all(s.as_bytes())
            .and_then(|()| out.flush())
            .map_err(|e| format!("Terminal write error: {}", e))
    }

    fn resolve_stty_path() -> Result<std::path::PathBuf, String> {
        for fixed in [
            "/bin/stty",
            "/usr/bin/stty",
            "/run/current-system/sw/bin/stty",
        ] {
            let p = std::path::Path::new(fixed);
            if p.is_file() {
                return Ok(p.to_path_buf());
            }
        }
        crate::host_os::os_which("stty")
            .map(std::path::PathBuf::from)
            .ok_or_else(|| "Unable to locate `stty` executable".to_string())
    }

    fn run_stty(args: &[&str]) -> Result<String, String> {
        let stty_bin = Self::resolve_stty_path()?;
        let out = Command::new(stty_bin)
            .args(args)
            .env_clear()
            .stdin(std::process::Stdio::inherit())
            .output()
            .map_err(|e| format!("Unable to invoke `stty`: {}", e))?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            return Err(format!("`stty {:?}` failed: {}", args, stderr.trim()));
        }
        Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
    }
}

fn restore_stty_with_fallback<F>(saved_stty: Option<&str>, mut run: F) -> Result<(), String>
where
    F: FnMut(&[&str]) -> Result<String, String>,
{
    if let Some(saved) = saved_stty {
        match run(&[saved]) {
            Ok(_) => Ok(()),
            Err(saved_err) => run(&["sane"]).map(|_| ()).map_err(|sane_err| {
                format!("{}; fallback `stty sane` failed: {}", saved_err, sane_err)
            }),
        }
    } else {
        run(&["sane"]).map(|_| ())
    }
}

impl Drop for PosixTermDriver {
    fn drop(&mut self) {
        if self.cursor_hidden {
            let _ = Self::write_stdout("\x1B[?25h");
            self.cursor_hidden = false;
        }
        if self.in_alt {
            let _ = Self::write_stdout("\x1B[?1049l");
            self.in_alt = false;
        }
        if self.in_raw {
            let _ = self.exit_raw_with(Self::run_stty);
        } else {
            let _ = self.stop_reader(false);
        }
    }
}

impl TermDriver for PosixTermDriver {
    fn enter_raw(&mut self) -> Result<(), TermError> {
        if self.in_raw {
            return Ok(());
        }
        let saved = Self::run_stty(&["-g"])?;
        // Preserve `OPOST`/`ONLCR` so bare `\n` does not stair-step on Linux VTs,
        // while `min 0 time 1` (100 ms VTIME) lets `kk-term-stdin` check `stop`
        // and exit cleanly on `exit_raw()` / `Drop` without `unsafe` `poll(2)`.
        Self::run_stty(&[
            "-icanon", "-echo", "-isig", "-ixon", "-ixoff", "min", "0", "time", "1",
        ])?;
        self.saved_stty = Some(saved);
        self.in_raw = true;
        self.vtime_raw.store(true, Ordering::Release);
        if let Ok(sz) = Self::query_stty_size() {
            self.last_size = Some(sz);
            self.last_size_poll = Some(Instant::now());
        }
        Ok(())
    }

    fn exit_raw(&mut self) -> Result<(), TermError> {
        self.exit_raw_with(Self::run_stty)
    }

    fn enter_alt(&mut self) -> Result<(), TermError> {
        if !self.in_alt {
            Self::write_stdout("\x1B[?1049h")?;
            self.in_alt = true;
        }
        Ok(())
    }

    fn exit_alt(&mut self) -> Result<(), TermError> {
        if self.in_alt {
            Self::write_stdout("\x1B[?1049l")?;
            self.in_alt = false;
        }
        Ok(())
    }

    fn hide_cursor(&mut self) -> Result<(), TermError> {
        if !self.cursor_hidden {
            Self::write_stdout("\x1B[?25l")?;
            self.cursor_hidden = true;
        }
        Ok(())
    }

    fn show_cursor(&mut self) -> Result<(), TermError> {
        if self.cursor_hidden {
            Self::write_stdout("\x1B[?25h")?;
            self.cursor_hidden = false;
        }
        Ok(())
    }

    fn size(&mut self) -> Result<(i64, i64), TermError> {
        if let Ok((cols, rows)) = Self::query_stty_size() {
            self.last_size = Some((cols, rows));
            self.last_size_poll = Some(Instant::now());
            return Ok((cols, rows));
        }
        let cols = std::env::var("COLUMNS")
            .ok()
            .and_then(|s| s.parse::<i64>().ok())
            .filter(|&n| n > 0)
            .unwrap_or(80);
        let rows = std::env::var("LINES")
            .ok()
            .and_then(|s| s.parse::<i64>().ok())
            .filter(|&n| n > 0)
            .unwrap_or(24);
        self.last_size = Some((cols, rows));
        self.last_size_poll = Some(Instant::now());
        Ok((cols, rows))
    }

    fn write(&mut self, data: &str) -> Result<(), TermError> {
        Self::write_stdout(data).map_err(TermError::from)
    }

    fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, TermError> {
        if timeout_ms < -1 {
            return Err(TermError::new(
                "Term-Read-Event timeout-ms must be -1 (blocking) or non-negative (capped at 60000 ms)",
            ));
        }
        let overall_deadline = if timeout_ms == -1 {
            None
        } else {
            Some(Instant::now() + Duration::from_millis(timeout_ms.min(60_000) as u64))
        };

        if self.buf.is_empty() {
            self.ensure_reader()?;
            if let Some((cols, rows)) = self.poll_resize_if_due() {
                return Ok(TermEvent::Resize(cols, rows));
            }
        }

        let first = loop {
            let now = Instant::now();
            let slice_dl = match overall_deadline {
                None => now + READ_SLICE_DURATION,
                Some(dl) => dl.min(now + READ_SLICE_DURATION),
            };
            match self.next_byte(Some(slice_dl))? {
                ByteWait::Byte(b) => break b,
                ByteWait::Eof => return Ok(TermEvent::Eof),
                ByteWait::Timeout => {
                    if let Some((cols, rows)) = self.poll_resize_if_due() {
                        return Ok(TermEvent::Resize(cols, rows));
                    }
                    if let Some(dl) = overall_deadline {
                        if Instant::now() >= dl {
                            return Ok(TermEvent::Timeout);
                        }
                    }
                }
            }
        };

        if first == 0x1B {
            // Brief 25ms escape-sequence disambiguation window (ESC key vs CSI/SS3/Alt).
            let esc_dl = Some(Instant::now() + Duration::from_millis(25));
            let second = match self.next_byte(esc_dl) {
                Ok(ByteWait::Byte(b)) => b,
                _ => return Ok(TermEvent::Key(TermKey::Esc)),
            };
            let mut seq = vec![0x1B, second];
            if second == b'[' || second == b'O' {
                while seq.len() < 16 {
                    let b = match self.next_byte(esc_dl) {
                        Ok(ByteWait::Byte(b)) => b,
                        _ => break,
                    };
                    seq.push(b);
                    if (0x40..=0x7E).contains(&b) {
                        break;
                    }
                }
            }
            return Ok(TermEvent::Key(decode_escape_sequence(&seq)));
        }

        // Multi-byte UTF-8 lead byte
        let utf8_len = utf8_char_len(first);
        if utf8_len > 1 {
            let mut bytes = vec![first];
            let utf_dl = Some(Instant::now() + Duration::from_millis(25));
            for _ in 1..utf8_len {
                match self.next_byte(utf_dl) {
                    Ok(ByteWait::Byte(b)) => bytes.push(b),
                    _ => break,
                }
            }
            if let Ok(s) = std::str::from_utf8(&bytes) {
                return Ok(TermEvent::Key(TermKey::Char(s.to_string())));
            }
            return Ok(TermEvent::Key(TermKey::Unknown(format!("{:02X?}", bytes))));
        }

        Ok(TermEvent::Key(decode_single_byte(first)))
    }
}

/// Parses `stty size` output (`"<rows> <cols>"`) into `(cols, rows)`.
fn parse_stty_size(out: &str) -> Option<(i64, i64)> {
    let mut parts = out.split_whitespace();
    let rows = parts.next()?.parse::<i64>().ok()?;
    let cols = parts.next()?.parse::<i64>().ok()?;
    if parts.next().is_some() || cols <= 0 || rows <= 0 {
        return None;
    }
    Some((cols, rows))
}

/// Compares `current` terminal dimensions against `last`, updating `last` and
/// returning `Some(current)` only when a previously observed size changed.
fn detect_size_change(
    last: &mut Option<(i64, i64)>,
    current: (i64, i64),
) -> Option<(i64, i64)> {
    match *last {
        Some(prev) if prev != current => {
            *last = Some(current);
            Some(current)
        }
        Some(_) => None,
        None => {
            *last = Some(current);
            None
        }
    }
}

#[inline]
fn utf8_char_len(first: u8) -> usize {
    if first & 0x80 == 0 {
        1
    } else if first & 0xE0 == 0xC0 {
        2
    } else if first & 0xF0 == 0xE0 {
        3
    } else if first & 0xF8 == 0xF0 {
        4
    } else {
        1
    }
}

/// Decodes a single non-ESC ASCII/control byte into a [`TermKey`].
pub fn decode_single_byte(b: u8) -> TermKey {
    match b {
        b'\r' | b'\n' => TermKey::Enter,
        b'\t' => TermKey::Tab,
        0x7F | 0x08 => TermKey::Backspace,
        0x01..=0x1A => {
            let ch = (b'a' + (b - 1)) as char;
            TermKey::Ctrl(ch.to_string())
        }
        0x20..=0x7E => TermKey::Char((b as char).to_string()),
        other => TermKey::Unknown(format!("0x{:02X}", other)),
    }
}

/// Decodes an ANSI escape sequence (`ESC ...`) into a [`TermKey`].
pub fn decode_escape_sequence(seq: &[u8]) -> TermKey {
    match seq {
        [0x1B] => TermKey::Esc,
        [0x1B, b'[', b'A'] | [0x1B, b'O', b'A'] => TermKey::Up,
        [0x1B, b'[', b'B'] | [0x1B, b'O', b'B'] => TermKey::Down,
        [0x1B, b'[', b'C'] | [0x1B, b'O', b'C'] => TermKey::Right,
        [0x1B, b'[', b'D'] | [0x1B, b'O', b'D'] => TermKey::Left,
        [0x1B, b'[', b'H'] | [0x1B, b'O', b'H'] | [0x1B, b'[', b'1', b'~'] => TermKey::Home,
        [0x1B, b'[', b'F'] | [0x1B, b'O', b'F'] | [0x1B, b'[', b'4', b'~'] => TermKey::End,
        [0x1B, b'[', b'Z'] => TermKey::Backtab,
        [0x1B, b'[', b'3', b'~'] => TermKey::Delete,
        [0x1B, b'[', b'5', b'~'] => TermKey::PageUp,
        [0x1B, b'[', b'6', b'~'] => TermKey::PageDown,
        [0x1B, b'O', b'P'] => TermKey::F(1),
        [0x1B, b'O', b'Q'] => TermKey::F(2),
        [0x1B, b'O', b'R'] => TermKey::F(3),
        [0x1B, b'O', b'S'] => TermKey::F(4),
        [0x1B, b'[', b'1', b'5', b'~'] => TermKey::F(5),
        [0x1B, b'[', b'1', b'7', b'~'] => TermKey::F(6),
        [0x1B, b'[', b'1', b'8', b'~'] => TermKey::F(7),
        [0x1B, b'[', b'1', b'9', b'~'] => TermKey::F(8),
        [0x1B, b'[', b'2', b'0', b'~'] => TermKey::F(9),
        [0x1B, b'[', b'2', b'1', b'~'] => TermKey::F(10),
        [0x1B, b'[', b'2', b'3', b'~'] => TermKey::F(11),
        [0x1B, b'[', b'2', b'4', b'~'] => TermKey::F(12),
        [0x1B, b] if (0x20..=0x7E).contains(b) => TermKey::Alt((*b as char).to_string()),
        other => TermKey::Unknown(String::from_utf8_lossy(other).into_owned()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_ascii_ctrl_alt_csi_and_ss3_keys() {
        assert_eq!(decode_single_byte(b'q'), TermKey::Char("q".into()));
        assert_eq!(decode_single_byte(b'\r'), TermKey::Enter);
        assert_eq!(decode_single_byte(0x03), TermKey::Ctrl("c".into()));
        assert_eq!(decode_single_byte(0x7F), TermKey::Backspace);
        assert_eq!(decode_escape_sequence(b"\x1B[A"), TermKey::Up);
        assert_eq!(decode_escape_sequence(b"\x1B[B"), TermKey::Down);
        assert_eq!(decode_escape_sequence(b"\x1B[Z"), TermKey::Backtab);
        assert_eq!(decode_escape_sequence(b"\x1B[3~"), TermKey::Delete);
        assert_eq!(decode_escape_sequence(b"\x1B[5~"), TermKey::PageUp);
        assert_eq!(decode_escape_sequence(b"\x1BOP"), TermKey::F(1));
        assert_eq!(decode_escape_sequence(b"\x1Bx"), TermKey::Alt("x".into()));
    }

    #[test]
    fn posix_driver_accepts_minus_one_and_rejects_less_than_minus_one() {
        let mut drv = PosixTermDriver::new();
        for bad in [-2, -100, i64::MIN] {
            let err = drv
                .read_event(bad)
                .expect_err("timeout_ms < -1 must be rejected");
            assert!(
                err.message().contains("-1"),
                "expected error mentioning -1, got: {}",
                err
            );
        }

        // Preload buffered input to verify `timeout_ms == -1` decodes bytes
        // cleanly without rejecting `-1` or blocking on test stdin.
        drv.buf.push_back(b'j');
        assert_eq!(
            drv.read_event(-1).expect("-1 timeout must accept buffered key"),
            TermEvent::Key(TermKey::Char("j".into()))
        );

        // Preload a CSI arrow sequence and verify `-1` decodes it intact.
        drv.buf.extend([0x1B, b'[', b'A']);
        assert_eq!(
            drv.read_event(-1).expect("-1 timeout must decode CSI sequence"),
            TermEvent::Key(TermKey::Up)
        );
    }

    #[test]
    fn mock_term_driver_accepts_minus_one_and_preserves_state() {
        let mut mock = MockTermDriver::new(
            120,
            40,
            [
                TermEvent::Key(TermKey::Char("a".into())),
                TermEvent::Resize(100, 30),
            ],
        );
        mock.enter_raw().unwrap();
        mock.enter_alt().unwrap();
        mock.hide_cursor().unwrap();
        assert!(mock.raw_mode && mock.alt_screen && mock.cursor_hidden);
        assert_eq!(mock.size().unwrap(), (120, 40));
        assert_eq!(
            mock.read_event(-1).unwrap(),
            TermEvent::Key(TermKey::Char("a".into()))
        );
        assert_eq!(mock.read_event(0).unwrap(), TermEvent::Resize(100, 30));
        assert_eq!(mock.read_event(50).unwrap(), TermEvent::Eof);
        mock.show_cursor().unwrap();
        mock.exit_alt().unwrap();
        mock.exit_raw().unwrap();
        assert!(!mock.raw_mode && !mock.alt_screen && !mock.cursor_hidden);
    }

    #[test]
    fn stty_size_parsing_and_resize_delta_detection() {
        assert_eq!(parse_stty_size("24 80"), Some((80, 24)));
        assert_eq!(parse_stty_size("  45   132 \n"), Some((132, 45)));
        assert_eq!(parse_stty_size("0 80"), None);
        assert_eq!(parse_stty_size("24 -1"), None);
        assert_eq!(parse_stty_size("24 80 extra"), None);
        assert_eq!(parse_stty_size("bad"), None);

        let mut last = None;
        // First observation establishes baseline without emitting spurious resize.
        assert_eq!(detect_size_change(&mut last, (80, 24)), None);
        assert_eq!(last, Some((80, 24)));
        // Identical size does not emit resize.
        assert_eq!(detect_size_change(&mut last, (80, 24)), None);
        // Changed dimensions emit Resize and update cached baseline.
        assert_eq!(detect_size_change(&mut last, (120, 40)), Some((120, 40)));
        assert_eq!(last, Some((120, 40)));
        assert_eq!(detect_size_change(&mut last, (120, 40)), None);
    }

    #[test]
    fn stop_reader_resets_driver_channels_cleanly() {
        let mut drv = PosixTermDriver::new();
        let (tx, rx) = mpsc::sync_channel::<Option<u8>>(4);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_clone = Arc::clone(&stop);
        let done = Arc::new((Mutex::new(false), Condvar::new()));
        let done_clone = Arc::clone(&done);
        let handle = thread::spawn(move || {
            let _done_guard = SignalOnDrop(done_clone);
            let tx = tx;
            while !stop_clone.load(Ordering::Acquire) {
                thread::sleep(Duration::from_millis(2));
            }
            drop(tx);
        });
        drv.rx = Some(rx);
        drv.stop = Some(stop.clone());
        drv.reader_done = Some(done);
        drv.reader_handle = Some(handle);
        drv.buf.push_back(b'x');

        assert!(drv.stop_reader(true));
        assert!(stop.load(Ordering::Acquire));
        assert!(drv.rx.is_none());
        assert!(drv.stop.is_none());
        assert!(drv.reader_done.is_none());
        assert!(drv.reader_handle.is_none());
        assert!(drv.buf.is_empty());
    }

    #[test]
    fn tty_read_event_precondition_rejects_canonical_tty_only() {
        let err = check_tty_raw_precondition(true, false)
            .expect_err("canonical TTY read_event must require Term-Enter-Raw first");
        assert!(
            err.message()
                .contains("Term-Read-Event on a TTY requires Term-Enter-Raw first"),
            "unexpected precondition error: {}",
            err
        );
        assert!(check_tty_raw_precondition(true, true).is_ok());
        assert!(check_tty_raw_precondition(false, false).is_ok());
        assert!(check_tty_raw_precondition(false, true).is_ok());
    }

    #[test]
    fn stop_reader_times_out_bounded_and_exit_raw_restores_stty_unconditionally() {
        let mut drv = PosixTermDriver::new();
        let (tx, rx) = mpsc::sync_channel::<Option<u8>>(4);
        let stop = Arc::new(AtomicBool::new(false));
        let done = Arc::new((Mutex::new(false), Condvar::new()));
        let done_clone = Arc::clone(&done);
        let (release_tx, release_rx) = mpsc::channel::<()>();

        // Mock reader that ignores `stop` until `release_tx` unblocks it,
        // simulating a reader blocked in a canonical kernel `read(0)`.
        let handle = thread::spawn(move || {
            let _done_guard = SignalOnDrop(done_clone);
            let _tx = tx;
            let _ = release_rx.recv();
        });

        drv.saved_stty = Some("saved-token".to_string());
        drv.in_raw = true;
        drv.vtime_raw.store(true, Ordering::Release);
        drv.rx = Some(rx);
        drv.stop = Some(stop.clone());
        drv.reader_done = Some(done);
        drv.reader_handle = Some(handle);

        let started = Instant::now();
        let mut stty_calls: Vec<Vec<String>> = Vec::new();
        drv.exit_raw_with(|args| {
            stty_calls.push(args.iter().map(|s| (*s).to_string()).collect());
            Ok(String::new())
        })
        .expect("exit_raw_with must restore stty even when reader times out");
        let elapsed = started.elapsed();

        assert!(
            elapsed >= Duration::from_millis(250) && elapsed < Duration::from_secs(2),
            "expected bounded ~300 ms teardown, took {:?}",
            elapsed
        );
        assert!(stop.load(Ordering::Acquire));
        assert!(!drv.in_raw);
        assert!(!drv.vtime_raw.load(Ordering::Acquire));
        assert!(drv.rx.is_none());
        assert!(drv.stop.is_none());
        assert!(drv.reader_done.is_none());
        assert!(drv.reader_handle.is_none());
        assert_eq!(stty_calls, vec![vec!["saved-token".to_string()]]);

        // Unblock the detached mock thread so the test exits cleanly with zero leaks.
        let _ = release_tx.send(());
    }

    #[test]
    fn restore_stty_falls_back_to_sane_when_saved_state_fails() {
        let mut calls: Vec<Vec<String>> = Vec::new();
        restore_stty_with_fallback(Some("saved-g-token"), |args| {
            calls.push(args.iter().map(|s| (*s).to_string()).collect());
            if args == ["saved-g-token"] {
                Err("saved restore failed".to_string())
            } else {
                Ok(String::new())
            }
        })
        .expect("fallback stty sane must recover cleanly");
        assert_eq!(
            calls,
            vec![vec!["saved-g-token".to_string()], vec!["sane".to_string()]]
        );

        // When both saved restore and fallback `sane` fail, error includes both causes.
        let mut both_calls: Vec<Vec<String>> = Vec::new();
        let err = restore_stty_with_fallback(Some("bad-token"), |args| {
            both_calls.push(args.iter().map(|s| (*s).to_string()).collect());
            Err(format!("failed {:?}", args))
        })
        .expect_err("double failure must return Err");
        assert_eq!(
            both_calls,
            vec![vec!["bad-token".to_string()], vec!["sane".to_string()]]
        );
        assert!(err.contains("bad-token") && err.contains("sane"));

        // When no saved state exists, goes directly to `sane`.
        let mut none_calls: Vec<Vec<String>> = Vec::new();
        restore_stty_with_fallback(None, |args| {
            none_calls.push(args.iter().map(|s| (*s).to_string()).collect());
            Ok(String::new())
        })
        .expect("None saved_stty must invoke stty sane");
        assert_eq!(none_calls, vec![vec!["sane".to_string()]]);
    }
}
