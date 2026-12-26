//! Zero-dependency, `#![forbid(unsafe_code)]` terminal I/O driver backing
//! KikkoScript's `std.term` TUI capability (`Host::with_posix_term` and
//! deterministic `Host::with_term_driver` / [`MockTermDriver`]).
//!
//! Uses POSIX `stty -g` / `stty -icanon -echo -isig -ixon -ixoff -iexten min 0 time 1`
//! / `stty size` (preserving `OPOST`/`ONLCR` so `\n` renders cleanly on Linux
//! virtual terminals) with guaranteed RAII `Drop` restoration, a cleanly
//! stoppable stdin reader feeding a bounded `mpsc` byte channel for exact
//! `read_event(timeout_ms)` semantics (including `-1` blocking wait and
//! throttled adaptive resize detection), and a zero-dependency UTF-8 + ANSI
//! CSI / SS3 / Linux VT / Alt / Ctrl key decoder.

use std::{
    collections::VecDeque,
    fmt,
    io::{self, IsTerminal, Read, Write},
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

    /// Returns `true` when the terminal is currently in raw input mode.
    fn is_raw(&self) -> bool {
        false
    }

    /// Returns `true` when any terminal mode (raw, alt-screen, hidden cursor,
    /// or active stdin reader) is currently engaged and must be suspended
    /// before running an interactive subprocess or cooked stdin prompt.
    fn is_active(&self) -> bool {
        self.is_raw()
    }

    /// Temporarily suspends active terminal state in safe reverse order
    /// (cursor -> alt-screen -> raw mode -> stdin reader), saving it for
    /// [`TermDriver::resume`].
    fn suspend(&mut self) -> Result<(), TermError> {
        Err(TermError::new(
            "terminal driver does not support suspending active mode",
        ))
    }

    /// Restores terminal state previously saved by [`TermDriver::suspend`] in
    /// forward order (raw mode -> alt-screen -> cursor).
    fn resume(&mut self) -> Result<(), TermError> {
        Ok(())
    }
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
    fn is_raw(&self) -> bool {
        (**self).is_raw()
    }
    fn is_active(&self) -> bool {
        (**self).is_active()
    }
    fn suspend(&mut self) -> Result<(), TermError> {
        (**self).suspend()
    }
    fn resume(&mut self) -> Result<(), TermError> {
        (**self).resume()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SuspendedTermState {
    was_raw: bool,
    was_alt: bool,
    was_cursor_hidden: bool,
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
    suspended: Option<SuspendedTermState>,
    suspend_count: usize,
    resume_count: usize,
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
            suspended: None,
            suspend_count: 0,
            resume_count: 0,
        }
    }

    pub fn suspend_count(&self) -> usize {
        self.suspend_count
    }

    pub fn resume_count(&self) -> usize {
        self.resume_count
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

    fn is_raw(&self) -> bool {
        self.raw_mode
    }

    fn is_active(&self) -> bool {
        self.raw_mode || self.alt_screen || self.cursor_hidden
    }

    fn suspend(&mut self) -> Result<(), TermError> {
        if self.suspended.is_some() && !self.is_active() {
            return Ok(());
        }
        let prev = self.suspended.take();
        let state = SuspendedTermState {
            was_raw: prev.is_some_and(|s| s.was_raw) || self.raw_mode,
            was_alt: prev.is_some_and(|s| s.was_alt) || self.alt_screen,
            was_cursor_hidden: prev.is_some_and(|s| s.was_cursor_hidden) || self.cursor_hidden,
        };
        if self.cursor_hidden {
            self.show_cursor()?;
        }
        if self.alt_screen {
            self.exit_alt()?;
        }
        if self.raw_mode {
            self.exit_raw()?;
        }
        self.suspended = Some(state);
        self.suspend_count += 1;
        Ok(())
    }

    fn resume(&mut self) -> Result<(), TermError> {
        let Some(st) = self.suspended.take() else {
            return Ok(());
        };
        if st.was_raw {
            self.enter_raw()?;
        }
        if st.was_alt {
            self.enter_alt()?;
        }
        if st.was_cursor_hidden {
            self.hide_cursor()?;
        }
        self.resume_count += 1;
        Ok(())
    }
}

const RESIZE_POLL_FAST: Duration = Duration::from_millis(250);
const RESIZE_POLL_BASE: Duration = Duration::from_millis(500);
const RESIZE_POLL_IDLE_MAX: Duration = Duration::from_millis(1500);
const READ_SLICE_DURATION: Duration = Duration::from_millis(100);
const READER_STOP_TIMEOUT: Duration = Duration::from_millis(300);
const MAX_CSI_STORED_BYTES: usize = 64;
const MAX_CSI_DRAIN_BYTES: usize = 256;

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

#[derive(Debug, Clone, PartialEq, Eq)]
struct PosixSuspendedState {
    was_raw: bool,
    was_alt: bool,
    was_cursor_hidden: bool,
    saved_stty: Option<String>,
}

/// Pure safe-Rust POSIX terminal driver backed by `stty` + `mpsc` byte pump +
/// ANSI CSI/SS3/UTF-8 decoder, with RAII `Drop` cleanup guaranteeing terminal
/// restoration and bounded reader shutdown even on panics or early exits.
pub struct PosixTermDriver {
    saved_stty: Option<String>,
    in_raw: bool,
    in_alt: bool,
    cursor_hidden: bool,
    suspended: Option<PosixSuspendedState>,
    rx: Option<Receiver<Option<u8>>>,
    stop: Option<Arc<AtomicBool>>,
    vtime_raw: Arc<AtomicBool>,
    reader_done: Option<Arc<(Mutex<bool>, Condvar)>>,
    reader_handle: Option<JoinHandle<()>>,
    last_size: Option<(i64, i64)>,
    last_size_poll: Option<Instant>,
    resize_poll_interval: Duration,
    unchanged_size_polls: u8,
    buf: VecDeque<u8>,
}

impl fmt::Debug for PosixTermDriver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PosixTermDriver")
            .field("in_raw", &self.in_raw)
            .field("in_alt", &self.in_alt)
            .field("cursor_hidden", &self.cursor_hidden)
            .field("suspended", &self.suspended.is_some())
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
            suspended: None,
            rx: None,
            stop: None,
            vtime_raw: Arc::new(AtomicBool::new(false)),
            reader_done: None,
            reader_handle: None,
            last_size: None,
            last_size_poll: None,
            resize_poll_interval: RESIZE_POLL_BASE,
            unchanged_size_polls: 0,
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

    fn enter_raw_with<F>(&mut self, mut run_stty: F) -> Result<(), TermError>
    where
        F: FnMut(&[&str]) -> Result<String, String>,
    {
        if self.in_raw {
            return Ok(());
        }
        let saved = run_stty(&["-g"])?;
        self.apply_raw_mode_with(saved, true, &mut run_stty)
    }

    fn apply_raw_mode_with<F>(
        &mut self,
        saved: String,
        query_initial_size: bool,
        run_stty: &mut F,
    ) -> Result<(), TermError>
    where
        F: FnMut(&[&str]) -> Result<String, String>,
    {
        // Preserve `OPOST`/`ONLCR` so bare `\n` does not stair-step on Linux VTs,
        // disable `IEXTEN` so Ctrl-O/VLNEXT are not intercepted on BSD/macOS,
        // while `min 0 time 1` (100 ms VTIME) lets `kk-term-stdin` check `stop`
        // and exit cleanly on `exit_raw()` / `Drop` without `unsafe` `poll(2)`.
        run_stty(&[
            "-icanon", "-echo", "-isig", "-ixon", "-ixoff", "-iexten", "min", "0", "time", "1",
        ])?;
        self.saved_stty = Some(saved);
        self.in_raw = true;
        self.vtime_raw.store(true, Ordering::Release);
        self.unchanged_size_polls = 0;
        if query_initial_size {
            self.resize_poll_interval = RESIZE_POLL_BASE;
            if let Ok(out) = run_stty(&["size"]) {
                if let Some(sz) = parse_stty_size(&out) {
                    self.last_size = Some(sz);
                    self.last_size_poll = Some(Instant::now());
                }
            }
        } else {
            // Returning from `suspend()`: keep previous `last_size` and mark poll due
            // so any terminal resize that happened during the interactive child fires
            // `TermEvent::Resize` immediately on the next `read_event`.
            self.resize_poll_interval = RESIZE_POLL_FAST;
            self.last_size_poll = None;
        }
        Ok(())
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
        let reader_stopped = self.stop_reader(true);
        self.vtime_raw.store(false, Ordering::Release);
        let saved = self.saved_stty.take();
        let res = restore_stty_with_fallback(saved.as_deref(), run_stty);
        self.in_raw = false;
        match (res, reader_stopped) {
            (Ok(()), true) => Ok(()),
            (Ok(()), false) => Err(TermError::new(
                "timed out stopping terminal stdin reader thread",
            )),
            (Err(stty_err), true) => Err(TermError::from(stty_err)),
            (Err(stty_err), false) => Err(TermError::new(format!(
                "{}; timed out stopping terminal stdin reader thread",
                stty_err
            ))),
        }
    }

    fn suspend_with<F, W>(&mut self, mut run_stty: F, mut write_out: W) -> Result<(), TermError>
    where
        F: FnMut(&[&str]) -> Result<String, String>,
        W: FnMut(&str) -> Result<(), String>,
    {
        if self.suspended.is_some() && !self.is_active() {
            return Ok(());
        }
        let had_prev = self.suspended.is_some();
        let mut state = self.suspended.take().unwrap_or(PosixSuspendedState {
            was_raw: false,
            was_alt: false,
            was_cursor_hidden: false,
            saved_stty: None,
        });
        let mut torn_down_any = had_prev;

        if self.cursor_hidden {
            if let Err(err) = write_out("\x1B[?25h") {
                if torn_down_any {
                    self.suspended = Some(state);
                }
                return Err(TermError::from(err));
            }
            self.cursor_hidden = false;
            state.was_cursor_hidden = true;
            torn_down_any = true;
        }
        if self.in_alt {
            if let Err(err) = write_out("\x1B[?1049l") {
                if torn_down_any {
                    self.suspended = Some(state);
                }
                return Err(TermError::from(err));
            }
            self.in_alt = false;
            state.was_alt = true;
            torn_down_any = true;
        }
        if self.in_raw {
            if state.saved_stty.is_none() {
                state.saved_stty = self.saved_stty.clone();
            }
            let exit_res = self.exit_raw_with(&mut run_stty);
            state.was_raw = true;
            torn_down_any = true;
            if let Err(err) = exit_res {
                self.suspended = Some(state);
                return Err(err);
            }
        }
        let mut reader_stopped = true;
        if self.reader_handle.is_some() || self.rx.is_some() {
            reader_stopped = self.stop_reader(true);
        }
        // Record suspended state BEFORE trailing flush or reader-timeout error
        // so an I/O flush error or hung reader never drops `saved_stty` or any
        // torn-down mode flags.
        let _ = torn_down_any;
        self.suspended = Some(state);
        if !reader_stopped {
            let _ = write_out("");
            return Err(TermError::new(
                "timed out stopping terminal stdin reader thread",
            ));
        }
        // Flush stdout even when cursor/alt-screen were already restored.
        write_out("").map_err(TermError::from)?;
        Ok(())
    }

    fn resume_with<F, W>(&mut self, mut run_stty: F, mut write_out: W) -> Result<(), TermError>
    where
        F: FnMut(&[&str]) -> Result<String, String>,
        W: FnMut(&str) -> Result<(), String>,
    {
        let Some(st) = self.suspended.take() else {
            return Ok(());
        };
        if st.was_raw && !self.in_raw {
            // Preserve the original pre-TUI cooked `saved_stty` across suspend/resume
            // so a misbehaving or crashing interactive child cannot poison final
            // terminal restoration with non-canonical settings.
            match st.saved_stty {
                Some(orig_saved) => {
                    self.apply_raw_mode_with(orig_saved, false, &mut run_stty)?;
                }
                None => {
                    self.enter_raw_with(&mut run_stty)?;
                }
            }
        }
        if st.was_alt && !self.in_alt {
            write_out("\x1B[?1049h").map_err(TermError::from)?;
            self.in_alt = true;
        }
        if st.was_cursor_hidden && !self.cursor_hidden {
            write_out("\x1B[?25l").map_err(TermError::from)?;
            self.cursor_hidden = true;
        }
        Ok(())
    }

    fn query_stty_size() -> Result<(i64, i64), String> {
        let out = crate::host_os::run_stty(&["size"])?;
        parse_stty_size(&out).ok_or_else(|| format!("Malformed `stty size` output: {}", out))
    }

    fn poll_resize_if_due(&mut self) -> Option<(i64, i64)> {
        if !self.in_raw && !io::stdin().is_terminal() {
            return None;
        }
        if let Some(last_poll) = self.last_size_poll {
            if last_poll.elapsed() < self.resize_poll_interval {
                return None;
            }
        }
        self.last_size_poll = Some(Instant::now());
        let current = Self::query_stty_size().ok()?;
        let changed = detect_size_change(&mut self.last_size, current);
        self.resize_poll_interval = next_resize_poll_interval(
            changed.is_some(),
            &mut self.unchanged_size_polls,
            self.resize_poll_interval,
        );
        changed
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
        self.suspended = None;
        if self.cursor_hidden {
            let _ = Self::write_stdout("\x1B[?25h");
            self.cursor_hidden = false;
        }
        if self.in_alt {
            let _ = Self::write_stdout("\x1B[?1049l");
            self.in_alt = false;
        }
        if self.in_raw {
            let _ = self.exit_raw_with(crate::host_os::run_stty);
        } else {
            let _ = self.stop_reader(false);
        }
    }
}

impl TermDriver for PosixTermDriver {
    fn enter_raw(&mut self) -> Result<(), TermError> {
        self.enter_raw_with(crate::host_os::run_stty)
    }

    fn exit_raw(&mut self) -> Result<(), TermError> {
        self.exit_raw_with(crate::host_os::run_stty)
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

    fn is_raw(&self) -> bool {
        self.in_raw
    }

    fn is_active(&self) -> bool {
        self.in_raw || self.in_alt || self.cursor_hidden || self.reader_handle.is_some()
    }

    fn suspend(&mut self) -> Result<(), TermError> {
        self.suspend_with(crate::host_os::run_stty, Self::write_stdout)
    }

    fn resume(&mut self) -> Result<(), TermError> {
        self.resume_with(crate::host_os::run_stty, Self::write_stdout)
    }

    fn size(&mut self) -> Result<(i64, i64), TermError> {
        self.resize_poll_interval = RESIZE_POLL_FAST;
        self.unchanged_size_polls = 0;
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
            if second == 0x1B {
                // Push the second ESC back so `Esc` + `Esc` or `Esc` + arrow (`\x1B\x1B[A`)
                // decodes cleanly on the following `read_event` without leaking `[` or `A`.
                self.buf.push_front(0x1B);
                return Ok(TermEvent::Key(TermKey::Esc));
            }
            let mut seq = vec![0x1B, second];
            if second == b'[' {
                if let Ok(ByteWait::Byte(third)) = self.next_byte(esc_dl) {
                    if third == b'[' {
                        // Linux VT F1-F5 emits `ESC [ [ A..E`; do not terminate on the second `[`.
                        seq.push(third);
                        if let Ok(ByteWait::Byte(final_b)) = self.next_byte(esc_dl) {
                            if final_b == 0x1B {
                                self.buf.push_front(final_b);
                            } else {
                                seq.push(final_b);
                            }
                        }
                    } else {
                        let mut cur = third;
                        for step in 0..MAX_CSI_DRAIN_BYTES {
                            if (0x40..=0x7E).contains(&cur) {
                                if seq.len() < MAX_CSI_STORED_BYTES {
                                    seq.push(cur);
                                }
                                break;
                            } else if (0x20..=0x3F).contains(&cur) {
                                if seq.len() < MAX_CSI_STORED_BYTES {
                                    seq.push(cur);
                                }
                                if step + 1 == MAX_CSI_DRAIN_BYTES {
                                    break;
                                }
                                match self.next_byte(esc_dl) {
                                    Ok(ByteWait::Byte(next_b)) => cur = next_b,
                                    _ => break,
                                }
                            } else {
                                self.buf.push_front(cur);
                                break;
                            }
                        }
                    }
                }
            } else if second == b'O' {
                while seq.len() < MAX_CSI_STORED_BYTES {
                    let b = match self.next_byte(esc_dl) {
                        Ok(ByteWait::Byte(b)) => b,
                        _ => break,
                    };
                    if (0x40..=0x7E).contains(&b) {
                        seq.push(b);
                        break;
                    } else if (0x20..=0x3F).contains(&b) {
                        seq.push(b);
                    } else {
                        self.buf.push_front(b);
                        break;
                    }
                }
            } else if second >= 0xC0 {
                // Alt + multi-byte UTF-8 scalar: consume continuation bytes cleanly.
                let utf8_len = utf8_char_len(second);
                for _ in 1..utf8_len {
                    match self.next_byte(esc_dl) {
                        Ok(ByteWait::Byte(b)) if (b & 0xC0) == 0x80 => seq.push(b),
                        Ok(ByteWait::Byte(b)) => {
                            self.buf.push_front(b);
                            break;
                        }
                        _ => break,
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
                    Ok(ByteWait::Byte(b)) if (b & 0xC0) == 0x80 => bytes.push(b),
                    Ok(ByteWait::Byte(b)) => {
                        self.buf.push_front(b);
                        break;
                    }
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

/// Computes the next adaptive `stty size` poll interval, dropping immediately
/// to [`RESIZE_POLL_FAST`] after a resize and backing off to
/// [`RESIZE_POLL_IDLE_MAX`] while idle to avoid continuous subprocess forks.
fn next_resize_poll_interval(
    changed: bool,
    unchanged_polls: &mut u8,
    current_interval: Duration,
) -> Duration {
    if changed {
        *unchanged_polls = 0;
        RESIZE_POLL_FAST
    } else {
        *unchanged_polls = unchanged_polls.saturating_add(1);
        if current_interval < RESIZE_POLL_BASE {
            if *unchanged_polls >= 4 {
                *unchanged_polls = 0;
                RESIZE_POLL_BASE
            } else {
                RESIZE_POLL_FAST
            }
        } else if *unchanged_polls >= 4 {
            RESIZE_POLL_IDLE_MAX
        } else {
            RESIZE_POLL_BASE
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
        [0x1B, b'[', b'A']
        | [0x1B, b'O', b'A']
        | [0x1B, b'[', b'1', b';', b'1'..=b'8', b'A'] => TermKey::Up,
        [0x1B, b'[', b'B']
        | [0x1B, b'O', b'B']
        | [0x1B, b'[', b'1', b';', b'1'..=b'8', b'B'] => TermKey::Down,
        [0x1B, b'[', b'C']
        | [0x1B, b'O', b'C']
        | [0x1B, b'[', b'1', b';', b'1'..=b'8', b'C'] => TermKey::Right,
        [0x1B, b'[', b'D']
        | [0x1B, b'O', b'D']
        | [0x1B, b'[', b'1', b';', b'1'..=b'8', b'D'] => TermKey::Left,
        [0x1B, b'[', b'H']
        | [0x1B, b'O', b'H']
        | [0x1B, b'[', b'1', b'~']
        | [0x1B, b'[', b'7', b'~']
        | [0x1B, b'[', b'1', b';', b'1'..=b'8', b'H'] => TermKey::Home,
        [0x1B, b'[', b'F']
        | [0x1B, b'O', b'F']
        | [0x1B, b'[', b'4', b'~']
        | [0x1B, b'[', b'8', b'~']
        | [0x1B, b'[', b'1', b';', b'1'..=b'8', b'F'] => TermKey::End,
        [0x1B, b'[', b'Z'] => TermKey::Backtab,
        [0x1B, b'[', b'3', b'~'] => TermKey::Delete,
        [0x1B, b'[', b'5', b'~'] => TermKey::PageUp,
        [0x1B, b'[', b'6', b'~'] => TermKey::PageDown,
        [0x1B, b'O', b'P']
        | [0x1B, b'[', b'1', b'1', b'~']
        | [0x1B, b'[', b'[', b'A'] => TermKey::F(1),
        [0x1B, b'O', b'Q']
        | [0x1B, b'[', b'1', b'2', b'~']
        | [0x1B, b'[', b'[', b'B'] => TermKey::F(2),
        [0x1B, b'O', b'R']
        | [0x1B, b'[', b'1', b'3', b'~']
        | [0x1B, b'[', b'[', b'C'] => TermKey::F(3),
        [0x1B, b'O', b'S']
        | [0x1B, b'[', b'1', b'4', b'~']
        | [0x1B, b'[', b'[', b'D'] => TermKey::F(4),
        [0x1B, b'[', b'1', b'5', b'~'] | [0x1B, b'[', b'[', b'E'] => TermKey::F(5),
        [0x1B, b'[', b'1', b'7', b'~'] => TermKey::F(6),
        [0x1B, b'[', b'1', b'8', b'~'] => TermKey::F(7),
        [0x1B, b'[', b'1', b'9', b'~'] => TermKey::F(8),
        [0x1B, b'[', b'2', b'0', b'~'] => TermKey::F(9),
        [0x1B, b'[', b'2', b'1', b'~'] => TermKey::F(10),
        [0x1B, b'[', b'2', b'3', b'~'] => TermKey::F(11),
        [0x1B, b'[', b'2', b'4', b'~'] => TermKey::F(12),
        [0x1B, b] if (0x20..=0x7E).contains(b) => TermKey::Alt((*b as char).to_string()),
        [0x1B, rest @ ..] if !rest.is_empty() && rest[0] >= 0xC0 => {
            match std::str::from_utf8(rest) {
                Ok(s) if s.chars().count() == 1 => TermKey::Alt(s.to_string()),
                _ => TermKey::Unknown(format!("{:02X?}", seq)),
            }
        }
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
        let err = drv
            .exit_raw_with(|args| {
                stty_calls.push(args.iter().map(|s| (*s).to_string()).collect());
                Ok(String::new())
            })
            .expect_err("exit_raw_with must fail closed when reader times out");
        let elapsed = started.elapsed();

        assert!(
            err.message()
                .contains("timed out stopping terminal stdin reader thread"),
            "unexpected timeout error: {}",
            err
        );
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
    fn suspend_with_fails_closed_on_hung_reader_in_raw_and_non_raw_modes() {
        // 1. Raw mode + hung reader: tears down cursor/alt/raw, restores stty,
        //    persists `suspended` state, and returns timeout error.
        let mut raw_drv = PosixTermDriver::new();
        let (tx1, rx1) = mpsc::sync_channel::<Option<u8>>(4);
        let stop1 = Arc::new(AtomicBool::new(false));
        let done1 = Arc::new((Mutex::new(false), Condvar::new()));
        let done1_clone = Arc::clone(&done1);
        let (rel1_tx, rel1_rx) = mpsc::channel::<()>();
        let h1 = thread::spawn(move || {
            let _done_guard = SignalOnDrop(done1_clone);
            let _tx = tx1;
            let _ = rel1_rx.recv();
        });
        raw_drv.saved_stty = Some("orig-raw-stty".to_string());
        raw_drv.in_raw = true;
        raw_drv.in_alt = true;
        raw_drv.cursor_hidden = true;
        raw_drv.rx = Some(rx1);
        raw_drv.stop = Some(stop1);
        raw_drv.reader_done = Some(done1);
        raw_drv.reader_handle = Some(h1);

        let mut stty_calls: Vec<Vec<String>> = Vec::new();
        let raw_err = raw_drv
            .suspend_with(
                |args| {
                    stty_calls.push(args.iter().map(|s| (*s).to_string()).collect());
                    Ok(String::new())
                },
                |_| Ok(()),
            )
            .expect_err("raw suspend_with must fail closed on hung reader");
        assert!(raw_err
            .message()
            .contains("timed out stopping terminal stdin reader thread"));
        assert_eq!(stty_calls, vec![vec!["orig-raw-stty".to_string()]]);
        assert!(!raw_drv.in_raw && !raw_drv.in_alt && !raw_drv.cursor_hidden);
        let saved = raw_drv
            .suspended
            .as_ref()
            .expect("raw hung-reader suspend must persist suspended state");
        assert!(saved.was_raw && saved.was_alt && saved.was_cursor_hidden);
        assert_eq!(saved.saved_stty.as_deref(), Some("orig-raw-stty"));
        let _ = rel1_tx.send(());

        // 2. Non-raw mode + hung reader: tears down alt/cursor, persists state,
        //    and returns timeout error.
        let mut non_raw = PosixTermDriver::new();
        let (tx2, rx2) = mpsc::sync_channel::<Option<u8>>(4);
        let stop2 = Arc::new(AtomicBool::new(false));
        let done2 = Arc::new((Mutex::new(false), Condvar::new()));
        let done2_clone = Arc::clone(&done2);
        let (rel2_tx, rel2_rx) = mpsc::channel::<()>();
        let h2 = thread::spawn(move || {
            let _done_guard = SignalOnDrop(done2_clone);
            let _tx = tx2;
            let _ = rel2_rx.recv();
        });
        non_raw.in_alt = true;
        non_raw.cursor_hidden = true;
        non_raw.rx = Some(rx2);
        non_raw.stop = Some(stop2);
        non_raw.reader_done = Some(done2);
        non_raw.reader_handle = Some(h2);

        let non_raw_err = non_raw
            .suspend_with(|_| Ok(String::new()), |_| Ok(()))
            .expect_err("non-raw suspend_with must fail closed on hung reader");
        assert!(non_raw_err
            .message()
            .contains("timed out stopping terminal stdin reader thread"));
        assert!(!non_raw.in_alt && !non_raw.cursor_hidden);
        let saved2 = non_raw
            .suspended
            .as_ref()
            .expect("non-raw hung-reader suspend must persist suspended state");
        assert!(!saved2.was_raw && saved2.was_alt && saved2.was_cursor_hidden);
        let _ = rel2_tx.send(());
    }

    #[test]
    fn csi_256_byte_drain_limit_preserves_257th_byte_without_dropping() {
        let make_driver = |bytes: &[u8]| {
            let mut drv = PosixTermDriver::new();
            let (_tx, rx) = mpsc::sync_channel::<Option<u8>>(4);
            drop(_tx);
            drv.rx = Some(rx);
            drv.buf.extend(bytes.iter().copied());
            drv
        };

        // 1. 256 parameter bytes followed immediately by ASCII 'x': 'x' must not be dropped.
        let mut with_char = b"\x1B[".to_vec();
        with_char.extend_from_slice(&[b'1'; MAX_CSI_DRAIN_BYTES]);
        with_char.push(b'x');
        let mut drv = make_driver(&with_char);
        assert!(matches!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Unknown(_))
        ));
        assert_eq!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Char("x".into()))
        );

        // 2. 256 parameter bytes followed immediately by ESC [ A (Up arrow): ESC must not be dropped.
        let mut with_esc = b"\x1B[".to_vec();
        with_esc.extend_from_slice(&[b'1'; MAX_CSI_DRAIN_BYTES]);
        with_esc.extend_from_slice(b"\x1B[A");
        let mut drv2 = make_driver(&with_esc);
        assert!(matches!(
            drv2.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Unknown(_))
        ));
        assert_eq!(drv2.read_event(50).unwrap(), TermEvent::Key(TermKey::Up));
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

    #[test]
    fn default_term_driver_trait_methods_are_backward_compatible() {
        struct MinimalDriver;
        impl TermDriver for MinimalDriver {
            fn enter_raw(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn exit_raw(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn enter_alt(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn exit_alt(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn hide_cursor(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn show_cursor(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn size(&mut self) -> Result<(i64, i64), TermError> {
                Ok((80, 24))
            }
            fn write(&mut self, _data: &str) -> Result<(), TermError> {
                Ok(())
            }
            fn read_event(&mut self, _timeout_ms: i64) -> Result<TermEvent, TermError> {
                Ok(TermEvent::Eof)
            }
        }

        let mut drv = MinimalDriver;
        assert!(!drv.is_raw());
        assert!(!drv.is_active());
        let err = drv
            .suspend()
            .expect_err("default TermDriver::suspend must return Err");
        assert!(err.message().contains("does not support suspending"));
        assert!(drv.resume().is_ok());

        // Blanket `&mut T` impl must forward all four methods.
        let mut drv_ref: &mut MinimalDriver = &mut drv;
        assert!(!TermDriver::is_raw(&drv_ref));
        assert!(!TermDriver::is_active(&drv_ref));
        assert!(TermDriver::suspend(&mut drv_ref).is_err());
        assert!(TermDriver::resume(&mut drv_ref).is_ok());
    }

    #[test]
    fn mock_term_driver_suspend_resume_and_counts() {
        let mut mock = MockTermDriver::new(80, 24, []);
        assert!(!mock.is_raw());
        assert!(!mock.is_active());
        assert_eq!(mock.suspend_count(), 0);
        assert_eq!(mock.resume_count(), 0);

        mock.enter_raw().unwrap();
        mock.enter_alt().unwrap();
        mock.hide_cursor().unwrap();
        assert!(mock.is_raw());
        assert!(mock.is_active());

        // Verify forwarding through `&mut MockTermDriver`.
        {
            let drv: &mut dyn TermDriver = &mut mock;
            assert!(drv.is_raw());
            assert!(drv.is_active());
            drv.suspend().unwrap();
            assert!(!drv.is_raw());
            assert!(!drv.is_active());
            // Second suspend while already suspended is a no-op and keeps saved state.
            drv.suspend().unwrap();
        }
        assert!(!mock.raw_mode && !mock.alt_screen && !mock.cursor_hidden);
        assert_eq!(mock.suspend_count(), 1);
        assert_eq!(mock.resume_count(), 0);

        {
            let drv: &mut dyn TermDriver = &mut mock;
            drv.resume().unwrap();
            assert!(drv.is_raw());
            assert!(drv.is_active());
        }
        assert!(mock.raw_mode && mock.alt_screen && mock.cursor_hidden);
        assert_eq!(mock.suspend_count(), 1);
        assert_eq!(mock.resume_count(), 1);

        // Partial active state (alt-screen only): resume restores only alt-screen.
        mock.show_cursor().unwrap();
        mock.exit_raw().unwrap();
        assert!(!mock.is_raw());
        assert!(mock.is_active());
        mock.suspend().unwrap();
        assert!(!mock.is_active());
        mock.resume().unwrap();
        assert!(!mock.raw_mode && mock.alt_screen && !mock.cursor_hidden);
        assert_eq!(mock.suspend_count(), 2);
        assert_eq!(mock.resume_count(), 2);
    }

    #[test]
    fn posix_driver_suspend_resume_ordering_iexten_and_drop_while_suspended() {
        let mut drv = PosixTermDriver::new();
        assert!(!drv.is_raw());
        assert!(!drv.is_active());

        let mut enter_stty: Vec<Vec<String>> = Vec::new();
        drv.enter_raw_with(|args| {
            enter_stty.push(args.iter().map(|s| (*s).to_string()).collect());
            match args {
                ["-g"] => Ok("saved-token".to_string()),
                ["size"] => Ok("24 80\n".to_string()),
                _ => Ok(String::new()),
            }
        })
        .expect("enter_raw_with must succeed");
        assert!(drv.is_raw());
        assert!(drv.is_active());
        assert!(
            enter_stty[1].iter().any(|a| a == "-iexten"),
            "raw mode stty args must include -iexten, got {:?}",
            enter_stty[1]
        );

        drv.in_alt = true;
        drv.cursor_hidden = true;

        // Attach a mock stoppable reader thread to verify suspend joins it cleanly.
        let (tx, rx) = mpsc::sync_channel::<Option<u8>>(4);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_clone = Arc::clone(&stop);
        let done = Arc::new((Mutex::new(false), Condvar::new()));
        let done_clone = Arc::clone(&done);
        let handle = thread::spawn(move || {
            let _done_guard = SignalOnDrop(done_clone);
            let _tx = tx;
            while !stop_clone.load(Ordering::Acquire) {
                thread::sleep(Duration::from_millis(2));
            }
        });
        drv.rx = Some(rx);
        drv.stop = Some(stop.clone());
        drv.reader_done = Some(done);
        drv.reader_handle = Some(handle);

        let mut suspend_log: Vec<String> = Vec::new();
        let suspend_log_cell = std::cell::RefCell::new(&mut suspend_log);
        drv.suspend_with(
            |args| {
                suspend_log_cell
                    .borrow_mut()
                    .push(format!("stty:{}", args.join(" ")));
                Ok(String::new())
            },
            |data| {
                suspend_log_cell
                    .borrow_mut()
                    .push(format!("write:{:?}", data));
                Ok(())
            },
        )
        .expect("suspend_with must succeed");

        assert_eq!(
            suspend_log,
            vec![
                "write:\"\\u{1b}[?25h\"".to_string(),
                "write:\"\\u{1b}[?1049l\"".to_string(),
                "stty:saved-token".to_string(),
                "write:\"\"".to_string(),
            ]
        );
        assert!(stop.load(Ordering::Acquire));
        assert!(!drv.is_raw());
        assert!(!drv.is_active());
        assert!(drv.reader_handle.is_none());
        assert!(drv.suspended.is_some());

        let mut resume_log: Vec<String> = Vec::new();
        let resume_log_cell = std::cell::RefCell::new(&mut resume_log);
        drv.resume_with(
            |args| {
                resume_log_cell
                    .borrow_mut()
                    .push(format!("stty:{}", args.join(" ")));
                Ok(String::new())
            },
            |data| {
                resume_log_cell
                    .borrow_mut()
                    .push(format!("write:{:?}", data));
                Ok(())
            },
        )
        .expect("resume_with must succeed");

        assert_eq!(
            resume_log,
            vec![
                "stty:-icanon -echo -isig -ixon -ixoff -iexten min 0 time 1".to_string(),
                "write:\"\\u{1b}[?1049h\"".to_string(),
                "write:\"\\u{1b}[?25l\"".to_string(),
            ]
        );
        assert!(drv.is_raw());
        assert!(drv.in_alt);
        assert!(drv.cursor_hidden);
        assert!(drv.is_active());
        assert!(drv.suspended.is_none());
        assert_eq!(drv.saved_stty.as_deref(), Some("saved-token"));
        assert!(drv.last_size_poll.is_none());

        // Final exit_raw after resume must restore the original pre-TUI saved_stty.
        let mut final_restore: Vec<Vec<String>> = Vec::new();
        drv.suspend_with(
            |args| {
                final_restore.push(args.iter().map(|s| (*s).to_string()).collect());
                Ok(String::new())
            },
            |_| Ok(()),
        )
        .expect("second suspend_with");
        assert_eq!(final_restore, vec![vec!["saved-token".to_string()]]);
        assert!(!drv.is_active());
        drop(drv);

        // Non-raw reader-only activity must also report is_active and stop on suspend.
        let mut non_raw = PosixTermDriver::new();
        let (tx2, rx2) = mpsc::sync_channel::<Option<u8>>(4);
        let stop2 = Arc::new(AtomicBool::new(false));
        let stop2_clone = Arc::clone(&stop2);
        let done2 = Arc::new((Mutex::new(false), Condvar::new()));
        let done2_clone = Arc::clone(&done2);
        let h2 = thread::spawn(move || {
            let _done_guard = SignalOnDrop(done2_clone);
            let _tx = tx2;
            while !stop2_clone.load(Ordering::Acquire) {
                thread::sleep(Duration::from_millis(2));
            }
        });
        non_raw.rx = Some(rx2);
        non_raw.stop = Some(stop2.clone());
        non_raw.reader_done = Some(done2);
        non_raw.reader_handle = Some(h2);
        assert!(!non_raw.is_raw());
        assert!(non_raw.is_active());
        non_raw
            .suspend_with(|_| Ok(String::new()), |_| Ok(()))
            .expect("non-raw reader suspend_with");
        assert!(stop2.load(Ordering::Acquire));
        assert!(!non_raw.is_active());
    }

    #[test]
    fn posix_driver_suspend_with_preserves_state_and_saved_stty_on_partial_failure() {
        // 1. Failure inside `exit_raw_with` must preserve `saved_stty` and all torn-down flags.
        let mut drv = PosixTermDriver::new();
        drv.saved_stty = Some("orig-cooked-stty".to_string());
        drv.in_raw = true;
        drv.in_alt = true;
        drv.cursor_hidden = true;

        let err = drv
            .suspend_with(
                |_args| Err("stty failed".to_string()),
                |_data| Ok(()),
            )
            .expect_err("exit_raw failure must surface Err");
        assert!(err.message().contains("stty failed"));
        assert!(!drv.cursor_hidden && !drv.in_alt && !drv.in_raw);
        let saved_state = drv
            .suspended
            .as_ref()
            .expect("partial suspend failure in exit_raw must preserve suspended state");
        assert!(saved_state.was_raw && saved_state.was_alt && saved_state.was_cursor_hidden);
        assert_eq!(saved_state.saved_stty.as_deref(), Some("orig-cooked-stty"));

        // Resuming after partial failure restores all three modes and keeps original `saved_stty`.
        drv.resume_with(|_| Ok(String::new()), |_| Ok(()))
            .expect("resume after exit_raw failure must restore modes");
        assert!(drv.in_raw && drv.in_alt && drv.cursor_hidden);
        assert_eq!(drv.saved_stty.as_deref(), Some("orig-cooked-stty"));

        // 2. Failure on trailing flush (`write_out("")`) must also preserve `saved_stty` and flags.
        let flush_err = drv
            .suspend_with(
                |_| Ok(String::new()),
                |data| {
                    if data.is_empty() {
                        Err("flush failed".to_string())
                    } else {
                        Ok(())
                    }
                },
            )
            .expect_err("trailing flush failure must surface Err");
        assert!(flush_err.message().contains("flush failed"));
        let flush_state = drv
            .suspended
            .as_ref()
            .expect("trailing flush failure must preserve suspended state");
        assert!(flush_state.was_raw && flush_state.was_alt && flush_state.was_cursor_hidden);
        assert_eq!(flush_state.saved_stty.as_deref(), Some("orig-cooked-stty"));

        drv.resume_with(|_| Ok(String::new()), |_| Ok(()))
            .expect("resume after flush failure must restore modes");
        assert!(drv.in_raw && drv.in_alt && drv.cursor_hidden);
        assert_eq!(drv.saved_stty.as_deref(), Some("orig-cooked-stty"));

        // 3. Failure on step 2 (`in_alt`) after step 1 (`cursor_hidden`) preserves `was_cursor_hidden`
        //    while leaving `in_alt` and `in_raw` active.
        let alt_err = drv
            .suspend_with(
                |_| Ok(String::new()),
                |data| {
                    if data == "\x1B[?1049l" {
                        Err("alt exit failed".to_string())
                    } else {
                        Ok(())
                    }
                },
            )
            .expect_err("alt exit failure must surface Err");
        assert!(alt_err.message().contains("alt exit failed"));
        assert!(!drv.cursor_hidden && drv.in_alt && drv.in_raw);
        let partial = drv
            .suspended
            .as_ref()
            .expect("mid-teardown failure must record torn-down cursor flag");
        assert!(partial.was_cursor_hidden && !partial.was_alt && !partial.was_raw);

        // Prevent Drop from invoking real `stty` in unit test.
        drv.in_raw = false;
        drv.in_alt = false;
        drv.cursor_hidden = false;
    }

    #[test]
    fn decodes_linux_vt_rxvt_double_esc_alt_utf8_and_long_csi_streams() {
        // Direct decoder coverage: Linux VT F1-F5, rxvt Home/End/F1-F4, xterm modified, Alt+UTF-8.
        assert_eq!(decode_escape_sequence(b"\x1B[[A"), TermKey::F(1));
        assert_eq!(decode_escape_sequence(b"\x1B[[B"), TermKey::F(2));
        assert_eq!(decode_escape_sequence(b"\x1B[[C"), TermKey::F(3));
        assert_eq!(decode_escape_sequence(b"\x1B[[D"), TermKey::F(4));
        assert_eq!(decode_escape_sequence(b"\x1B[[E"), TermKey::F(5));
        assert_eq!(decode_escape_sequence(b"\x1B[7~"), TermKey::Home);
        assert_eq!(decode_escape_sequence(b"\x1B[8~"), TermKey::End);
        assert_eq!(decode_escape_sequence(b"\x1B[11~"), TermKey::F(1));
        assert_eq!(decode_escape_sequence(b"\x1B[12~"), TermKey::F(2));
        assert_eq!(decode_escape_sequence(b"\x1B[13~"), TermKey::F(3));
        assert_eq!(decode_escape_sequence(b"\x1B[14~"), TermKey::F(4));
        assert_eq!(decode_escape_sequence(b"\x1B[1;2A"), TermKey::Up);
        assert_eq!(decode_escape_sequence(b"\x1B[1;5D"), TermKey::Left);
        assert_eq!(decode_escape_sequence(b"\x1B[1;3H"), TermKey::Home);
        assert_eq!(decode_escape_sequence(b"\x1B[1;2F"), TermKey::End);
        assert_eq!(
            decode_escape_sequence("\x1Bé".as_bytes()),
            TermKey::Alt("é".into())
        );
        assert_eq!(
            decode_escape_sequence("\x1B日".as_bytes()),
            TermKey::Alt("日".into())
        );

        let make_driver = |bytes: &[u8]| {
            let mut drv = PosixTermDriver::new();
            let (_tx, rx) = mpsc::sync_channel::<Option<u8>>(4);
            // Closed channel ensures `read_event` never touches real process stdin.
            drop(_tx);
            drv.rx = Some(rx);
            drv.buf.extend(bytes.iter().copied());
            drv
        };

        // 1. Linux VT F1-F5 must not terminate on the second `[` or leak trailing A..E.
        let mut drv = make_driver(b"\x1B[[A\x1B[[E\x1B[[Zz");
        assert_eq!(drv.read_event(50).unwrap(), TermEvent::Key(TermKey::F(1)));
        assert_eq!(drv.read_event(50).unwrap(), TermEvent::Key(TermKey::F(5)));
        assert!(matches!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Unknown(_))
        ));
        assert_eq!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Char("z".into()))
        );

        // 2. Double-Esc and Esc + Up arrow pushback without leaking `[` or `A`.
        let mut drv = make_driver(b"\x1B\x1B[A\x1B\x1B");
        assert_eq!(drv.read_event(50).unwrap(), TermEvent::Key(TermKey::Esc));
        assert_eq!(drv.read_event(50).unwrap(), TermEvent::Key(TermKey::Up));
        assert_eq!(drv.read_event(50).unwrap(), TermEvent::Key(TermKey::Esc));
        assert_eq!(drv.read_event(50).unwrap(), TermEvent::Key(TermKey::Esc));

        // 3. Alt + multi-byte UTF-8 and invalid UTF-8 fallback without stealing next ASCII char.
        let mut alt_bytes = Vec::new();
        alt_bytes.extend_from_slice("\x1Bé\x1B日".as_bytes());
        alt_bytes.extend_from_slice(&[0x1B, 0xC3, b'x']);
        let mut drv = make_driver(&alt_bytes);
        assert_eq!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Alt("é".into()))
        );
        assert_eq!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Alt("日".into()))
        );
        assert!(matches!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Unknown(_))
        ));
        assert_eq!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Char("x".into()))
        );

        // 4. >16-byte CSI and >64-byte CSI drain cleanly with zero phantom chars.
        let mut long_csi = b"\x1B[1;2;3;4;5;6;7;8;9;10;11;12;13mk".to_vec();
        long_csi.extend_from_slice(b"\x1B[");
        long_csi.extend_from_slice(&[b'1'; 90]);
        long_csi.extend_from_slice(b"mq");
        let mut drv = make_driver(&long_csi);
        assert!(matches!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Unknown(_))
        ));
        assert_eq!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Char("k".into()))
        );
        assert!(matches!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Unknown(_))
        ));
        assert_eq!(
            drv.read_event(50).unwrap(),
            TermEvent::Key(TermKey::Char("q".into()))
        );
    }

    #[test]
    fn adaptive_resize_poll_interval_backs_off_and_resets_on_change() {
        let mut unchanged = 0u8;
        let mut interval = RESIZE_POLL_BASE;
        for _ in 0..3 {
            interval = next_resize_poll_interval(false, &mut unchanged, interval);
            assert_eq!(interval, RESIZE_POLL_BASE);
        }
        interval = next_resize_poll_interval(false, &mut unchanged, interval);
        assert_eq!(interval, RESIZE_POLL_IDLE_MAX);

        // Observing a resize drops immediately back to the fast interval.
        interval = next_resize_poll_interval(true, &mut unchanged, interval);
        assert_eq!(interval, RESIZE_POLL_FAST);
        assert_eq!(unchanged, 0);

        for _ in 0..3 {
            interval = next_resize_poll_interval(false, &mut unchanged, interval);
            assert_eq!(interval, RESIZE_POLL_FAST);
        }
        interval = next_resize_poll_interval(false, &mut unchanged, interval);
        assert_eq!(interval, RESIZE_POLL_BASE);
        for _ in 0..3 {
            interval = next_resize_poll_interval(false, &mut unchanged, interval);
            assert_eq!(interval, RESIZE_POLL_BASE);
        }
        interval = next_resize_poll_interval(false, &mut unchanged, interval);
        assert_eq!(interval, RESIZE_POLL_IDLE_MAX);
    }
}
