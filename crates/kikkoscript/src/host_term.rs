//! Zero-dependency, `#![forbid(unsafe_code)]` terminal I/O driver backing
//! KikkoScript's `std.term` TUI capability (`Host::with_posix_term` and
//! deterministic `Host::with_term_driver` / [`MockTermDriver`]).
//!
//! Uses POSIX `stty -g` / `stty raw -echo -isig` / `stty size` with guaranteed
//! RAII `Drop` restoration, a detached non-blocking stdin reader feeding a
//! bounded `mpsc` byte channel for exact `read_event(timeout_ms)` semantics,
//! and a zero-dependency UTF-8 + ANSI CSI / SS3 / Alt / Ctrl key decoder.

use std::{
    collections::VecDeque,
    io::{self, Read, Write},
    process::Command,
    sync::mpsc::{self, Receiver, RecvTimeoutError},
    thread,
    time::{Duration, Instant},
};

use crate::kernel::{TermEvent, TermKey};

/// Pluggable terminal backend trait for `std.term` effects (`#![forbid(unsafe_code)]`).
pub trait TermDriver: Send {
    fn enter_raw(&mut self) -> Result<(), String>;
    fn exit_raw(&mut self) -> Result<(), String>;
    fn enter_alt(&mut self) -> Result<(), String>;
    fn exit_alt(&mut self) -> Result<(), String>;
    fn hide_cursor(&mut self) -> Result<(), String>;
    fn show_cursor(&mut self) -> Result<(), String>;
    fn size(&mut self) -> Result<(i64, i64), String>;
    fn write(&mut self, data: &str) -> Result<(), String>;
    fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, String>;
}

impl<T: TermDriver + ?Sized> TermDriver for &mut T {
    fn enter_raw(&mut self) -> Result<(), String> {
        (**self).enter_raw()
    }
    fn exit_raw(&mut self) -> Result<(), String> {
        (**self).exit_raw()
    }
    fn enter_alt(&mut self) -> Result<(), String> {
        (**self).enter_alt()
    }
    fn exit_alt(&mut self) -> Result<(), String> {
        (**self).exit_alt()
    }
    fn hide_cursor(&mut self) -> Result<(), String> {
        (**self).hide_cursor()
    }
    fn show_cursor(&mut self) -> Result<(), String> {
        (**self).show_cursor()
    }
    fn size(&mut self) -> Result<(i64, i64), String> {
        (**self).size()
    }
    fn write(&mut self, data: &str) -> Result<(), String> {
        (**self).write(data)
    }
    fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, String> {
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
    fn enter_raw(&mut self) -> Result<(), String> {
        self.raw_mode = true;
        Ok(())
    }

    fn exit_raw(&mut self) -> Result<(), String> {
        self.raw_mode = false;
        Ok(())
    }

    fn enter_alt(&mut self) -> Result<(), String> {
        self.alt_screen = true;
        Ok(())
    }

    fn exit_alt(&mut self) -> Result<(), String> {
        self.alt_screen = false;
        Ok(())
    }

    fn hide_cursor(&mut self) -> Result<(), String> {
        self.cursor_hidden = true;
        Ok(())
    }

    fn show_cursor(&mut self) -> Result<(), String> {
        self.cursor_hidden = false;
        Ok(())
    }

    fn size(&mut self) -> Result<(i64, i64), String> {
        Ok((self.cols, self.rows))
    }

    fn write(&mut self, data: &str) -> Result<(), String> {
        self.frames.push(data.to_string());
        Ok(())
    }

    fn read_event(&mut self, _timeout_ms: i64) -> Result<TermEvent, String> {
        Ok(self.events.pop_front().unwrap_or(TermEvent::Eof))
    }
}

/// Pure safe-Rust POSIX terminal driver backed by `stty` + `mpsc` byte pump +
/// ANSI CSI/SS3/UTF-8 decoder, with RAII `Drop` cleanup guaranteeing terminal
/// restoration even on panics or early exits.
pub struct PosixTermDriver {
    saved_stty: Option<String>,
    in_raw: bool,
    in_alt: bool,
    cursor_hidden: bool,
    rx: Option<Receiver<Option<u8>>>,
    buf: VecDeque<u8>,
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
            buf: VecDeque::new(),
        }
    }

    fn ensure_reader(&mut self) -> Result<(), String> {
        if self.rx.is_some() {
            return Ok(());
        }
        const MAX_TERM_INPUT_QUEUE: usize = 4096;
        let (tx, rx) = mpsc::sync_channel::<Option<u8>>(MAX_TERM_INPUT_QUEUE);
        thread::Builder::new()
            .name("kk-term-stdin".to_string())
            .spawn(move || {
                let mut stdin = io::stdin().lock();
                let mut byte = [0u8; 1];
                loop {
                    match stdin.read(&mut byte) {
                        Ok(0) => {
                            let _ = tx.send(None);
                            break;
                        }
                        Ok(_) => {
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
            .map_err(|e| format!("Unable to spawn terminal stdin reader: {}", e))?;
        self.rx = Some(rx);
        Ok(())
    }

    fn next_byte(&mut self, deadline: Option<Instant>) -> Result<Option<u8>, RecvTimeoutError> {
        if let Some(b) = self.buf.pop_front() {
            return Ok(Some(b));
        }
        if self.ensure_reader().is_err() {
            return Err(RecvTimeoutError::Disconnected);
        }
        let Some(ref rx) = self.rx else {
            return Ok(None);
        };
        match deadline {
            None => match rx.recv() {
                Ok(opt) => Ok(opt),
                Err(_) => Ok(None),
            },
            Some(dl) => {
                let now = Instant::now();
                if now >= dl {
                    return Err(RecvTimeoutError::Timeout);
                }
                rx.recv_timeout(dl.saturating_duration_since(now))
            }
        }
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
            if let Some(ref saved) = self.saved_stty {
                let _ = Self::run_stty(&[saved.as_str()]);
            } else {
                let _ = Self::run_stty(&["sane"]);
            }
            self.in_raw = false;
        }
    }
}

impl TermDriver for PosixTermDriver {
    fn enter_raw(&mut self) -> Result<(), String> {
        if self.in_raw {
            return Ok(());
        }
        let saved = Self::run_stty(&["-g"])?;
        Self::run_stty(&["raw", "-echo", "-isig"])?;
        self.saved_stty = Some(saved);
        self.in_raw = true;
        Ok(())
    }

    fn exit_raw(&mut self) -> Result<(), String> {
        if !self.in_raw {
            return Ok(());
        }
        let res = if let Some(ref saved) = self.saved_stty {
            Self::run_stty(&[saved.as_str()]).map(|_| ())
        } else {
            Self::run_stty(&["sane"]).map(|_| ())
        };
        self.in_raw = false;
        res
    }

    fn enter_alt(&mut self) -> Result<(), String> {
        if !self.in_alt {
            Self::write_stdout("\x1B[?1049h")?;
            self.in_alt = true;
        }
        Ok(())
    }

    fn exit_alt(&mut self) -> Result<(), String> {
        if self.in_alt {
            Self::write_stdout("\x1B[?1049l")?;
            self.in_alt = false;
        }
        Ok(())
    }

    fn hide_cursor(&mut self) -> Result<(), String> {
        if !self.cursor_hidden {
            Self::write_stdout("\x1B[?25l")?;
            self.cursor_hidden = true;
        }
        Ok(())
    }

    fn show_cursor(&mut self) -> Result<(), String> {
        if self.cursor_hidden {
            Self::write_stdout("\x1B[?25h")?;
            self.cursor_hidden = false;
        }
        Ok(())
    }

    fn size(&mut self) -> Result<(i64, i64), String> {
        if let Ok(out) = Self::run_stty(&["size"]) {
            let mut parts = out.split_whitespace();
            if let (Some(r), Some(c)) = (parts.next(), parts.next()) {
                if let (Ok(rows), Ok(cols)) = (r.parse::<i64>(), c.parse::<i64>()) {
                    if cols > 0 && rows > 0 {
                        return Ok((cols, rows));
                    }
                }
            }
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
        Ok((cols, rows))
    }

    fn write(&mut self, data: &str) -> Result<(), String> {
        Self::write_stdout(data)
    }

    fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, String> {
        if timeout_ms < 0 {
            return Err(
                "Term-Read-Event timeout-ms must be non-negative (capped at 60000 ms)".to_string(),
            );
        }
        let deadline =
            Some(Instant::now() + Duration::from_millis(timeout_ms.min(60_000) as u64));

        let first = match self.next_byte(deadline) {
            Ok(Some(b)) => b,
            Ok(None) => return Ok(TermEvent::Eof),
            Err(RecvTimeoutError::Timeout) => return Ok(TermEvent::Timeout),
            Err(RecvTimeoutError::Disconnected) => return Ok(TermEvent::Eof),
        };

        if first == 0x1B {
            // Brief 25ms escape-sequence disambiguation window (ESC key vs CSI/SS3/Alt).
            let esc_dl = Some(Instant::now() + Duration::from_millis(25));
            let Some(second) = (match self.next_byte(esc_dl) {
                Ok(opt) => opt,
                Err(_) => return Ok(TermEvent::Key(TermKey::Esc)),
            }) else {
                return Ok(TermEvent::Key(TermKey::Esc));
            };
            let mut seq = vec![0x1B, second];
            if second == b'[' || second == b'O' {
                while seq.len() < 16 {
                    let b = match self.next_byte(esc_dl) {
                        Ok(Some(b)) => b,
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
                    Ok(Some(b)) => bytes.push(b),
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
}
