use std::io;

use crate::{
    common::{
        Data,
        effect::Effect as RaisedEffect,
        Inject,
        Ty,
    },
    compat::*,
    host_os,
    host_term::{PosixTermDriver, TermDriver},
    kernel::{
        self,
        ClockMonotonic, ClockNow, ClockSleep, CsprngBytes, Flush, IsTty, OsCwd, OsPid, OsUid,
        OsUidInfo, OsUmask, OsWhich, ReadLine, ReadPassword, ReadPasswordSecret, ReadStdin,
        ReadStdinBytes,
        TermEnterAlt, TermEnterRaw, TermEvent, TermExitAlt, TermExitRaw, TermHideCursor,
        TermReadEvent, TermShowCursor, TermSize, TermWrite, WriteErr,
    },
    vm::fiber::ResumeSignal,
};

use super::{Host, SANDBOX_MAX_READ_BYTES};

pub(super) struct HostStreams<'a> {
    pub(super) stdout_writer: Option<&'a mut dyn io::Write>,
    pub(super) stderr_writer: Option<&'a mut dyn io::Write>,
    pub(super) stdin_reader: Option<&'a mut dyn io::BufRead>,
    pub(super) stdin_max_bytes: usize,
    pub(super) term_driver: Option<Box<dyn TermDriver + 'a>>,
}

impl<'a> Default for HostStreams<'a> {
    fn default() -> Self {
        Self {
            stdout_writer: None,
            stderr_writer: None,
            stdin_reader: None,
            stdin_max_bytes: SANDBOX_MAX_READ_BYTES,
            term_driver: None,
        }
    }
}


impl<'a> Host<'a> {
    pub(super) fn streams_mut(&mut self) -> &mut HostStreams<'a> {
        self.streams
            .get_or_insert_with(|| Box::new(HostStreams::default()))
    }


    /// Grants the standard kernel IO effects (`Write`, `Show`, `Choice`,
    /// `Flush`), routing `Write` payloads into `writer`.
    pub fn with_stdout(mut self, writer: &'a mut dyn io::Write) -> Self {
        self.caps.io = true;
        self.streams_mut().stdout_writer = Some(writer);
        self.effect_sigs
            .insert(String::from("Write"), (Data::ty(), Ty::Unit));
        self.effect_sigs
            .insert(String::from("Show"), (Data::ty(), Ty::String));
        self.effect_sigs.insert(
            String::from("Choice"),
            (crate::kernel::Choice::ty(), Data::ty()),
        );
        self
    }

    /// Grants standard error output (`Write-Err`) and `Flush` routing into
    /// `writer` (bounded per write by `MAX_EXEC_OUTPUT_BYTES`).
    pub fn with_stderr(mut self, writer: &'a mut dyn io::Write) -> Self {
        self.caps.stderr = true;
        self.streams_mut().stderr_writer = Some(writer);
        self
    }

    /// Grants bounded standard input reading (`Read-Line`, `Read-Stdin`,
    /// `Read-Stdin-Bytes`) strictly scoped to `reader`, capped at
    /// [`SANDBOX_MAX_READ_BYTES`] bytes per read.
    ///
    /// Does not implicitly register OS TTY password prompting (`Read-Password`);
    /// opt in explicitly via [`Host::with_posix_read_password`],
    /// [`Host::with_posix_read_password_max_bytes`], or [`Host::with_read_password`].
    pub fn with_stdin(self, reader: &'a mut dyn io::BufRead) -> Self {
        self.with_stdin_max_bytes(reader, SANDBOX_MAX_READ_BYTES)
    }

    /// Like [`Host::with_stdin`], with an explicit per-read byte cap.
    pub fn with_stdin_max_bytes(
        mut self,
        reader: &'a mut dyn io::BufRead,
        max_bytes: usize,
    ) -> Self {
        self.caps.stdin = true;
        let clamped = host_os::clamp_safe_io_bytes(max_bytes);
        let s = self.streams_mut();
        s.stdin_reader = Some(reader);
        s.stdin_max_bytes = clamped;
        self
    }

    /// Grants echo-off interactive TTY password reading (`Read-Password` and
    /// `Read-Password-Secret`, backing `std.io.read-password` and
    /// `std.io.read-password-secret`), bounded to [`host_os::MAX_PASSWORD_BYTES`]
    /// bytes per prompt and failing closed when stdin is not a TTY.
    pub fn with_posix_read_password(self) -> Self {
        self.with_posix_read_password_max_bytes(host_os::MAX_PASSWORD_BYTES)
    }

    /// Like [`Host::with_posix_read_password`], with an explicit maximum
    /// password length in bytes.
    ///
    /// Note: because this crate enforces `#![forbid(unsafe_code)]`, it cannot
    /// install a POSIX `SIGINT` signal handler around `stty -echo`; terminating
    /// via `SIGINT` while prompting may leave terminal echo disabled. TUI
    /// callers running in raw mode should prefer a masked input widget over
    /// `read-password`.
    pub fn with_posix_read_password_max_bytes(self, max_bytes: usize) -> Self {
        let limit = host_os::clamp_safe_io_bytes(max_bytes);
        self.on_builtin_effect::<ReadPassword, Result<Option<String>, String>, _>(
            crate::common::effect::READ_PASSWORD_EFFECT_ID,
            move |ReadPassword(prompt)| Ok(host_os::read_password_tty(&prompt, limit)),
        )
        .with_posix_read_password_secret_max_bytes(limit)
    }

    /// Grants echo-off interactive TTY secret password reading
    /// (`Read-Password-Secret` only, backing `std.io.read-password-secret`),
    /// leaving legacy plaintext `Read-Password` disabled so hardened hosts can
    /// require zeroize-on-drop `Secret-Bytes` password handling. Bounded to
    /// [`host_os::MAX_PASSWORD_BYTES`] bytes per prompt and failing closed when
    /// stdin is not a TTY.
    pub fn with_posix_read_password_secret(self) -> Self {
        self.with_posix_read_password_secret_max_bytes(host_os::MAX_PASSWORD_BYTES)
    }

    /// Like [`Host::with_posix_read_password_secret`], with an explicit maximum
    /// password length in bytes. Registers only `Read-Password-Secret`
    /// (`EffectId(72)`), preserving `TermDriver` raw-mode suspension/resume
    /// parity while keeping legacy plaintext `Read-Password` disabled.
    pub fn with_posix_read_password_secret_max_bytes(self, max_bytes: usize) -> Self {
        let limit = host_os::clamp_safe_io_bytes(max_bytes);
        self.on_builtin_effect::<ReadPasswordSecret, Result<Option<crate::common::SecretBytes>, String>, _>(
            crate::common::effect::READ_PASSWORD_SECRET_EFFECT_ID,
            move |ReadPasswordSecret(prompt)| Ok(host_os::read_password_secret_tty(&prompt, limit)),
        )
    }


    /// Grants live TTY detection (`Is-Tty`) using `std::io::IsTerminal`.
    pub fn with_real_tty(self) -> Self {
        self.on_builtin_effect::<IsTty, bool, _>(
            crate::common::effect::IS_TTY_EFFECT_ID,
            |IsTty(stream)| match stream {
                Data::Keyword(ref k) => host_os::is_stream_tty(k.as_str()),
                other => Err(format!(
                    "Is-Tty expects `:stdin`, `:stdout`, or `:stderr`, found `{}`",
                    other.format_preview(64)
                )),
            },
        )
    }

    /// Grants capability-gated bounded wall-clock sleep (`Clock-Sleep`), capped
    /// at 60,000 ms (60 seconds) per call.
    pub fn with_clock_sleep(self) -> Self {
        self.with_clock_sleep_max_ms(60_000)
    }

    /// Like [`Host::with_clock_sleep`], with an explicit per-call maximum sleep
    /// duration in milliseconds.
    pub fn with_clock_sleep_max_ms(self, max_ms: u64) -> Self {
        self.on_builtin_effect::<ClockSleep, (), _>(
            crate::common::effect::CLOCK_SLEEP_EFFECT_ID,
            move |ClockSleep(ms)| {
                if ms <= 0 {
                    return Ok(());
                }
                let req = ms as u64;
                if req > max_ms {
                    return Err(format!(
                        "Clock-Sleep duration {} ms exceeds host maximum of {} ms",
                        req, max_ms
                    ));
                }
                std::thread::sleep(std::time::Duration::from_millis(req));
                Ok(())
            },
        )
    }

    /// Grants process ID inspection (`Os-Pid`, backing `std.os.pid`).
    pub fn with_os_pid(self) -> Self {
        self.on_builtin_effect::<OsPid, i64, _>(
            crate::common::effect::OS_PID_EFFECT_ID,
            |OsPid(())| Ok(std::process::id() as i64),
        )
    }

    /// Grants current working directory queries (`Os-Cwd`, backing `std.os.cwd`).
    pub fn with_os_cwd(self) -> Self {
        self.on_builtin_effect::<OsCwd, Result<String, String>, _>(
            crate::common::effect::OS_CWD_EFFECT_ID,
            |OsCwd(())| {
                Ok(std::env::current_dir()
                    .map(|p| p.to_string_lossy().into_owned())
                    .map_err(|e| format!("Os-Cwd error: {}", e)))
            },
        )
    }

    /// Grants `PATH` executable lookups (`Os-Which`, backing `std.os.which`).
    pub fn with_os_which(self) -> Self {
        self.on_builtin_effect::<OsWhich, Option<String>, _>(
            crate::common::effect::OS_WHICH_EFFECT_ID,
            |OsWhich(prog)| Ok(host_os::os_which(&prog)),
        )
    }

    /// Grants terminal/TUI capabilities (`Term-*`, backing `std.term`) using an
    /// explicit [`TermDriver`] backend (such as [`MockTermDriver`](crate::MockTermDriver)
    /// for headless deterministic testing or [`PosixTermDriver`] for real TTYs).
    pub fn with_term_driver(mut self, driver: Box<dyn TermDriver + 'a>) -> Self {
        self.caps.term = true;
        self.streams_mut().term_driver = Some(driver);
        self
    }

    /// Grants live POSIX terminal/TUI capabilities (`Term-*`, backing `std.term`)
    /// via the zero-dependency safe-Rust [`PosixTermDriver`].
    pub fn with_posix_term(self) -> Self {
        self.with_term_driver(Box::new(PosixTermDriver::new()))
    }


    /// Grants capability-gated wall-clock (`Clock-Now`) and monotonic elapsed
    /// (`Clock-Monotonic`) time effects backed by `std::time` (milliseconds).
    /// Never enabled by default on `Host::new()` or `Host::sandbox()`.
    pub fn with_clock(self) -> Self {
        use std::time::{Instant, SystemTime, UNIX_EPOCH};

        let start = Instant::now();
        self.on_builtin_effect::<ClockNow, i64, _>(
            crate::common::effect::CLOCK_NOW_EFFECT_ID,
            move |ClockNow(())| {
                let ms = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map(|d| d.as_millis().min(i64::MAX as u128) as i64)
                    .unwrap_or(0);
                Ok(ms)
            },
        )
        .on_builtin_effect::<ClockMonotonic, i64, _>(
            crate::common::effect::CLOCK_MONOTONIC_EFFECT_ID,
            move |ClockMonotonic(())| {
                let ms = start.elapsed().as_millis().min(i64::MAX as u128) as i64;
                Ok(ms)
            },
        )
    }


    /// Grants OS CSPRNG bytes (`effect Csprng-Bytes`, `Int -> Result Bytes String`),
    /// backed by verified character device `/dev/urandom` on Unix and bounded
    /// to 64 KiB per call. Strictly separate from deterministic SplitMix64 `Random`.
    pub fn with_csprng(self) -> Self {
        self.on_builtin_effect::<CsprngBytes, Result<crate::common::Bytes, String>, _>(
            crate::common::effect::CSPRNG_BYTES_EFFECT_ID,
            |CsprngBytes(n)| Ok(host_os::read_os_csprng_bytes(n)),
        )
    }

    /// Grants fork-free process identity queries (`Os-Uid` returning
    /// `{ uid, euid }` and `Os-Umask` returning octal umask bits).
    pub fn with_os_uid(self) -> Self {
        self.on_builtin_effect::<OsUid, Result<OsUidInfo, String>, _>(
            crate::common::effect::OS_UID_EFFECT_ID,
            |OsUid(())| Ok(host_os::current_os_uid()),
        )
        .on_builtin_effect::<OsUmask, Result<i64, String>, _>(
            crate::common::effect::OS_UMASK_EFFECT_ID,
            |OsUmask(())| Ok(host_os::current_os_umask()),
        )
    }


    #[inline(never)]
    pub(super) fn dispatch_builtin_stream_and_term(
        &mut self,
        effect: &mut RaisedEffect,
    ) -> Option<Result<ResumeSignal, String>> {
        use crate::common::effect as eff_ids;
        use std::io::Read as _;

        let streams = self.streams.as_deref_mut()?;

        // Flush flushes every registered output stream atomically.
        if effect.matches_builtin::<Flush>(eff_ids::FLUSH_EFFECT_ID).is_some()
            && (streams.stdout_writer.is_some() || streams.stderr_writer.is_some())
        {
            if let Some(out) = streams.stdout_writer.as_deref_mut() {
                if let Err(e) = out.flush() {
                    return Some(Err(format!("Flush stdout error: {}", e)));
                }
            }
            if let Some(err) = streams.stderr_writer.as_deref_mut() {
                if let Err(e) = err.flush() {
                    return Some(Err(format!("Flush stderr error: {}", e)));
                }
            }
            return Some(Ok(ResumeSignal::Value(Data::Unit)));
        }

        // Write-Err routes bounded payloads to stderr.
        if let Some(err_writer) = streams.stderr_writer.as_deref_mut() {
            if let Some(WriteErr(data)) =
                effect.matches_builtin::<WriteErr>(eff_ids::WRITE_ERR_EFFECT_ID)
            {
                let res = match data.format_bounded(crate::kernel::MAX_EXEC_OUTPUT_BYTES) {
                    Ok(rendered) => err_writer
                        .write_all(rendered.as_bytes())
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| format!("Write-Err IO error: {}", e)),
                    Err(()) => Err(format!(
                        "Write-Err output exceeded maximum limit of {} bytes",
                        crate::kernel::MAX_EXEC_OUTPUT_BYTES
                    )),
                };
                return Some(res);
            }
        }

        // Standard kernel IO (`Write`, `Show`, `Choice`).
        if let Some(out_writer) = streams.stdout_writer.as_deref_mut() {
            if !effect.is_warning() {
                if let Some(res) = kernel::handle_io(effect, out_writer) {
                    return Some(res.map(ResumeSignal::Value).map_err(|e| e.to_string()));
                }
            }
        }

        // Bounded stdin capabilities (`Read-Line`, `Read-Stdin`, `Read-Stdin-Bytes`).
        if let Some(reader) = streams.stdin_reader.as_deref_mut() {
            let max_bytes = streams.stdin_max_bytes;
            if effect
                .matches_builtin::<ReadLine>(eff_ids::READ_LINE_EFFECT_ID)
                .is_some()
            {
                let res = read_bounded_line(reader, max_bytes)
                    .map(|opt| ResumeSignal::Value(Option::<String>::serialize(opt)));
                return Some(res);
            }
            if effect
                .matches_builtin::<ReadStdin>(eff_ids::READ_STDIN_EFFECT_ID)
                .is_some()
            {
                let mut buf = Vec::new();
                let limit = max_bytes as u64;
                let res = match reader.take(limit.saturating_add(1)).read_to_end(&mut buf) {
                    Ok(_) if buf.len() as u64 > limit => Ok(Err(format!(
                        "Read-Stdin exceeded maximum limit of {} bytes",
                        max_bytes
                    ))),
                    Ok(_) => match String::from_utf8(buf) {
                        Ok(text) => Ok(Ok(text)),
                        Err(e) => Ok(Err(format!("Read-Stdin invalid UTF-8: {}", e))),
                    },
                    Err(e) => Ok(Err(format!("Read-Stdin IO error: {}", e))),
                };
                return Some(
                    res.map(|r| ResumeSignal::Value(Result::<String, String>::serialize(r))),
                );
            }
            if effect
                .matches_builtin::<ReadStdinBytes>(eff_ids::READ_STDIN_BYTES_EFFECT_ID)
                .is_some()
            {
                let mut buf = Vec::new();
                let limit = max_bytes as u64;
                let res = match reader.take(limit.saturating_add(1)).read_to_end(&mut buf) {
                    Ok(_) if buf.len() as u64 > limit => Ok(Err(format!(
                        "Read-Stdin-Bytes exceeded maximum limit of {} bytes",
                        max_bytes
                    ))),
                    Ok(_) => Ok(Ok(crate::common::Bytes(buf))),
                    Err(e) => Ok(Err(format!("Read-Stdin-Bytes IO error: {}", e))),
                };
                return Some(res.map(|r| {
                    ResumeSignal::Value(Result::<crate::common::Bytes, String>::serialize(r))
                }));
            }
        }

        // Terminal driver effects (`Term-*`).
        if let Some(driver) = streams.term_driver.as_deref_mut() {
            if effect
                .matches_builtin::<TermEnterRaw>(eff_ids::TERM_ENTER_RAW_EFFECT_ID)
                .is_some()
            {
                return Some(
                    driver
                        .enter_raw()
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| e.to_string()),
                );
            }
            if effect
                .matches_builtin::<TermExitRaw>(eff_ids::TERM_EXIT_RAW_EFFECT_ID)
                .is_some()
            {
                return Some(
                    driver
                        .exit_raw()
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| e.to_string()),
                );
            }
            if effect
                .matches_builtin::<TermEnterAlt>(eff_ids::TERM_ENTER_ALT_EFFECT_ID)
                .is_some()
            {
                return Some(
                    driver
                        .enter_alt()
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| e.to_string()),
                );
            }
            if effect
                .matches_builtin::<TermExitAlt>(eff_ids::TERM_EXIT_ALT_EFFECT_ID)
                .is_some()
            {
                return Some(
                    driver
                        .exit_alt()
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| e.to_string()),
                );
            }
            if effect
                .matches_builtin::<TermHideCursor>(eff_ids::TERM_HIDE_CURSOR_EFFECT_ID)
                .is_some()
            {
                return Some(
                    driver
                        .hide_cursor()
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| e.to_string()),
                );
            }
            if effect
                .matches_builtin::<TermShowCursor>(eff_ids::TERM_SHOW_CURSOR_EFFECT_ID)
                .is_some()
            {
                return Some(
                    driver
                        .show_cursor()
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| e.to_string()),
                );
            }
            if effect
                .matches_builtin::<TermSize>(eff_ids::TERM_SIZE_EFFECT_ID)
                .is_some()
            {
                return Some(
                    driver
                        .size()
                        .map(|sz| ResumeSignal::Value(<(i64, i64)>::serialize(sz)))
                        .map_err(|e| e.to_string()),
                );
            }
            if let Some(TermWrite(frame)) =
                effect.matches_builtin::<TermWrite>(eff_ids::TERM_WRITE_EFFECT_ID)
            {
                if frame.len() > crate::kernel::MAX_EXEC_OUTPUT_BYTES {
                    return Some(Err(format!(
                        "Term-Write output exceeded maximum limit of {} bytes",
                        crate::kernel::MAX_EXEC_OUTPUT_BYTES
                    )));
                }
                return Some(
                    driver
                        .write(&frame)
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| e.to_string()),
                );
            }
            if let Some(TermReadEvent(timeout_ms)) =
                effect.matches_builtin::<TermReadEvent>(eff_ids::TERM_READ_EVENT_EFFECT_ID)
            {
                return Some(
                    driver
                        .read_event(timeout_ms)
                        .map(|ev| ResumeSignal::Value(TermEvent::serialize(ev)))
                        .map_err(|e| e.to_string()),
                );
            }
        }

        None
    }

}

fn read_bounded_line(
    reader: &mut dyn io::BufRead,
    max_bytes: usize,
) -> Result<Option<String>, String> {
    let mut buf = Vec::new();
    loop {
        let available = match reader.fill_buf() {
            Ok(b) => b,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("Read-Line IO error: {}", e)),
        };
        if available.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            break;
        }
        if let Some(nl) = available.iter().position(|&b| b == b'\n') {
            if buf.len().saturating_add(nl) > max_bytes {
                return Err(format!(
                    "Read-Line exceeded maximum limit of {} bytes",
                    max_bytes
                ));
            }
            buf.extend_from_slice(&available[..nl]);
            reader.consume(nl + 1);
            break;
        }
        let len = available.len();
        if buf.len().saturating_add(len) > max_bytes {
            return Err(format!(
                "Read-Line exceeded maximum limit of {} bytes",
                max_bytes
            ));
        }
        buf.extend_from_slice(available);
        reader.consume(len);
    }
    if buf.last() == Some(&b'\r') {
        buf.pop();
    }
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| format!("Read-Line invalid UTF-8: {}", e))
}

