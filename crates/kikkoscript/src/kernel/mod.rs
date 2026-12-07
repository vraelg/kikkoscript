//! Core algebraic effects and reusable host handlers for KikkoScript.

use alloc::string::String;
#[cfg(feature = "std")]
use alloc::format;
#[cfg(feature = "std")]
use std::io;

use kikkoscript_derive::Effect;

use crate::common::data::Data;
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

/// Deterministic seedable PRNG host capability (`effect Random`; invoked as
/// `Random ()` -> `Int`). Configured via `Host::with_seed`.
#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Random(pub ());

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
    pub handle: i64,
    pub data: String,
}

/// Capability-gated non-blocking TCP read effect (`effect Tcp-Try-Read`).
/// Returns `Tcp-Would-Block ()`, `Tcp-Data String`, `Tcp-Eof ()`, or `Tcp-Err String`
/// so cooperative tasks inside `std.concurrency.scope` can `yield s` on `WouldBlock`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Tcp-Try-Read")]
pub struct TcpTryRead {
    pub handle: i64,
    pub max_bytes: i64,
}

/// Capability-gated TCP socket close effect (`effect Tcp-Close`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Tcp-Close")]
pub struct TcpClose(pub i64);

/// Capability-gated shell command effect (`effect Exec-Shell`), targeted by
/// Raku-inspired `Qx{...}` and `QQx{...}` syntax sugar.
/// Core KikkoScript stays `#![no_std]` and zero-ambient-capability; hosts
/// explicitly opt in via `Host::with_shell()` or mock via `handle`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Exec-Shell")]
pub struct ExecShell(pub String);

/// Capability-gated structured argv subprocess effect (`effect Exec`; takes
/// `[program, arg1, arg2, ...]`, bypassing `/bin/sh` completely).
#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Exec(pub alloc::vec::Vec<String>);

/// Handles `Exec-Shell` (via `/bin/sh -c`) and `Exec` (direct argv, zero shell)
/// when a `std` host or CLI script explicitly grants subprocess capability.
#[cfg(feature = "std")]
pub fn handle_shell(effect: &mut RaisedEffect) -> Option<Result<Data, String>> {
    use std::process::Command;

    if let Some(ExecShell(cmd)) = effect.matches::<ExecShell>() {
        return Some(match Command::new("/bin/sh").arg("-c").arg(&cmd).output() {
            Ok(out) if out.status.success() => {
                Ok(Data::string(String::from_utf8_lossy(&out.stdout).into_owned()))
            }
            Ok(out) => {
                let code = out.status.code().unwrap_or(-1);
                let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                Err(format!(
                    "Exec-Shell `{}` exited with status {}: {}",
                    cmd,
                    code,
                    stderr.trim()
                ))
            }
            Err(err) => Err(format!("Exec-Shell `{}` failed to spawn: {}", cmd, err)),
        });
    }

    if let Some(Exec(argv)) = effect.matches::<Exec>() {
        let Some((prog, args)) = argv.split_first() else {
            return Some(Err("Exec expects a non-empty argv list `[program, ...]`".to_string()));
        };
        return Some(match Command::new(prog).args(args).output() {
            Ok(out) if out.status.success() => {
                Ok(Data::string(String::from_utf8_lossy(&out.stdout).into_owned()))
            }
            Ok(out) => {
                let code = out.status.code().unwrap_or(-1);
                let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                Err(format!(
                    "Exec `{}` exited with status {}: {}",
                    prog,
                    code,
                    stderr.trim()
                ))
            }
            Err(err) => Err(format!("Exec `{}` failed to spawn: {}", prog, err)),
        });
    }

    None
}

/// Handles the standard kernel effects (`Write`, `Show`, `Choice`), writing
/// `Write` payloads to `writer`. Returns `None` if `effect` is not one of the
/// standard kernel effects so a host can chain its own custom handlers.
#[cfg(feature = "std")]
pub fn handle_io(effect: &mut RaisedEffect, writer: &mut dyn io::Write) -> Option<Result<Data, String>> {
    if let Some(Write(data)) = effect.matches::<Write>() {
        return Some(
            write!(writer, "{}", data)
                .map(|()| Data::Unit)
                .map_err(|e| format!("Write effect IO error: {}", e)),
        );
    }

    if let Some(Show(data)) = effect.matches::<Show>() {
        return Some(Ok(Data::string(format!("{}", data))));
    }

    if let Some(Choice { cond, then, other }) = effect.matches::<Choice>() {
        return Some(Ok(if cond { then } else { other }));
    }

    if effect.is_warning() {
        return Some(Ok(Data::Unit));
    }

    None
}
