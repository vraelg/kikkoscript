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
