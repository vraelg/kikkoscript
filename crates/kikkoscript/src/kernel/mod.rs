//! Core algebraic effects and reusable host handlers for KikkoScript.

use alloc::{collections::BTreeMap, string::String, vec, vec::Vec};
#[cfg(feature = "std")]
use alloc::format;
#[cfg(feature = "std")]
use std::io;

use crate::common::{
    Bytes, Data, SecretBytes, UserDataHandle,
    effect::EffectType,
    Inject, MAX_INJECT_DEPTH,
    FieldRow, RowVarId, Ty,
};
#[cfg(feature = "std")]
use crate::common::effect::Effect as RaisedEffect;

macro_rules! impl_newtype_effect {
    ($ty:ident, $name:literal, $inner:ty) => {
        impl Inject for $ty {
            fn serialize(param: Self) -> Data {
                <$inner as Inject>::serialize(param.0)
            }
            fn deserialize(param: Data) -> Option<Self> {
                Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
            }
            fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
                if depth == 0 {
                    return None;
                }
                <$inner as Inject>::deserialize_bounded(param, depth - 1).map(Self)
            }
            fn ty() -> Ty {
                <$inner as Inject>::ty()
            }
        }
        impl EffectType for $ty {
            const NAME: &'static str = $name;
        }
    };
}

macro_rules! impl_record_inject {
    ($ty:ident, { $( $field:ident : $fty:ty => $kebab:literal ),+ $(,)? }) => {
        impl Inject for $ty {
            fn serialize(param: Self) -> Data {
                let mut fields = BTreeMap::new();
                $(
                    fields.insert(String::from($kebab), <$fty as Inject>::serialize(param.$field));
                )+
                Data::record(fields)
            }
            fn deserialize(param: Data) -> Option<Self> {
                Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
            }
            fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
                if depth == 0 {
                    return None;
                }
                const NUM_FIELDS: usize = 0 $( + { let _ = stringify!($field); 1 } )+;
                match param {
                    Data::Record(map) => Some(Self {
                        $(
                            $field: {
                                let raw = map
                                    .get($kebab)
                                    .or_else(|| map.get(stringify!($field)))?
                                    .clone();
                                <$fty as Inject>::deserialize_bounded(raw, depth - 1)?
                            },
                        )+
                    }),
                    Data::Tuple(elems) => {
                        if elems.len() != NUM_FIELDS {
                            return None;
                        }
                        let mut it = elems.into_vec().into_iter();
                        Some(Self {
                            $(
                                $field: <$fty as Inject>::deserialize_bounded(it.next()?, depth - 1)?,
                            )+
                        })
                    }
                    _ => None,
                }
            }
            fn ty() -> Ty {
                let mut fields = BTreeMap::new();
                $(
                    fields.insert(String::from($kebab), <$fty as Inject>::ty());
                )+
                Ty::Record(FieldRow::from_fields(fields, None))
            }
        }
    };
}

macro_rules! impl_record_effect {
    ($ty:ident, $name:literal, { $( $field:ident : $fty:ty => $kebab:literal ),+ $(,)? }) => {
        impl_record_inject!($ty, { $( $field : $fty => $kebab ),+ });
        impl EffectType for $ty {
            const NAME: &'static str = $name;
        }
    };
}

#[derive(Debug, Clone, PartialEq)]
pub struct Write(pub Data);
impl_newtype_effect!(Write, "Write", Data);

#[derive(Debug, Clone, PartialEq)]
pub struct Show(pub Data);
impl_newtype_effect!(Show, "Show", Data);

#[derive(Debug, Clone, PartialEq)]
pub struct Choice {
    pub cond: bool,
    pub then: Data,
    pub other: Data,
}
impl_record_effect!(Choice, "Choice", {
    cond: bool => "cond",
    then: Data => "then",
    other: Data => "other",
});

/// Structured logging host capability (`effect Log`; accepts either
/// `Log { level: "info", message: "..." }` or `Log ("info", "...")`).
#[derive(Debug, Clone, PartialEq)]
pub struct Log {
    pub level: String,
    pub message: String,
}
impl_record_effect!(Log, "Log", {
    level: String => "level",
    message: String => "message",
});

/// Sandboxed environment lookup host capability (`effect Read-Env`).
/// Hosts explicitly decide which keys (if any) are visible; the VM itself
/// never reads ambient process environment variables.
#[derive(Debug, Clone, PartialEq)]
pub struct ReadEnv(pub String);
impl_newtype_effect!(ReadEnv, "Read-Env", String);

/// Sandboxed full environment map capability (`effect Read-All-Env`).
/// Returns the host's explicit allowlisted environment map; never reads
/// ambient process environment variables.
#[derive(Debug, Clone, PartialEq)]
pub struct ReadAllEnv(pub ());
impl_newtype_effect!(ReadAllEnv, "Read-All-Env", ());

/// Sandboxed file read host capability (`effect Read-File`).
/// Hosts explicitly enforce path allowlists / root jails; the VM itself has
/// zero direct filesystem access.
#[derive(Debug, Clone, PartialEq)]
pub struct ReadFile(pub String);
impl_newtype_effect!(ReadFile, "Read-File", String);

/// Deterministic, non-cryptographic seedable PRNG host capability (`effect Random`;
/// invoked as `Random ()` -> `Int`). Configured via `Host::with_seed` (SplitMix64;
/// never use for secrets, tokens, or nonces).
#[derive(Debug, Clone, PartialEq)]
pub struct Random(pub ());
impl_newtype_effect!(Random, "Random", ());

/// Capability-gated wall-clock epoch time effect (`effect Clock-Now`; invoked as
/// `Clock-Now ()` -> `Int` milliseconds since Unix epoch). Configured via
/// `Host::with_clock` or deterministic `Host::with_fixed_clock`.
#[derive(Debug, Clone, PartialEq)]
pub struct ClockNow(pub ());
impl_newtype_effect!(ClockNow, "Clock-Now", ());

/// Capability-gated monotonic elapsed clock effect (`effect Clock-Monotonic`;
/// invoked as `Clock-Monotonic ()` -> `Int` monotonic milliseconds since host
/// clock initialization). Configured via `Host::with_clock` or
/// `Host::with_fixed_clock`.
#[derive(Debug, Clone, PartialEq)]
pub struct ClockMonotonic(pub ());
impl_newtype_effect!(ClockMonotonic, "Clock-Monotonic", ());

/// Capability-gated non-blocking TCP connect effect (`effect Tcp-Open`).
/// Configured via `Host::with_tcp_allowlist`.
#[derive(Debug, Clone, PartialEq)]
pub struct TcpOpen {
    pub host: String,
    pub port: i64,
}
impl_record_effect!(TcpOpen, "Tcp-Open", {
    host: String => "host",
    port: i64 => "port",
});

/// Payload for [`TcpWrite`], matching `std.net`'s
/// `type Tcp-Write-Data = | Tcp-Bytes Bytes | Tcp-Secret Secret-Bytes`.
#[derive(Debug, Clone, PartialEq)]
pub enum TcpWriteData {
    Bytes(Bytes),
    Secret(SecretBytes),
}

impl TcpWriteData {
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        match self {
            Self::Bytes(b) => b.0.as_slice(),
            Self::Secret(s) => s.as_bytes(),
        }
    }

    #[inline]
    pub fn is_secret(&self) -> bool {
        matches!(self, Self::Secret(_))
    }
}

impl Inject for TcpWriteData {
    fn serialize(param: Self) -> Data {
        match param {
            Self::Bytes(b) => Data::label("Tcp-Bytes", Bytes::serialize(b)),
            Self::Secret(s) => Data::label("Tcp-Secret", SecretBytes::serialize(s)),
        }
    }
    fn deserialize(param: Data) -> Option<Self> {
        Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
    }
    fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match param {
            Data::Label(lbl) if lbl.opaque().is_none() => {
                let (tag, inner) = lbl.into_parts();
                match tag.as_str() {
                    "Tcp-Bytes" => Bytes::deserialize_bounded(inner, depth - 1).map(Self::Bytes),
                    "Tcp-Secret" => {
                        SecretBytes::deserialize_bounded(inner, depth - 1).map(Self::Secret)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn ty() -> Ty {
        Ty::Named(String::from("Tcp-Write-Data"), Vec::new())
    }
}

/// Capability-gated non-blocking TCP write effect (`effect Tcp-Write`).
#[derive(Debug, Clone, PartialEq)]
pub struct TcpWrite {
    pub handle: UserDataHandle,
    pub data: TcpWriteData,
}
impl_record_effect!(TcpWrite, "Tcp-Write", {
    handle: UserDataHandle => "handle",
    data: TcpWriteData => "data",
});

/// Capability-gated non-blocking TCP read effect (`effect Tcp-Try-Read`).
/// Returns `Tcp-Would-Block ()`, `Tcp-Data Bytes`, `Tcp-Eof ()`, or `Tcp-Err String`
/// so cooperative tasks inside `std.concurrency.scope` can `yield s` on `WouldBlock`.
#[derive(Debug, Clone, PartialEq)]
pub struct TcpTryRead {
    pub handle: UserDataHandle,
    pub max_bytes: i64,
}
impl_record_effect!(TcpTryRead, "Tcp-Try-Read", {
    handle: UserDataHandle => "handle",
    max_bytes: i64 => "max-bytes",
});

/// Capability-gated TCP socket close effect (`effect Tcp-Close`).
#[derive(Debug, Clone, PartialEq)]
pub struct TcpClose(pub UserDataHandle);
impl_newtype_effect!(TcpClose, "Tcp-Close", UserDataHandle);

/// Capability-gated shell command effect (`effect Exec-Shell`), invoked
/// explicitly via `std.os.exec-shell` (shell-free backticks target `Exec-Proc`).
/// Core KikkoScript stays `#![no_std]` and zero-ambient-capability; hosts
/// explicitly opt in via `Host::with_shell()` or mock via `handle`.
#[derive(Debug, Clone, PartialEq)]
pub struct ExecShell(pub String);
impl_newtype_effect!(ExecShell, "Exec-Shell", String);

/// Capability-gated structured argv subprocess effect (`effect Exec`; takes
/// `[program, arg1, arg2, ...]`, bypassing `/bin/sh` completely).
#[derive(Debug, Clone, PartialEq)]
pub struct Exec(pub Vec<String>);
impl_newtype_effect!(Exec, "Exec", Vec<String>);

/// Working directory specification for [`ExecProc`] and [`ExecInteractive`],
/// matching `std.os`'s `type Proc-Cwd = | Cwd-Path String | Cwd-Dir (Dir-Cap, String)`.
#[derive(Debug, Clone, PartialEq)]
pub enum ProcCwd {
    Path(String),
    Dir(UserDataHandle, String),
}

impl Inject for ProcCwd {
    fn serialize(param: Self) -> Data {
        match param {
            Self::Path(s) => Data::label("Cwd-Path", String::serialize(s)),
            Self::Dir(handle, rel) => Data::label(
                "Cwd-Dir",
                Data::tuple(vec![
                    UserDataHandle::serialize(handle),
                    String::serialize(rel),
                ]),
            ),
        }
    }
    fn deserialize(param: Data) -> Option<Self> {
        Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
    }
    fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match param {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                match tag.as_str() {
                    "Cwd-Path" => String::deserialize_bounded(inner, depth - 1).map(Self::Path),
                    "Cwd-Dir" => match inner {
                        Data::Tuple(elems) if elems.len() == 2 => {
                            let mut it = elems.into_vec().into_iter();
                            let handle = UserDataHandle::deserialize_bounded(it.next()?, depth - 1)?;
                            let rel = String::deserialize_bounded(it.next()?, depth - 1)?;
                            Some(Self::Dir(handle, rel))
                        }
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn ty() -> Ty {
        let mut variants = BTreeMap::new();
        variants.insert(String::from("Cwd-Path"), String::ty());
        variants.insert(
            String::from("Cwd-Dir"),
            Ty::Tuple(vec![UserDataHandle::ty(), String::ty()]),
        );
        Ty::Variant(FieldRow::from_fields(variants, Some(RowVarId(0))))
    }
}

/// Standard-input payload for [`ExecProc`], matching `std.os`'s
/// `type Proc-Stdin = | Stdin-Bytes Bytes | Stdin-Secret Secret-Bytes`.
#[derive(Debug, Clone, PartialEq)]
pub enum ProcStdin {
    Bytes(Bytes),
    Secret(SecretBytes),
}

impl ProcStdin {
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        match self {
            Self::Bytes(b) => b.0.as_slice(),
            Self::Secret(s) => s.as_bytes(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    #[inline]
    pub fn is_secret(&self) -> bool {
        matches!(self, Self::Secret(_))
    }
}

impl Inject for ProcStdin {
    fn serialize(param: Self) -> Data {
        match param {
            Self::Bytes(b) => Data::label("Stdin-Bytes", Bytes::serialize(b)),
            Self::Secret(s) => Data::label("Stdin-Secret", SecretBytes::serialize(s)),
        }
    }
    fn deserialize(param: Data) -> Option<Self> {
        Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
    }
    fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match param {
            Data::Label(lbl) if lbl.opaque().is_none() => {
                let (tag, inner) = lbl.into_parts();
                match tag.as_str() {
                    "Stdin-Bytes" => Bytes::deserialize_bounded(inner, depth - 1).map(Self::Bytes),
                    "Stdin-Secret" => {
                        SecretBytes::deserialize_bounded(inner, depth - 1).map(Self::Secret)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn ty() -> Ty {
        Ty::Named(String::from("Proc-Stdin"), Vec::new())
    }
}

/// Structured shell-free subprocess invocation (`effect Exec-Proc`; bypasses
/// `/bin/sh -c` completely with explicit `argv`, optional `cwd` (`Cwd-Path` or
/// jailed `Cwd-Dir`), `Proc-Stdin` (`Stdin-Bytes` or zeroize-on-drop
/// `Stdin-Secret`), and explicit clean `env`).
#[derive(Debug, Clone, PartialEq)]
pub struct ExecProc {
    pub argv: Vec<String>,
    pub cwd: Option<ProcCwd>,
    pub stdin: ProcStdin,
    pub env: Option<BTreeMap<String, String>>,
    pub timeout_ms: Option<i64>,
}
impl_record_effect!(ExecProc, "Exec-Proc", {
    argv: Vec<String> => "argv",
    cwd: Option<ProcCwd> => "cwd",
    stdin: ProcStdin => "stdin",
    env: Option<BTreeMap<String, String>> => "env",
    timeout_ms: Option<i64> => "timeout-ms",
});

/// Bounded parallel shell-free subprocess batch invocation (`effect Exec-Proc-Batch`;
/// takes `(max-parallel, [Proc-Req])` and returns `List[Result[Proc-Output, Proc-Error]]`
/// preserving exact input order).
#[derive(Debug, Clone, PartialEq)]
pub struct ExecProcBatch(pub (i64, Vec<ExecProc>));
impl_newtype_effect!(ExecProcBatch, "Exec-Proc-Batch", (i64, Vec<ExecProc>));

/// Options record for [`ExecProcBatchOpts`] (`std.os.exec-proc-batch-opts`),
/// matching `record Batch-Opts = { max-concurrency :: Int, fail-fast :: Bool }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BatchOpts {
    pub max_concurrency: i64,
    pub fail_fast: bool,
}
impl_record_inject!(BatchOpts, {
    max_concurrency: i64 => "max-concurrency",
    fail_fast: bool => "fail-fast",
});

/// Bounded parallel shell-free subprocess batch invocation with options
/// (`effect Exec-Proc-Batch-Opts`; takes `(Batch-Opts, [Proc-Req])` and returns
/// `List[Result[Proc-Output, Proc-Error]]` preserving exact input order).
#[derive(Debug, Clone, PartialEq)]
pub struct ExecProcBatchOpts(pub (BatchOpts, Vec<ExecProc>));
impl_newtype_effect!(
    ExecProcBatchOpts,
    "Exec-Proc-Batch-Opts",
    (BatchOpts, Vec<ExecProc>)
);

/// Captured structured output returned as `Ok Proc-Output` by `Exec-Proc`
/// (including non-zero exit codes and optional Unix termination signal so
/// callers can inspect `exit-code` and `signal` directly).
#[derive(Debug, Clone, PartialEq)]
pub struct ProcOutput {
    pub stdout: Bytes,
    pub stderr: Bytes,
    pub exit_code: i64,
    pub signal: Option<i64>,
}
impl_record_inject!(ProcOutput, {
    stdout: Bytes => "stdout",
    stderr: Bytes => "stderr",
    exit_code: i64 => "exit-code",
    signal: Option<i64> => "signal",
});

/// Structured failure ADT returned as `Err Proc-Error` by `Exec-Proc`.
#[derive(Debug, Clone, PartialEq)]
pub enum ProcError {
    Denied(String),
    SpawnFailed(String),
    Timeout(String),
    OutputLimit(String),
    IoError(String),
}

impl Inject for ProcError {
    fn serialize(param: Self) -> Data {
        match param {
            Self::Denied(s) => Data::label("Proc-Denied", String::serialize(s)),
            Self::SpawnFailed(s) => Data::label("Proc-Spawn-Failed", String::serialize(s)),
            Self::Timeout(s) => Data::label("Proc-Timeout", String::serialize(s)),
            Self::OutputLimit(s) => Data::label("Proc-Output-Limit", String::serialize(s)),
            Self::IoError(s) => Data::label("Proc-Io-Error", String::serialize(s)),
        }
    }
    fn deserialize(param: Data) -> Option<Self> {
        Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
    }
    fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match param {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                match tag.as_str() {
                    "Proc-Denied" => String::deserialize_bounded(inner, depth - 1).map(Self::Denied),
                    "Proc-Spawn-Failed" => {
                        String::deserialize_bounded(inner, depth - 1).map(Self::SpawnFailed)
                    }
                    "Proc-Timeout" => {
                        String::deserialize_bounded(inner, depth - 1).map(Self::Timeout)
                    }
                    "Proc-Output-Limit" => {
                        String::deserialize_bounded(inner, depth - 1).map(Self::OutputLimit)
                    }
                    "Proc-Io-Error" => {
                        String::deserialize_bounded(inner, depth - 1).map(Self::IoError)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn ty() -> Ty {
        let mut variants = BTreeMap::new();
        for tag in [
            "Proc-Denied",
            "Proc-Spawn-Failed",
            "Proc-Timeout",
            "Proc-Output-Limit",
            "Proc-Io-Error",
        ] {
            variants.insert(String::from(tag), String::ty());
        }
        Ty::Variant(FieldRow::from_fields(variants, Some(RowVarId(0))))
    }
}

/// Sandboxed raw binary file read capability (`effect Read-Bytes`; returns
/// `Result Bytes String` without rejecting non-UTF-8 files).
#[derive(Debug, Clone, PartialEq)]
pub struct ReadBytes(pub String);
impl_newtype_effect!(ReadBytes, "Read-Bytes", String);

/// Exact POSIX filesystem entry kind returned by `Fs-Lstat` and `Dir-Lstat`
/// without following symlinks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FsEntryKind {
    File,
    Dir,
    Symlink,
    Fifo,
    Socket,
    CharDev,
    BlockDev,
    Other,
}

impl Inject for FsEntryKind {
    fn serialize(param: Self) -> Data {
        let tag = match param {
            Self::File => "Fs-File",
            Self::Dir => "Fs-Dir",
            Self::Symlink => "Fs-Symlink",
            Self::Fifo => "Fs-Fifo",
            Self::Socket => "Fs-Socket",
            Self::CharDev => "Fs-Char-Dev",
            Self::BlockDev => "Fs-Block-Dev",
            Self::Other => "Fs-Other",
        };
        Data::label(tag, Data::Unit)
    }
    fn deserialize(param: Data) -> Option<Self> {
        Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
    }
    fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match param {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                if inner != Data::Unit {
                    return None;
                }
                match tag.as_str() {
                    "Fs-File" => Some(Self::File),
                    "Fs-Dir" => Some(Self::Dir),
                    "Fs-Symlink" => Some(Self::Symlink),
                    "Fs-Fifo" => Some(Self::Fifo),
                    "Fs-Socket" => Some(Self::Socket),
                    "Fs-Char-Dev" => Some(Self::CharDev),
                    "Fs-Block-Dev" => Some(Self::BlockDev),
                    "Fs-Other" => Some(Self::Other),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn ty() -> Ty {
        let mut variants = BTreeMap::new();
        for tag in [
            "Fs-File",
            "Fs-Dir",
            "Fs-Symlink",
            "Fs-Fifo",
            "Fs-Socket",
            "Fs-Char-Dev",
            "Fs-Block-Dev",
            "Fs-Other",
        ] {
            variants.insert(String::from(tag), Ty::Unit);
        }
        Ty::Variant(FieldRow::from_fields(variants, Some(RowVarId(0))))
    }
}

/// Metadata record returned by `Fs-Lstat`, `Dir-Lstat`, and `Dir-Stat`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FsStat {
    pub kind: FsEntryKind,
    pub mode: i64,
    pub size: i64,
    pub uid: i64,
    pub gid: i64,
    pub nlink: i64,
    pub dev: i64,
    pub ino: i64,
    pub mtime_ms: i64,
}
impl_record_inject!(FsStat, {
    kind: FsEntryKind => "kind",
    mode: i64 => "mode",
    size: i64 => "size",
    uid: i64 => "uid",
    gid: i64 => "gid",
    nlink: i64 => "nlink",
    dev: i64 => "dev",
    ino: i64 => "ino",
    mtime_ms: i64 => "mtime-ms",
});

/// Sandboxed `lstat` capability (`effect Fs-Lstat`; inspects entry type and
/// mode bits inside a jailed read root without following the final symlink).
#[derive(Debug, Clone, PartialEq)]
pub struct FsLstat(pub String);
impl_newtype_effect!(FsLstat, "Fs-Lstat", String);

/// Cryptographically secure OS random bytes capability (`effect Csprng-Bytes`;
/// `Int -> Result Bytes String`, strictly separate from SplitMix64 `Random`).
#[derive(Debug, Clone, PartialEq)]
pub struct CsprngBytes(pub i64);
impl_newtype_effect!(CsprngBytes, "Csprng-Bytes", i64);

/// Real, effective, and optional saved-set / filesystem POSIX user IDs returned by `Os-Uid`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OsUidInfo {
    pub uid: i64,
    pub euid: i64,
    pub svuid: Option<i64>,
    pub fsuid: Option<i64>,
}
impl_record_inject!(OsUidInfo, {
    uid: i64 => "uid",
    euid: i64 => "euid",
    svuid: Option<i64> => "svuid",
    fsuid: Option<i64> => "fsuid",
});

/// Fork-free process user ID inspection capability (`effect Os-Uid`).
#[derive(Debug, Clone, PartialEq)]
pub struct OsUid(pub ());
impl_newtype_effect!(OsUid, "Os-Uid", ());

/// Fork-free process umask inspection capability (`effect Os-Umask`).
#[derive(Debug, Clone, PartialEq)]
pub struct OsUmask(pub ());
impl_newtype_effect!(OsUmask, "Os-Umask", ());

/// Atomic `0o700` temporary directory creation capability (`effect Fs-Mktemp-Dir`).
#[derive(Debug, Clone, PartialEq)]
pub struct FsMktempDir(pub String);
impl_newtype_effect!(FsMktempDir, "Fs-Mktemp-Dir", String);

/// Return payload of `Fs-Mktemp-Dir`: created absolute path paired with a
/// jailed read-write `Dir-Cap` handle.
#[derive(Debug, Clone, PartialEq)]
pub struct MktempDirResult {
    pub path: String,
    pub dir: UserDataHandle,
}
impl_record_inject!(MktempDirResult, {
    path: String => "path",
    dir: UserDataHandle => "dir",
});

/// Jailed directory capability (`Dir-Cap`): read UTF-8 file inside `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirReadFile {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirReadFile, "Dir-Read-File", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): read raw `Bytes` file inside `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirReadBytes {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirReadBytes, "Dir-Read-Bytes", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Payload for [`DirWriteBytes`] and [`DirWriteBytesSync`], matching `std.os`'s
/// `type Dir-Write-Data = | Write-Bytes Bytes | Write-Secret Secret-Bytes`.
#[derive(Debug, Clone, PartialEq)]
pub enum DirWriteData {
    Bytes(Bytes),
    Secret(SecretBytes),
}

impl DirWriteData {
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        match self {
            Self::Bytes(b) => b.0.as_slice(),
            Self::Secret(s) => s.as_bytes(),
        }
    }

    #[inline]
    pub fn is_secret(&self) -> bool {
        matches!(self, Self::Secret(_))
    }
}

impl Inject for DirWriteData {
    fn serialize(param: Self) -> Data {
        match param {
            Self::Bytes(b) => Data::label("Write-Bytes", Bytes::serialize(b)),
            Self::Secret(s) => Data::label("Write-Secret", SecretBytes::serialize(s)),
        }
    }
    fn deserialize(param: Data) -> Option<Self> {
        Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
    }
    fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match param {
            Data::Label(lbl) if lbl.opaque().is_none() => {
                let (tag, inner) = lbl.into_parts();
                match tag.as_str() {
                    "Write-Bytes" => Bytes::deserialize_bounded(inner, depth - 1).map(Self::Bytes),
                    "Write-Secret" => {
                        SecretBytes::deserialize_bounded(inner, depth - 1).map(Self::Secret)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn ty() -> Ty {
        Ty::Named(String::from("Dir-Write-Data"), Vec::new())
    }
}

/// Jailed directory capability (`Dir-Cap`): atomically write `DirWriteData`
/// (`Write-Bytes` or zeroize-on-drop `Write-Secret`) inside writable `dir`
/// with optional explicit POSIX mode (`None` defaults to `0o600`; `Some m` accepts `0..=0o777`,
/// with `Write-Secret` further rejecting group/world bits `0o077`).
#[derive(Debug, Clone, PartialEq)]
pub struct DirWriteBytes {
    pub dir: UserDataHandle,
    pub path: String,
    pub data: DirWriteData,
    pub mode: Option<i64>,
}
impl_record_effect!(DirWriteBytes, "Dir-Write-Bytes", {
    dir: UserDataHandle => "dir",
    path: String => "path",
    data: DirWriteData => "data",
    mode: Option<i64> => "mode",
});

/// Jailed directory capability (`Dir-Cap`): atomically write `DirWriteData`
/// (`Write-Bytes` or zeroize-on-drop `Write-Secret`) inside writable `dir`
/// with `File::sync_all()` durability before atomic `rename`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirWriteBytesSync {
    pub dir: UserDataHandle,
    pub path: String,
    pub data: DirWriteData,
    pub mode: Option<i64>,
}
impl_record_effect!(DirWriteBytesSync, "Dir-Write-Bytes-Sync", {
    dir: UserDataHandle => "dir",
    path: String => "path",
    data: DirWriteData => "data",
    mode: Option<i64> => "mode",
});

/// Directory capability lookup effect (`effect Dir-Lookup`; `String -> Result Dir-Cap String`).
#[derive(Debug, Clone, PartialEq)]
pub struct DirLookup(pub String);
impl_newtype_effect!(DirLookup, "Dir-Lookup", String);

/// Directory capability enumeration effect (`effect Dir-Caps`; `() -> List[String]`).
#[derive(Debug, Clone, PartialEq)]
pub struct DirCaps(pub ());
impl_newtype_effect!(DirCaps, "Dir-Caps", ());

/// Jailed directory capability (`Dir-Cap`): `lstat` entry inside `dir` without following symlinks.
#[derive(Debug, Clone, PartialEq)]
pub struct DirLstat {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirLstat, "Dir-Lstat", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): sorted directory listing inside `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirList {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirList, "Dir-List", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): atomic-mode `mkdir` inside writable `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirMkdir {
    pub dir: UserDataHandle,
    pub path: String,
    pub mode: i64,
}
impl_record_effect!(DirMkdir, "Dir-Mkdir", {
    dir: UserDataHandle => "dir",
    path: String => "path",
    mode: i64 => "mode",
});

/// Jailed directory capability (`Dir-Cap`): `chmod` non-symlink entry inside writable `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirChmod {
    pub dir: UserDataHandle,
    pub path: String,
    pub mode: i64,
}
impl_record_effect!(DirChmod, "Dir-Chmod", {
    dir: UserDataHandle => "dir",
    path: String => "path",
    mode: i64 => "mode",
});

/// Jailed directory capability (`Dir-Cap`): remove a single file, symlink, or empty dir inside writable `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirRemove {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirRemove, "Dir-Remove", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): returns the canonical root path string of `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirPathQuery(pub UserDataHandle);
impl_newtype_effect!(DirPathQuery, "Dir-Path-Query", UserDataHandle);

/// Jailed directory capability (`Dir-Cap`): recursively creates directories inside writable `dir`
/// with an atomic POSIX mode (`0..=0o777`).
#[derive(Debug, Clone, PartialEq)]
pub struct DirMkdirAll {
    pub dir: UserDataHandle,
    pub path: String,
    pub mode: i64,
}
impl_record_effect!(DirMkdirAll, "Dir-Mkdir-All", {
    dir: UserDataHandle => "dir",
    path: String => "path",
    mode: i64 => "mode",
});

/// Jailed directory capability (`Dir-Cap`): recursively removes an entry inside writable `dir`
/// without following symlinks (never removes capability root).
#[derive(Debug, Clone, PartialEq)]
pub struct DirRemoveAll {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirRemoveAll, "Dir-Remove-All", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): creates a symlink inside writable `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirSymlink {
    pub dir: UserDataHandle,
    pub target: String,
    pub link_path: String,
}
impl_record_effect!(DirSymlink, "Dir-Symlink", {
    dir: UserDataHandle => "dir",
    target: String => "target",
    link_path: String => "link-path",
});

/// Jailed directory capability (`Dir-Cap`): reads the raw symlink target inside `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirReadlink {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirReadlink, "Dir-Readlink", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): atomically renames `from` to `to` within the same writable `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirRename {
    pub dir: UserDataHandle,
    pub from: String,
    pub to: String,
}
impl_record_effect!(DirRename, "Dir-Rename", {
    dir: UserDataHandle => "dir",
    from: String => "from",
    to: String => "to",
});

/// Jailed directory capability (`Dir-Cap`): open an attenuated subdirectory capability inside `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirOpenSub {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirOpenSub, "Dir-Open-Sub", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): attenuate `dir` into a read-only capability.
#[derive(Debug, Clone, PartialEq)]
pub struct DirDowngradeRo(pub UserDataHandle);
impl_newtype_effect!(DirDowngradeRo, "Dir-Downgrade-Ro", UserDataHandle);

/// Jailed directory capability (`Dir-Cap`): symlink-following `stat` strictly inside `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirStat {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirStat, "Dir-Stat", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): bounded recursive listing inside `dir` without following symlinks.
#[derive(Debug, Clone, PartialEq)]
pub struct DirWalk {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirWalk, "Dir-Walk", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Single directory walk entry returned by `Dir-Walk-Entries`, pairing the
/// relative POSIX path with its symlink-safe `Fs-Stat` metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirWalkEntry {
    pub path: String,
    pub stat: FsStat,
}
impl_record_inject!(DirWalkEntry, {
    path: String => "path",
    stat: FsStat => "stat",
});

/// Jailed directory capability (`Dir-Cap`): bounded recursive listing inside
/// `dir` without following symlinks, returning `(path, stat)` entries.
#[derive(Debug, Clone, PartialEq)]
pub struct DirWalkEntries {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirWalkEntries, "Dir-Walk-Entries", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): streaming FIPS 180-4 SHA-256 hex digest of a regular file inside `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirSha256Hex {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirSha256Hex, "Dir-Sha256-Hex", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): streaming FIPS 180-4 raw 32-byte SHA-256 digest of a regular file inside `dir`.
#[derive(Debug, Clone, PartialEq)]
pub struct DirSha256Bytes {
    pub dir: UserDataHandle,
    pub path: String,
}
impl_record_effect!(DirSha256Bytes, "Dir-Sha256-Bytes", {
    dir: UserDataHandle => "dir",
    path: String => "path",
});

/// Jailed directory capability (`Dir-Cap`): recursively remove a temporary
/// directory created via `Fs-Mktemp-Dir`, revoking its capability handle and
/// releasing its per-host quota slot.
#[derive(Debug, Clone, PartialEq)]
pub struct DirRemoveTemp(pub UserDataHandle);
impl_newtype_effect!(DirRemoveTemp, "Dir-Remove-Temp", UserDataHandle);

/// Process argument vector capability (`effect Os-Args`; `() -> [String]`).
#[derive(Debug, Clone, PartialEq)]
pub struct OsArgs(pub ());
impl_newtype_effect!(OsArgs, "Os-Args", ());

/// Capability-gated bounded wall-clock sleep (`effect Clock-Sleep`; `Int -> ()` milliseconds).
#[derive(Debug, Clone, PartialEq)]
pub struct ClockSleep(pub i64);
impl_newtype_effect!(ClockSleep, "Clock-Sleep", i64);

/// Current process ID inspection capability (`effect Os-Pid`; `() -> Int`).
#[derive(Debug, Clone, PartialEq)]
pub struct OsPid(pub ());
impl_newtype_effect!(OsPid, "Os-Pid", ());

/// Current working directory query capability (`effect Os-Cwd`; `() -> Result String String`).
#[derive(Debug, Clone, PartialEq)]
pub struct OsCwd(pub ());
impl_newtype_effect!(OsCwd, "Os-Cwd", ());

/// Executable `PATH` lookup capability (`effect Os-Which`; `String -> Option String`).
#[derive(Debug, Clone, PartialEq)]
pub struct OsWhich(pub String);
impl_newtype_effect!(OsWhich, "Os-Which", String);

/// Interactive stdio-inheriting shell-free subprocess execution (`effect Exec-Interactive`).
#[derive(Debug, Clone, PartialEq)]
pub struct ExecInteractive {
    pub argv: Vec<String>,
    pub cwd: Option<ProcCwd>,
    pub env: Option<BTreeMap<String, String>>,
}
impl_record_effect!(ExecInteractive, "Exec-Interactive", {
    argv: Vec<String> => "argv",
    cwd: Option<ProcCwd> => "cwd",
    env: Option<BTreeMap<String, String>> => "env",
});

/// Standard error write effect (`effect Write-Err`).
#[derive(Debug, Clone, PartialEq)]
pub struct WriteErr(pub Data);
impl_newtype_effect!(WriteErr, "Write-Err", Data);

/// Flush stdout/stderr streams (`effect Flush`).
#[derive(Debug, Clone, PartialEq)]
pub struct Flush(pub ());
impl_newtype_effect!(Flush, "Flush", ());

/// Read a single UTF-8 line from stdin (`effect Read-Line`; `() -> Option String`).
#[derive(Debug, Clone, PartialEq)]
pub struct ReadLine(pub ());
impl_newtype_effect!(ReadLine, "Read-Line", ());

/// Read entire UTF-8 stdin up to configured byte limit (`effect Read-Stdin`; `() -> Result String String`).
#[derive(Debug, Clone, PartialEq)]
pub struct ReadStdin(pub ());
impl_newtype_effect!(ReadStdin, "Read-Stdin", ());

/// Read entire raw stdin bytes up to configured byte limit (`effect Read-Stdin-Bytes`; `() -> Result Bytes String`).
#[derive(Debug, Clone, PartialEq)]
pub struct ReadStdinBytes(pub ());
impl_newtype_effect!(ReadStdinBytes, "Read-Stdin-Bytes", ());

/// Read a password or passphrase from an interactive terminal with echo disabled
/// (`effect Read-Password`; `String -> Result[Option[String], String]`).
#[derive(Debug, Clone, PartialEq)]
pub struct ReadPassword(pub String);
impl_newtype_effect!(ReadPassword, "Read-Password", String);

/// Read a password or passphrase from an interactive terminal with echo disabled
/// into a zeroize-on-drop `Secret-Bytes` buffer
/// (`effect Read-Password-Secret`; `String -> Result[Option[Secret-Bytes], String]`).
#[derive(Debug, Clone, PartialEq)]
pub struct ReadPasswordSecret(pub String);
impl_newtype_effect!(ReadPasswordSecret, "Read-Password-Secret", String);

/// Inspect whether `:stdin`, `:stdout`, or `:stderr` is attached to a TTY (`effect Is-Tty`).
#[derive(Debug, Clone, PartialEq)]
pub struct IsTty(pub Data);
impl_newtype_effect!(IsTty, "Is-Tty", Data);

/// Clean process termination effect unwinding all active `defer` blocks LIFO (`effect Exit`).
#[derive(Debug, Clone, PartialEq)]
pub struct Exit(pub i64);
impl_newtype_effect!(Exit, "Exit", i64);

/// Terminal raw-mode enter effect (`effect Term-Enter-Raw`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermEnterRaw(pub ());
impl_newtype_effect!(TermEnterRaw, "Term-Enter-Raw", ());

/// Terminal raw-mode exit effect (`effect Term-Exit-Raw`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermExitRaw(pub ());
impl_newtype_effect!(TermExitRaw, "Term-Exit-Raw", ());

/// Terminal alternate-screen enter effect (`effect Term-Enter-Alt`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermEnterAlt(pub ());
impl_newtype_effect!(TermEnterAlt, "Term-Enter-Alt", ());

/// Terminal alternate-screen exit effect (`effect Term-Exit-Alt`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermExitAlt(pub ());
impl_newtype_effect!(TermExitAlt, "Term-Exit-Alt", ());

/// Hide terminal cursor (`effect Term-Hide-Cursor`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermHideCursor(pub ());
impl_newtype_effect!(TermHideCursor, "Term-Hide-Cursor", ());

/// Show terminal cursor (`effect Term-Show-Cursor`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermShowCursor(pub ());
impl_newtype_effect!(TermShowCursor, "Term-Show-Cursor", ());

/// Query terminal dimensions `(cols, rows)` (`effect Term-Size`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermSize(pub ());
impl_newtype_effect!(TermSize, "Term-Size", ());

/// Write raw ANSI frame buffer to terminal and flush (`effect Term-Write`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermWrite(pub String);
impl_newtype_effect!(TermWrite, "Term-Write", String);

/// Read next terminal event with millisecond timeout (`effect Term-Read-Event`).
#[derive(Debug, Clone, PartialEq)]
pub struct TermReadEvent(pub i64);
impl_newtype_effect!(TermReadEvent, "Term-Read-Event", i64);

/// Decoded terminal keyboard input key matching `std.term.Term-Key`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TermKey {
    Char(String),
    Enter,
    Esc,
    Tab,
    Backtab,
    Backspace,
    Delete,
    Up,
    Down,
    Left,
    Right,
    Home,
    End,
    PageUp,
    PageDown,
    Ctrl(String),
    Alt(String),
    F(i64),
    Unknown(String),
}

impl Inject for TermKey {
    fn serialize(param: Self) -> Data {
        match param {
            Self::Char(s) => Data::label("Key-Char", String::serialize(s)),
            Self::Enter => Data::label("Key-Enter", Data::Unit),
            Self::Esc => Data::label("Key-Esc", Data::Unit),
            Self::Tab => Data::label("Key-Tab", Data::Unit),
            Self::Backtab => Data::label("Key-Backtab", Data::Unit),
            Self::Backspace => Data::label("Key-Backspace", Data::Unit),
            Self::Delete => Data::label("Key-Delete", Data::Unit),
            Self::Up => Data::label("Key-Up", Data::Unit),
            Self::Down => Data::label("Key-Down", Data::Unit),
            Self::Left => Data::label("Key-Left", Data::Unit),
            Self::Right => Data::label("Key-Right", Data::Unit),
            Self::Home => Data::label("Key-Home", Data::Unit),
            Self::End => Data::label("Key-End", Data::Unit),
            Self::PageUp => Data::label("Key-Page-Up", Data::Unit),
            Self::PageDown => Data::label("Key-Page-Down", Data::Unit),
            Self::Ctrl(s) => Data::label("Key-Ctrl", String::serialize(s)),
            Self::Alt(s) => Data::label("Key-Alt", String::serialize(s)),
            Self::F(n) => Data::label("Key-F", i64::serialize(n)),
            Self::Unknown(s) => Data::label("Key-Unknown", String::serialize(s)),
        }
    }
    fn deserialize(param: Data) -> Option<Self> {
        Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
    }
    fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match param {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                match tag.as_str() {
                    "Key-Char" => String::deserialize_bounded(inner, depth - 1).map(Self::Char),
                    "Key-Enter" if inner == Data::Unit => Some(Self::Enter),
                    "Key-Esc" if inner == Data::Unit => Some(Self::Esc),
                    "Key-Tab" if inner == Data::Unit => Some(Self::Tab),
                    "Key-Backtab" if inner == Data::Unit => Some(Self::Backtab),
                    "Key-Backspace" if inner == Data::Unit => Some(Self::Backspace),
                    "Key-Delete" if inner == Data::Unit => Some(Self::Delete),
                    "Key-Up" if inner == Data::Unit => Some(Self::Up),
                    "Key-Down" if inner == Data::Unit => Some(Self::Down),
                    "Key-Left" if inner == Data::Unit => Some(Self::Left),
                    "Key-Right" if inner == Data::Unit => Some(Self::Right),
                    "Key-Home" if inner == Data::Unit => Some(Self::Home),
                    "Key-End" if inner == Data::Unit => Some(Self::End),
                    "Key-Page-Up" if inner == Data::Unit => Some(Self::PageUp),
                    "Key-Page-Down" if inner == Data::Unit => Some(Self::PageDown),
                    "Key-Ctrl" => String::deserialize_bounded(inner, depth - 1).map(Self::Ctrl),
                    "Key-Alt" => String::deserialize_bounded(inner, depth - 1).map(Self::Alt),
                    "Key-F" => i64::deserialize_bounded(inner, depth - 1).map(Self::F),
                    "Key-Unknown" => {
                        String::deserialize_bounded(inner, depth - 1).map(Self::Unknown)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn ty() -> Ty {
        let mut variants = BTreeMap::new();
        variants.insert(String::from("Key-Char"), String::ty());
        for tag in [
            "Key-Enter",
            "Key-Esc",
            "Key-Tab",
            "Key-Backtab",
            "Key-Backspace",
            "Key-Delete",
            "Key-Up",
            "Key-Down",
            "Key-Left",
            "Key-Right",
            "Key-Home",
            "Key-End",
            "Key-Page-Up",
            "Key-Page-Down",
        ] {
            variants.insert(String::from(tag), Ty::Unit);
        }
        variants.insert(String::from("Key-Ctrl"), String::ty());
        variants.insert(String::from("Key-Alt"), String::ty());
        variants.insert(String::from("Key-F"), i64::ty());
        variants.insert(String::from("Key-Unknown"), String::ty());
        Ty::Variant(FieldRow::from_fields(variants, Some(RowVarId(0))))
    }
}

/// Decoded terminal event matching `std.term.Term-Event`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TermEvent {
    Key(TermKey),
    Resize(i64, i64),
    Timeout,
    Eof,
}

impl Inject for TermEvent {
    fn serialize(param: Self) -> Data {
        match param {
            Self::Key(k) => Data::label("Ev-Key", TermKey::serialize(k)),
            Self::Resize(cols, rows) => {
                Data::label("Ev-Resize", Data::tuple(vec![i64::serialize(cols), i64::serialize(rows)]))
            }
            Self::Timeout => Data::label("Ev-Timeout", Data::Unit),
            Self::Eof => Data::label("Ev-Eof", Data::Unit),
        }
    }
    fn deserialize(param: Data) -> Option<Self> {
        Self::deserialize_bounded(param, MAX_INJECT_DEPTH)
    }
    fn deserialize_bounded(param: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match param {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                match tag.as_str() {
                    "Ev-Key" => TermKey::deserialize_bounded(inner, depth - 1).map(Self::Key),
                    "Ev-Resize" => match inner {
                        Data::Tuple(elems) if elems.len() == 2 => {
                            let mut it = elems.into_vec().into_iter();
                            let c = i64::deserialize_bounded(it.next()?, depth - 1)?;
                            let r = i64::deserialize_bounded(it.next()?, depth - 1)?;
                            Some(Self::Resize(c, r))
                        }
                        _ => None,
                    },
                    "Ev-Timeout" if inner == Data::Unit => Some(Self::Timeout),
                    "Ev-Eof" if inner == Data::Unit => Some(Self::Eof),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn ty() -> Ty {
        let mut variants = BTreeMap::new();
        variants.insert(String::from("Ev-Key"), TermKey::ty());
        variants.insert(String::from("Ev-Resize"), Ty::Tuple(vec![i64::ty(), i64::ty()]));
        variants.insert(String::from("Ev-Timeout"), Ty::Unit);
        variants.insert(String::from("Ev-Eof"), Ty::Unit);
        Ty::Variant(FieldRow::from_fields(variants, Some(RowVarId(0))))
    }
}

/// Capability-gated host-backed data-parallel map effect (`effect Par-Map`),
/// backing `std.par.{ map, filter, flat-map }`.
///
/// Sealed by default in `Host::sandbox` and `Host::new`; hosts opt in via
/// `Host::with_par()` (and optionally cap worker threads via
/// `Host::with_max_parallel_threads(n)`).
#[derive(Debug, Clone, PartialEq)]
pub struct ParMap(pub (Data, alloc::vec::Vec<Data>));
impl_newtype_effect!(ParMap, "Par-Map", (Data, Vec<Data>));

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

#[cfg(feature = "std")]
impl ProcError {
    pub(crate) fn into_message(self) -> String {
        match self {
            Self::Denied(s)
            | Self::SpawnFailed(s)
            | Self::Timeout(s)
            | Self::OutputLimit(s)
            | Self::IoError(s) => s,
        }
    }
}

#[cfg(feature = "std")]
struct PipeReadOutcome {
    buf: Vec<u8>,
    item_truncated: bool,
    batch_truncated: bool,
}

#[cfg(feature = "std")]
fn spawn_bounded_pipe_reader<R: io::Read + Send + 'static>(
    thread_name: &str,
    pipe: Option<R>,
    limit: u64,
    truncated_flag: alloc::sync::Arc<std::sync::atomic::AtomicBool>,
    shared_budget: Option<alloc::sync::Arc<std::sync::atomic::AtomicUsize>>,
    batch_truncated_flag: Option<alloc::sync::Arc<std::sync::atomic::AtomicBool>>,
) -> Result<std::sync::mpsc::Receiver<Result<PipeReadOutcome, io::Error>>, io::Error> {
    use std::sync::{atomic::Ordering, mpsc};

    const CHUNK_SIZE: usize = 8 * 1024;

    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .name(String::from(thread_name))
        .spawn(move || {
            let res = (|| -> Result<PipeReadOutcome, io::Error> {
                let mut buf = Vec::new();
                let mut item_truncated = false;
                let mut batch_truncated = false;
                if let Some(mut p) = pipe {
                    let mut chunk = [0u8; CHUNK_SIZE];
                    loop {
                        if truncated_flag.load(Ordering::Acquire) {
                            break;
                        }
                        match p.read(&mut chunk) {
                            Ok(0) => break,
                            Ok(n) => {
                                let next_len = (buf.len() as u64).saturating_add(n as u64);
                                if next_len > limit {
                                    item_truncated = true;
                                    truncated_flag.store(true, Ordering::Release);
                                    break;
                                }
                                if let Some(ref budget) = shared_budget {
                                    let mut avail = budget.load(Ordering::Acquire);
                                    let debited = loop {
                                        if avail == 0 || n > avail {
                                            break false;
                                        }
                                        match budget.compare_exchange_weak(
                                            avail,
                                            avail - n,
                                            Ordering::AcqRel,
                                            Ordering::Acquire,
                                        ) {
                                            Ok(_) => break true,
                                            Err(actual) => avail = actual,
                                        }
                                    };
                                    if !debited {
                                        batch_truncated = true;
                                        if let Some(ref bf) = batch_truncated_flag {
                                            bf.store(true, Ordering::Release);
                                        }
                                        truncated_flag.store(true, Ordering::Release);
                                        break;
                                    }
                                }
                                buf.extend_from_slice(&chunk[..n]);
                            }
                            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                            Err(err) => return Err(err),
                        }
                    }
                }
                Ok(PipeReadOutcome {
                    buf,
                    item_truncated,
                    batch_truncated,
                })
            })();
            let _ = tx.send(res);
        })?;
    Ok(rx)
}

/// Spawns `cmd` with optional deadlock-free `stdin` piping, concurrent bounded
/// `stdout`/`stderr` reader threads capped at `max_bytes` (and optionally an
/// atomic shared batch output budget across concurrent workers and streams),
/// optional wall-clock timeout, optional batch fail-fast cancellation flag,
/// RAII child cleanup, and bounded pipe-drain joins (preventing hangs when a
/// killed subprocess leaves a grandchild holding stdio open).
#[cfg(feature = "std")]
fn run_child_bounded(
    cmd: &mut std::process::Command,
    label: &str,
    stdin_data: Option<&ProcStdin>,
    max_bytes: usize,
    timeout: Option<std::time::Duration>,
    shared_budget: Option<&alloc::sync::Arc<std::sync::atomic::AtomicUsize>>,
    cancel_flag: Option<&std::sync::atomic::AtomicBool>,
) -> Result<(Vec<u8>, Vec<u8>, std::process::ExitStatus), ProcError> {
    use std::io::Write;
    use std::process::Stdio;
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        mpsc, Arc,
    };
    use std::time::{Duration, Instant};

    const DRAIN_GRACE: Duration = Duration::from_millis(200);

    if cancel_flag.is_some_and(|cf| cf.load(Ordering::Acquire)) {
        return Err(ProcError::Denied(String::from(
            "batch cancelled by fail-fast",
        )));
    }

    let stdin_data = stdin_data.filter(|b| !b.is_empty());
    cmd.stdin(if stdin_data.is_some() {
        Stdio::piped()
    } else {
        Stdio::null()
    })
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());

    let child = cmd
        .spawn()
        .map_err(|err| ProcError::SpawnFailed(format!("{} failed to spawn: {}", label, err)))?;
    let mut guard = ChildGuard(Some(child));

    let max_bytes = crate::host_os::clamp_safe_io_bytes(max_bytes);
    let stdin_pipe = guard.0.as_mut().unwrap().stdin.take();
    let stdout_pipe = guard.0.as_mut().unwrap().stdout.take();
    let stderr_pipe = guard.0.as_mut().unwrap().stderr.take();
    let limit = max_bytes as u64;
    let truncated_flag = Arc::new(AtomicBool::new(false));
    let batch_truncated_flag = shared_budget
        .is_some()
        .then(|| Arc::new(AtomicBool::new(false)));
    let mut timed_out = false;
    let mut cancelled = false;
    let mut exit_status = None;

    let in_rx = match (stdin_pipe, stdin_data) {
        (Some(mut p), Some(stdin_payload)) => {
            // Cloning `ProcStdin::Secret` clones only the `Arc<SecretBytesInner>`
            // handle without allocating any unzeroized heap copy of secret bytes.
            let stdin_owned = stdin_payload.clone();
            let (in_tx, in_rx) = mpsc::channel();
            std::thread::Builder::new()
                .name(String::from("kk-proc-stdin"))
                .spawn(move || {
                    let res = (|| -> Result<(), io::Error> {
                        match p.write_all(stdin_owned.as_slice()) {
                            Ok(()) => {}
                            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => {}
                            Err(e) => return Err(e),
                        }
                        let _ = p.flush();
                        drop(p);
                        Ok(())
                    })();
                    drop(stdin_owned);
                    let _ = in_tx.send(res);
                })
                .map_err(|err| {
                    ProcError::IoError(format!(
                        "{} failed to spawn stdin writer thread: {}",
                        label, err
                    ))
                })?;
            Some(in_rx)
        }
        _ => None,
    };

    let out_rx = spawn_bounded_pipe_reader(
        "kk-proc-stdout",
        stdout_pipe,
        limit,
        Arc::clone(&truncated_flag),
        shared_budget.cloned(),
        batch_truncated_flag.as_ref().map(Arc::clone),
    )
    .map_err(|err| {
        ProcError::IoError(format!(
            "{} failed to spawn stdout reader thread: {}",
            label, err
        ))
    })?;
    let err_rx = spawn_bounded_pipe_reader(
        "kk-proc-stderr",
        stderr_pipe,
        limit,
        Arc::clone(&truncated_flag),
        shared_budget.cloned(),
        batch_truncated_flag.as_ref().map(Arc::clone),
    )
    .map_err(|err| {
        ProcError::IoError(format!(
            "{} failed to spawn stderr reader thread: {}",
            label, err
        ))
    })?;

    let deadline = timeout.and_then(|d| Instant::now().checked_add(d));
    let mut poll_sleep = Duration::from_micros(100);
    loop {
        if cancel_flag.is_some_and(|cf| cf.load(Ordering::Acquire)) {
            cancelled = true;
            if let Some(ref mut ch) = guard.0 {
                let _ = ch.kill();
                let _ = ch.wait();
            }
            guard.0 = None;
            break;
        }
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
                    std::thread::sleep(rem.min(poll_sleep));
                } else {
                    std::thread::sleep(poll_sleep);
                }
                poll_sleep = if poll_sleep < Duration::from_micros(500) {
                    Duration::from_micros(500)
                } else {
                    Duration::from_millis(2)
                };
            }
            Err(err) => {
                drop(guard);
                return Err(ProcError::IoError(format!("{} wait error: {}", label, err)));
            }
        }
    }

    if cancelled || timed_out || truncated_flag.load(Ordering::Acquire) {
        if let Some(rx) = in_rx {
            let _ = rx.recv_timeout(DRAIN_GRACE);
        }
        let _ = out_rx.recv_timeout(DRAIN_GRACE);
        let _ = err_rx.recv_timeout(DRAIN_GRACE);
        if cancelled {
            return Err(ProcError::Denied(String::from(
                "batch cancelled by fail-fast",
            )));
        }
        if timed_out {
            let ms = timeout.map(|d| d.as_millis()).unwrap_or(0);
            return Err(ProcError::Timeout(format!(
                "{} timed out after {} ms",
                label, ms
            )));
        }
        if batch_truncated_flag
            .as_ref()
            .is_some_and(|bf| bf.load(Ordering::Acquire))
        {
            return Err(ProcError::OutputLimit(format!(
                "{} exceeded shared batch output limit",
                label
            )));
        }
        return Err(ProcError::OutputLimit(format!(
            "{} output exceeded maximum limit of {} bytes",
            label, max_bytes
        )));
    }

    if let Some(rx) = in_rx {
        match rx.recv_timeout(Duration::from_secs(2)) {
            Ok(in_res) => {
                in_res.map_err(|e| {
                    ProcError::IoError(format!("{} stdin write error: {}", label, e))
                })?;
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                return Err(ProcError::Timeout(format!(
                    "{} stdin pipe drain timed out (descendant process may still hold stdin open)",
                    label
                )));
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                return Err(ProcError::IoError(format!(
                    "{} stdin writer terminated unexpectedly",
                    label
                )));
            }
        }
    }
    let out = match out_rx.recv_timeout(Duration::from_secs(2)) {
        Ok(r) => r.map_err(|e| ProcError::IoError(format!("{} stdout read error: {}", label, e)))?,
        Err(mpsc::RecvTimeoutError::Timeout) => {
            return Err(ProcError::Timeout(format!(
                "{} stdout pipe drain timed out (descendant process may still hold stdout open)",
                label
            )));
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => {
            return Err(ProcError::IoError(format!(
                "{} stdout reader terminated unexpectedly",
                label
            )));
        }
    };
    let err = match err_rx.recv_timeout(Duration::from_secs(2)) {
        Ok(r) => r.map_err(|e| ProcError::IoError(format!("{} stderr read error: {}", label, e)))?,
        Err(mpsc::RecvTimeoutError::Timeout) => {
            return Err(ProcError::Timeout(format!(
                "{} stderr pipe drain timed out (descendant process may still hold stderr open)",
                label
            )));
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => {
            return Err(ProcError::IoError(format!(
                "{} stderr reader terminated unexpectedly",
                label
            )));
        }
    };

    if out.batch_truncated
        || err.batch_truncated
        || batch_truncated_flag
            .as_ref()
            .is_some_and(|bf| bf.load(Ordering::Acquire))
    {
        return Err(ProcError::OutputLimit(format!(
            "{} exceeded shared batch output limit",
            label
        )));
    }
    if out.item_truncated || err.item_truncated || truncated_flag.load(Ordering::Acquire) {
        return Err(ProcError::OutputLimit(format!(
            "{} output exceeded maximum limit of {} bytes",
            label, max_bytes
        )));
    }

    let status =
        exit_status.ok_or_else(|| ProcError::IoError(format!("{} exited unexpectedly", label)))?;
    Ok((out.buf, err.buf, status))
}

/// Runs `cmd` capturing `stdout` and `stderr` concurrently with strict
/// `max_bytes` output bounds and optional wall-clock timeout, returning
/// lossy UTF-8 `stdout` on zero exit status.
#[cfg(feature = "std")]
pub(crate) fn run_command_bounded_with_timeout(
    cmd: &mut std::process::Command,
    label: &str,
    max_bytes: usize,
    timeout: Option<std::time::Duration>,
) -> Result<String, String> {
    let (out_buf, err_buf, status) =
        run_child_bounded(cmd, label, None, max_bytes, timeout, None, None)
            .map_err(ProcError::into_message)?;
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
/// optional atomic shared batch output budget, RAII child cleanup, bounded
/// pipe-drain joins, and optional wall-clock timeout. Non-zero exit codes are
/// returned in `Ok(ProcOutput { ... })`.
#[cfg(feature = "std")]
pub(crate) fn run_proc_bounded_with_timeout(
    cmd: &mut std::process::Command,
    label: &str,
    stdin_data: Option<&ProcStdin>,
    max_bytes: usize,
    timeout: Option<std::time::Duration>,
    shared_budget: Option<&alloc::sync::Arc<std::sync::atomic::AtomicUsize>>,
    cancel_flag: Option<&std::sync::atomic::AtomicBool>,
) -> Result<ProcOutput, ProcError> {
    let stdin_opt = stdin_data.filter(|b| !b.is_empty());
    let (out_buf, err_buf, status) = run_child_bounded(
        cmd,
        label,
        stdin_opt,
        max_bytes,
        timeout,
        shared_budget,
        cancel_flag,
    )?;
    let exit_code = status.code().unwrap_or(-1) as i64;
    #[cfg(unix)]
    let signal = {
        use std::os::unix::process::ExitStatusExt;
        status.signal().map(|s| s as i64)
    };
    #[cfg(not(unix))]
    let signal = None;
    Ok(ProcOutput {
        stdout: Bytes(out_buf),
        stderr: Bytes(err_buf),
        exit_code,
        signal,
    })
}

/// Normalizes a subprocess working directory path by stripping trailing path
/// separators and redundant `.` (`Component::CurDir`) segments while preserving
/// `/` roots, standalone `.`, Windows drive roots (`"C:\\"` / `"C:/"`), and
/// verbatim Windows drive roots (`"\\\\?\\C:\\"` / `"//?/C:/"`) so
/// `fs::symlink_metadata` inspects symlinked directories themselves instead of
/// dereferencing them via trailing `/` or `/.`.
#[cfg(feature = "std")]
fn normalize_exec_cwd_path(cwd: &str) -> std::path::PathBuf {
    use std::path::{Component, Path, PathBuf};

    if cwd.is_empty() {
        return PathBuf::new();
    }
    let mut s = cwd;
    while s.len() > 1 && s.ends_with(std::path::is_separator) {
        let bytes = s.as_bytes();
        let is_drive_root = bytes.len() == 3 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':';
        let is_verbatim_drive_root = bytes.len() == 7
            && (bytes.starts_with(b"\\\\?\\") || bytes.starts_with(b"//?/"))
            && bytes[4].is_ascii_alphabetic()
            && bytes[5] == b':';
        if is_drive_root || is_verbatim_drive_root {
            return PathBuf::from(s);
        }
        s = &s[..s.len() - 1];
    }
    let mut out = PathBuf::new();
    for comp in Path::new(s).components() {
        match comp {
            Component::CurDir => {
                if out.as_os_str().is_empty() {
                    out.push(comp);
                }
            }
            other => {
                out.push(other);
            }
        }
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}

/// Validates a subprocess working directory path without following symlinks,
/// rejecting NUL bytes, symlinks, non-directories, and (when `allowed_roots`
/// is `Some`) paths outside canonicalized allowlist roots.
#[cfg(feature = "std")]
pub(crate) fn validate_exec_cwd(
    cwd: &str,
    op: &str,
    allowed_roots: Option<&[std::path::PathBuf]>,
) -> Result<std::path::PathBuf, ProcError> {
    use std::fs;
    use std::path::{Component, Path, PathBuf};

    if cwd.bytes().any(|b| b == 0) {
        return Err(ProcError::Denied(format!("{} cwd contains NUL byte", op)));
    }
    let clean_cwd = normalize_exec_cwd_path(cwd);
    let check_prefix = |path: &Path| -> Result<(), ProcError> {
        let meta = fs::symlink_metadata(path).map_err(|err| {
            ProcError::SpawnFailed(format!("{} cwd '{}' unavailable: {}", op, cwd, err))
        })?;
        if meta.file_type().is_symlink() {
            return Err(ProcError::Denied(format!(
                "{} cwd '{}' cannot be a symlink",
                op, cwd
            )));
        }
        if !meta.file_type().is_dir() {
            return Err(ProcError::SpawnFailed(format!(
                "{} cwd '{}' is not a directory",
                op, cwd
            )));
        }
        Ok(())
    };
    let mut collapsed = PathBuf::new();
    for comp in clean_cwd.components() {
        match comp {
            Component::ParentDir => {
                if !collapsed.as_os_str().is_empty() {
                    check_prefix(&collapsed)?;
                }
                if matches!(collapsed.components().next_back(), Some(Component::Normal(_))) {
                    collapsed.pop();
                    if !collapsed.as_os_str().is_empty() {
                        check_prefix(&collapsed)?;
                    }
                } else if !matches!(collapsed.components().next_back(), Some(Component::RootDir)) {
                    collapsed.push(Component::ParentDir);
                }
            }
            other => {
                collapsed.push(other);
            }
        }
    }
    if collapsed.as_os_str().is_empty() && !clean_cwd.as_os_str().is_empty() {
        collapsed.push(Component::CurDir);
    }
    check_prefix(&collapsed)?;
    if allowed_roots.is_none() {
        // Check intermediate components along `collapsed` for symlinks even
        // when no explicit `allowed_roots` confinement is configured, while
        // tolerating canonical OS top-level directory aliases.
        let mut cur = PathBuf::new();
        for comp in collapsed.components() {
            cur.push(comp);
            if matches!(comp, Component::Normal(_)) && !is_os_root_symlink_alias(&cur) {
                let meta = fs::symlink_metadata(&cur).map_err(|err| {
                    ProcError::SpawnFailed(format!("{} cwd '{}' unavailable: {}", op, cwd, err))
                })?;
                if meta.file_type().is_symlink() {
                    return Err(ProcError::Denied(format!(
                        "{} cwd '{}' cannot traverse symlink component '{}'",
                        op,
                        cwd,
                        cur.display()
                    )));
                }
                if !meta.file_type().is_dir() {
                    return Err(ProcError::SpawnFailed(format!(
                        "{} cwd '{}' is not a directory",
                        op, cwd
                    )));
                }
            }
        }
    }
    let canon_cwd = fs::canonicalize(&collapsed).map_err(|err| {
        ProcError::SpawnFailed(format!("{} cwd '{}' unavailable: {}", op, cwd, err))
    })?;
    if let Some(roots) = allowed_roots {
        // Resolve `collapsed` against process CWD when relative so every
        // component beneath the matched canonical root can be inspected for
        // intermediate symlinks while tolerating OS ancestor symlinks above
        // the root (such as `/tmp -> /private/tmp` or `/var/run -> /run`).
        let abs_collapsed = if collapsed.is_absolute() {
            collapsed.clone()
        } else {
            let base = std::env::current_dir().map_err(|err| {
                ProcError::SpawnFailed(format!("{} unable to resolve ambient cwd: {}", op, err))
            })?;
            let joined = base.join(&collapsed);
            let mut norm = PathBuf::new();
            for comp in joined.components() {
                match comp {
                    Component::CurDir => {}
                    Component::ParentDir => {
                        if matches!(norm.components().next_back(), Some(Component::Normal(_))) {
                            norm.pop();
                        } else if !matches!(norm.components().next_back(), Some(Component::RootDir))
                        {
                            norm.push(comp);
                        }
                    }
                    other => norm.push(other),
                }
            }
            norm
        };

        let mut matched_any = false;
        let mut saw_root_symlink_violation = false;
        for root in roots {
            let Ok(canon_root) = fs::canonicalize(root) else {
                continue;
            };
            if !canon_cwd.starts_with(&canon_root) {
                continue;
            }
            let mut cur = PathBuf::new();
            let mut entered_root = false;
            let mut symlink_free = true;
            for comp in abs_collapsed.components() {
                cur.push(comp);
                if entered_root {
                    let Ok(meta) = fs::symlink_metadata(&cur) else {
                        symlink_free = false;
                        break;
                    };
                    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                        symlink_free = false;
                        break;
                    }
                } else if fs::canonicalize(&cur).ok().as_ref() == Some(&canon_root) {
                    // Reject aliasing symlinks that jump directly onto `canon_root`
                    // unless `cur` is literally the host-configured `root` path itself.
                    if cur != *root
                        && fs::symlink_metadata(&cur)
                            .map(|m| m.file_type().is_symlink())
                            .unwrap_or(true)
                    {
                        symlink_free = false;
                        break;
                    }
                    entered_root = true;
                }
            }
            if entered_root && symlink_free {
                matched_any = true;
                break;
            }
            saw_root_symlink_violation = true;
        }
        if !matched_any {
            if saw_root_symlink_violation {
                return Err(ProcError::Denied(format!(
                    "{} cwd '{}' traverses a symlink beneath allowed working directory root",
                    op, cwd
                )));
            }
            return Err(ProcError::Denied(format!(
                "{} cwd '{}' is outside allowed working directory roots",
                op, cwd
            )));
        }
    }
    Ok(canon_cwd)
}

/// Validates that the ambient process working directory (`std::env::current_dir`)
/// lies within one of `allowed_roots` (failing closed when `allowed_roots` is
/// empty or the ambient directory lies outside every canonicalized root).
#[cfg(feature = "std")]
pub(crate) fn validate_ambient_exec_cwd(
    op: &str,
    allowed_roots: &[std::path::PathBuf],
) -> Result<std::path::PathBuf, ProcError> {
    use std::fs;

    let ambient = std::env::current_dir().map_err(|err| {
        ProcError::SpawnFailed(format!("{} unable to resolve ambient cwd: {}", op, err))
    })?;
    let canon_ambient = fs::canonicalize(&ambient).map_err(|err| {
        ProcError::SpawnFailed(format!(
            "{} ambient cwd '{}' unavailable: {}",
            op,
            ambient.display(),
            err
        ))
    })?;
    let permitted = allowed_roots.iter().any(|root| {
        fs::canonicalize(root)
            .map(|canon_root| canon_ambient.starts_with(&canon_root))
            .unwrap_or(false)
    });
    if !permitted {
        return Err(ProcError::Denied(format!(
            "{} ambient cwd '{}' is outside allowed working directory roots",
            op,
            ambient.display()
        )));
    }
    Ok(canon_ambient)
}

/// Returns `true` for standard OS-level root symlink aliases (such as macOS
/// `/tmp -> /private/tmp` and `/var -> /private/var`, or Linux `/var/run -> /run`)
/// that must be tolerated as intermediate ancestors when `allowed_roots` is `None`.
#[cfg(feature = "std")]
fn is_os_root_symlink_alias(path: &std::path::Path) -> bool {
    #[cfg(target_os = "macos")]
    {
        matches!(path.to_str(), Some("/tmp" | "/var" | "/etc"))
    }
    #[cfg(all(unix, not(target_os = "macos")))]
    {
        matches!(path.to_str(), Some("/var/run" | "/var/lock"))
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        false
    }
}

/// Validates caller-supplied subprocess environment entries against the
/// canonical two-tier exec environment policy, rejecting invalid syntax,
/// NUL bytes, Tier 1 (`HardForbidden`) keys unconditionally, and Tier 2
/// (`Operational`) keys unless explicitly allowlisted in `guest_allowlist`.
#[cfg(feature = "std")]
pub(crate) fn validate_exec_env_entries(
    env_map: &BTreeMap<String, String>,
    guest_allowlist: &alloc::collections::BTreeSet<String>,
    op: &str,
) -> Result<(), ProcError> {
    use crate::host::{classify_exec_env_key, ExecEnvKeyTier};

    for (k, v) in env_map {
        if v.bytes().any(|b| b == 0) {
            return Err(ProcError::Denied(format!(
                "{} env entry '{}' contains NUL byte in value",
                op, k
            )));
        }
        let tier = classify_exec_env_key(k)
            .map_err(|reason| ProcError::Denied(format!("{} {}", op, reason)))?;
        match tier {
            ExecEnvKeyTier::HardForbidden => {
                return Err(ProcError::Denied(format!(
                    "{} env key '{}' is forbidden by security policy",
                    op, k
                )));
            }
            ExecEnvKeyTier::Operational => {
                if !guest_allowlist.contains(k) {
                    return Err(ProcError::Denied(format!(
                        "{} operational environment variable '{}' requires explicit allowlisting",
                        op, k
                    )));
                }
            }
            ExecEnvKeyTier::Allowed => {}
        }
    }
    Ok(())
}

/// Thin, boxed `Send + Sync` error returned by [`handle_shell`] and
/// [`handle_io`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::box_collection)] // Keeps `KernelError` thin (<= 8 bytes).
pub struct KernelError(alloc::boxed::Box<String>);

const _: () = assert!(core::mem::size_of::<KernelError>() <= 8);

impl KernelError {
    pub fn new(message: impl Into<String>) -> Self {
        KernelError(alloc::boxed::Box::new(message.into()))
    }

    pub fn message(&self) -> &str {
        &self.0
    }
}

impl core::fmt::Display for KernelError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(&self.0)
    }
}

impl core::error::Error for KernelError {}

impl From<String> for KernelError {
    fn from(s: String) -> Self {
        KernelError::new(s)
    }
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
///   `cwd` values are rejected, forbidden and non-allowlisted operational env
///   keys (`classify_exec_env_key`) are denied, and a default 30-second timeout
///   applies.
/// - Because this crate enforces `#![forbid(unsafe_code)]`, `Child::kill()`
///   terminates only the direct child PID; detached grandchild processes holding
///   inherited stdio descriptors are not killed across process groups.
#[cfg(feature = "std")]
const DEFAULT_SHELL_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(30);
#[cfg(feature = "std")]
const MAX_GUEST_TIMEOUT_MS: u64 = 600_000;

/// Computes the effective timeout for [`handle_shell`]'s `Exec-Proc` handler:
/// guest-supplied `timeout-ms` clamps to [`MAX_GUEST_TIMEOUT_MS`] (600s) rather
/// than the 30s default, while `None` retains [`DEFAULT_SHELL_TIMEOUT`].
#[cfg(feature = "std")]
fn effective_shell_exec_proc_timeout(
    timeout_ms: Option<i64>,
) -> Result<std::time::Duration, ProcError> {
    match timeout_ms {
        Some(ms) if ms <= 0 => Err(ProcError::Denied(
            "Exec-Proc timeout-ms must be positive".to_string(),
        )),
        Some(ms) => Ok(std::time::Duration::from_millis(
            (ms as u64).min(MAX_GUEST_TIMEOUT_MS),
        )),
        None => Ok(DEFAULT_SHELL_TIMEOUT),
    }
}

#[cfg(feature = "std")]
pub fn handle_shell(effect: &mut RaisedEffect) -> Option<Result<Data, KernelError>> {
    use crate::common::effect as eff_ids;
    use crate::common::Inject as _;
    use std::process::Command;

    if let Some(ExecShell(cmd)) = effect.matches_builtin::<ExecShell>(eff_ids::EXEC_SHELL_EFFECT_ID)
    {
        if cmd.bytes().any(|b| b == 0) {
            return Some(Err(KernelError::new("Exec-Shell command contains NUL byte")));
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
            .map(Data::string)
            .map_err(KernelError::from),
        );
    }

    if let Some(Exec(argv)) = effect.matches_builtin::<Exec>(eff_ids::EXEC_EFFECT_ID) {
        let Some((prog, args)) = argv.split_first() else {
            return Some(Err(KernelError::new(
                "Exec expects a non-empty argv list `[program, ...]`",
            )));
        };
        if argv.iter().any(|a| a.bytes().any(|b| b == 0)) {
            return Some(Err(KernelError::new("Exec argv contains NUL byte")));
        }
        let resolved = match crate::host::resolve_exec_program(prog) {
            Ok(p) => p,
            Err(e) => return Some(Err(KernelError::new(e.into_message()))),
        };
        let mut c = Command::new(resolved);
        c.args(args);
        c.env_clear();
        return Some(
            run_command_bounded_with_timeout(
                &mut c,
                &format!("Exec `{}`", prog),
                MAX_EXEC_OUTPUT_BYTES,
                Some(DEFAULT_SHELL_TIMEOUT),
            )
            .map(Data::string)
            .map_err(KernelError::from),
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
            let resolved = crate::host::resolve_exec_program(prog)?;
            let mut c = Command::new(resolved);
            c.args(args);
            match req.cwd {
                Some(ProcCwd::Path(ref p)) => {
                    c.current_dir(validate_exec_cwd(p, "Exec-Proc", None)?);
                }
                Some(ProcCwd::Dir(ref handle, ref rel)) => {
                    let canon = crate::host_os::resolve_dir_cap_cwd(handle, rel)
                        .map_err(ProcError::Denied)?;
                    c.current_dir(canon);
                }
                None => {}
            }
            c.env_clear();
            if let Some(ref env_map) = req.env {
                let empty_guest_allowlist = alloc::collections::BTreeSet::new();
                validate_exec_env_entries(env_map, &empty_guest_allowlist, "Exec-Proc")?;
                for (k, v) in env_map {
                    c.env(k, v);
                }
            }
            let effective_timeout = Some(effective_shell_exec_proc_timeout(req.timeout_ms)?);
            run_proc_bounded_with_timeout(
                &mut c,
                &format!("Exec-Proc `{}`", prog),
                Some(&req.stdin),
                MAX_EXEC_OUTPUT_BYTES,
                effective_timeout,
                None,
                None,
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
pub fn handle_io(
    effect: &mut RaisedEffect,
    writer: &mut dyn io::Write,
) -> Option<Result<Data, KernelError>> {
    if let Some(Write(data)) = effect.matches::<Write>() {
        return Some(match data.format_bounded(MAX_EXEC_OUTPUT_BYTES) {
            Ok(rendered) => writer
                .write_all(rendered.as_bytes())
                .map(|()| Data::Unit)
                .map_err(|e| KernelError::new(format!("Write effect IO error: {}", e))),
            Err(()) => Err(KernelError::new(format!(
                "Write effect output exceeded maximum limit of {} bytes",
                MAX_EXEC_OUTPUT_BYTES
            ))),
        });
    }

    if let Some(Show(data)) = effect.matches::<Show>() {
        return Some(match data.format_bounded(MAX_EXEC_OUTPUT_BYTES) {
            Ok(rendered) => Ok(Data::string(rendered)),
            Err(()) => Err(KernelError::new(format!(
                "Show effect output exceeded maximum limit of {} bytes",
                MAX_EXEC_OUTPUT_BYTES
            ))),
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

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    #[test]
    fn normalize_exec_cwd_path_preserves_roots_and_strips_curdir_tails() {
        use std::path::PathBuf;

        assert_eq!(normalize_exec_cwd_path(""), PathBuf::from(""));
        assert_eq!(normalize_exec_cwd_path("."), PathBuf::from("."));
        assert_eq!(normalize_exec_cwd_path("./"), PathBuf::from("."));
        assert_eq!(normalize_exec_cwd_path("./."), PathBuf::from("."));
        assert_eq!(normalize_exec_cwd_path("/"), PathBuf::from("/"));
        assert_eq!(normalize_exec_cwd_path("///"), PathBuf::from("/"));
        assert_eq!(normalize_exec_cwd_path("/."), PathBuf::from("/"));
        assert_eq!(normalize_exec_cwd_path("/./"), PathBuf::from("/"));
        assert_eq!(
            normalize_exec_cwd_path("/path/to/symlink/"),
            PathBuf::from("/path/to/symlink")
        );
        assert_eq!(
            normalize_exec_cwd_path("/path/to/symlink///"),
            PathBuf::from("/path/to/symlink")
        );
        assert_eq!(
            normalize_exec_cwd_path("/path/to/symlink/."),
            PathBuf::from("/path/to/symlink")
        );
        assert_eq!(
            normalize_exec_cwd_path("/path/to/symlink/./"),
            PathBuf::from("/path/to/symlink")
        );
        assert_eq!(
            normalize_exec_cwd_path("/path/to/symlink/./."),
            PathBuf::from("/path/to/symlink")
        );
        assert_eq!(
            normalize_exec_cwd_path("./link_to_dir/."),
            PathBuf::from("./link_to_dir")
        );
        assert_eq!(normalize_exec_cwd_path("C:/"), PathBuf::from("C:/"));
        assert_eq!(normalize_exec_cwd_path("C:///"), PathBuf::from("C:/"));
        assert_eq!(normalize_exec_cwd_path("C:\\"), PathBuf::from("C:\\"));
        assert_eq!(
            normalize_exec_cwd_path("\\\\?\\C:\\"),
            PathBuf::from("\\\\?\\C:\\")
        );
        assert_eq!(
            normalize_exec_cwd_path("//?/C:/"),
            PathBuf::from("//?/C:/")
        );
        assert_eq!(
            normalize_exec_cwd_path("//?/C:///"),
            PathBuf::from("//?/C:/")
        );
        #[cfg(windows)]
        assert_eq!(
            normalize_exec_cwd_path("\\\\?\\C:\\\\\\"),
            PathBuf::from("\\\\?\\C:\\")
        );
    }

    #[cfg(unix)]
    #[test]
    fn validate_exec_cwd_rejects_trailing_slash_and_dot_directory_symlink() {
        use std::{fs, os::unix::fs::symlink};

        let base = std::env::temp_dir().join(format!(
            "kk_kernel_validate_exec_cwd_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let real_dir = base.join("real_dir");
        fs::create_dir_all(&real_dir).unwrap();

        let link_dir = base.join("link_to_dir");
        symlink(&real_dir, &link_dir).unwrap();

        for raw in [
            format!("{}/", link_dir.display()),
            format!("{}///", link_dir.display()),
            format!("{}/.", link_dir.display()),
            format!("{}/./", link_dir.display()),
            format!("{}/./.", link_dir.display()),
            link_dir.display().to_string(),
        ] {
            let err = validate_exec_cwd(&raw, "Exec-Proc", None)
                .expect_err("trailing-slash or trailing-dot symlink cwd must be rejected");
            match err {
                ProcError::Denied(msg) => assert!(
                    msg.contains("cannot be a symlink"),
                    "unexpected denied message for {}: {}",
                    raw,
                    msg
                ),
                other => panic!("expected ProcError::Denied for {}, got {:?}", raw, other),
            }
        }

        // Real directories with trailing slashes or `/.`, `.`, and `/` root remain allowed.
        let real_with_slash = format!("{}/", real_dir.display());
        let ok = validate_exec_cwd(&real_with_slash, "Exec-Proc", None)
            .expect("real dir with trailing slash must succeed");
        assert_eq!(ok, fs::canonicalize(&real_dir).unwrap());
        let real_with_dot = format!("{}/.", real_dir.display());
        let ok_dot = validate_exec_cwd(&real_with_dot, "Exec-Proc", None)
            .expect("real dir with trailing dot must succeed");
        assert_eq!(ok_dot, fs::canonicalize(&real_dir).unwrap());
        assert!(validate_exec_cwd(".", "Exec-Proc", None).is_ok());
        assert!(validate_exec_cwd("/", "Exec-Proc", None).is_ok());
        assert!(validate_exec_cwd("", "Exec-Proc", None).is_err());

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn validate_exec_cwd_rejects_parent_dir_symlink_traversal() {
        use std::{fs, os::unix::fs::symlink};

        let base = std::env::temp_dir().join(format!(
            "kk_kernel_validate_exec_cwd_parent_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let real_sub = base.join("real_dir").join("sub");
        let real_deep = real_sub.join("deep");
        fs::create_dir_all(&real_deep).unwrap();
        let real_file = base.join("real_file");
        fs::write(&real_file, b"x").unwrap();

        let link_dir = base.join("link_dir");
        symlink(base.join("real_dir"), &link_dir).unwrap();

        for raw in [
            format!("{}/..", link_dir.display()),
            format!("{}/../", link_dir.display()),
            format!("{}/../.", link_dir.display()),
            format!("{}/sub/..", link_dir.display()),
            format!("{}/sub/../", link_dir.display()),
            format!("{}/sub/../..", link_dir.display()),
            format!("{}/sub/deep/../..", link_dir.display()),
        ] {
            let err = validate_exec_cwd(&raw, "Exec-Proc", None)
                .expect_err("parent-dir traversal across symlink cwd must be rejected");
            match err {
                ProcError::Denied(msg) => assert!(
                    msg.contains("cannot be a symlink"),
                    "unexpected denied message for {}: {}",
                    raw,
                    msg
                ),
                other => panic!("expected ProcError::Denied for {}, got {:?}", raw, other),
            }
        }

        // Real parent-dir traversal resolves cleanly, while traversing through a file fails.
        let real_up = format!("{}/..", real_sub.display());
        let ok = validate_exec_cwd(&real_up, "Exec-Proc", None)
            .expect("real subdir parent traversal must succeed");
        assert_eq!(ok, fs::canonicalize(base.join("real_dir")).unwrap());

        let file_up = format!("{}/..", real_file.display());
        assert!(
            validate_exec_cwd(&file_up, "Exec-Proc", None).is_err(),
            "parent traversal through a regular file must fail"
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn wave12b_validate_exec_cwd_rejects_intermediate_symlink_beneath_root() {
        use std::{fs, os::unix::fs::symlink};

        let base = std::env::temp_dir().join(format!(
            "kk_kernel_w12b_inter_sym_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let jail = base.join("jail");
        let real_sub = jail.join("real").join("sub");
        fs::create_dir_all(&real_sub).unwrap();
        let sym_in_jail = jail.join("sym");
        symlink(jail.join("real"), &sym_in_jail).unwrap();

        // Direct non-symlink path beneath jail succeeds.
        let ok = validate_exec_cwd(
            &real_sub.to_string_lossy(),
            "Exec-Proc",
            Some(std::slice::from_ref(&jail)),
        )
        .expect("real subdir beneath jail must succeed");
        assert_eq!(ok, fs::canonicalize(&real_sub).unwrap());

        // Intermediate symlink `jail/sym/sub` resolves inside `jail` canonically
        // but must be rejected because `sym` is a symlink beneath the root.
        let via_sym = sym_in_jail.join("sub");
        let err = validate_exec_cwd(
            &via_sym.to_string_lossy(),
            "Exec-Proc",
            Some(std::slice::from_ref(&jail)),
        )
        .expect_err("intermediate symlink beneath allowed root must be rejected");
        assert!(
            matches!(err, ProcError::Denied(_)),
            "expected ProcError::Denied, got {:?}",
            err
        );

        // Ambient cwd validation rejects empty roots and unrelated roots, accepts matching root.
        assert!(matches!(
            validate_ambient_exec_cwd("Exec-Proc", &[]),
            Err(ProcError::Denied(_))
        ));
        assert!(matches!(
            validate_ambient_exec_cwd("Exec-Proc", std::slice::from_ref(&jail)),
            Err(ProcError::Denied(_))
        ));
        let cur = std::env::current_dir().unwrap();
        assert!(validate_ambient_exec_cwd("Exec-Proc", &[cur]).is_ok());

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn wave12b_run_child_bounded_errors_timeout_when_grandchild_holds_pipe_open() {
        use std::process::Command;

        if !std::path::Path::new("/bin/sh").exists() {
            return;
        }
        let mut cmd = Command::new("/bin/sh");
        // Direct child exits immediately while grandchild holds stdout open for 3s (> 2s drain).
        cmd.args(["-c", "(sleep 3) & exit 0"]);
        let err = run_child_bounded(&mut cmd, "grandchild-pipe", None, 4096, None, None, None)
            .expect_err("grandchild holding stdout open past drain deadline must return Timeout");
        assert!(
            matches!(err, ProcError::Timeout(_)),
            "expected ProcError::Timeout, got {:?}",
            err
        );
    }

    #[cfg(unix)]
    #[test]
    fn wave12d_validate_exec_cwd_rejects_intermediate_symlink_when_unrestricted() {
        use std::{fs, os::unix::fs::symlink};

        let base = std::env::temp_dir().join(format!(
            "kk_kernel_w12d_unrestricted_sym_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let real_sub = base.join("real").join("sub");
        fs::create_dir_all(&real_sub).unwrap();
        let sym = base.join("sym");
        symlink(base.join("real"), &sym).unwrap();

        let via_sym = sym.join("sub");
        let err = validate_exec_cwd(&via_sym.to_string_lossy(), "Exec-Proc", None)
            .expect_err("intermediate symlink must be rejected even when allowed_roots is None");
        assert!(
            matches!(err, ProcError::Denied(_)),
            "expected ProcError::Denied, got {:?}",
            err
        );

        let ok = validate_exec_cwd(&real_sub.to_string_lossy(), "Exec-Proc", None)
            .expect("real non-symlink path must succeed");
        assert_eq!(ok, fs::canonicalize(&real_sub).unwrap());

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn wave12d_proc_output_populates_signal_on_sigkill_and_sigterm() {
        use std::process::Command;

        if !std::path::Path::new("/bin/sh").exists() {
            return;
        }
        let mut kill9 = Command::new("/bin/sh");
        kill9.args(["-c", "kill -9 $$"]);
        let out9 =
            run_proc_bounded_with_timeout(&mut kill9, "sigkill", None, 4096, None, None, None)
            .expect("SIGKILL subprocess returns Ok ProcOutput with signal");
        assert_eq!(out9.exit_code, -1);
        assert_eq!(out9.signal, Some(9));

        let mut kill15 = Command::new("/bin/sh");
        kill15.args(["-c", "kill -15 $$"]);
        let out15 =
            run_proc_bounded_with_timeout(&mut kill15, "sigterm", None, 4096, None, None, None)
            .expect("SIGTERM subprocess returns Ok ProcOutput with signal");
        assert_eq!(out15.exit_code, -1);
        assert_eq!(out15.signal, Some(15));

        let mut normal = Command::new("/bin/sh");
        normal.args(["-c", "exit 7"]);
        let out_norm =
            run_proc_bounded_with_timeout(&mut normal, "exit7", None, 4096, None, None, None)
            .expect("normal non-zero exit returns Ok ProcOutput without signal");
        assert_eq!(out_norm.exit_code, 7);
        assert_eq!(out_norm.signal, None);

        // Overflow-safe deadline arithmetic: Duration::MAX must not panic.
        let mut max_timeout_cmd = Command::new("/bin/sh");
        max_timeout_cmd.args(["-c", "printf ok"]);
        let out_max = run_proc_bounded_with_timeout(
            &mut max_timeout_cmd,
            "max-timeout",
            None,
            4096,
            Some(std::time::Duration::MAX),
            None,
            None,
        )
        .expect("Duration::MAX timeout must not overflow Instant::now");
        assert_eq!(out_max.stdout.0, b"ok");
    }

    #[test]
    fn wave13a_handle_shell_exec_proc_timeout_clamps_to_max_guest_not_default() {
        use std::time::Duration;

        assert_eq!(
            effective_shell_exec_proc_timeout(None),
            Ok(DEFAULT_SHELL_TIMEOUT)
        );
        assert!(matches!(
            effective_shell_exec_proc_timeout(Some(0)),
            Err(ProcError::Denied(_))
        ));
        assert!(matches!(
            effective_shell_exec_proc_timeout(Some(-100)),
            Err(ProcError::Denied(_))
        ));
        assert_eq!(
            effective_shell_exec_proc_timeout(Some(5_000)),
            Ok(Duration::from_millis(5_000))
        );
        // Must NOT be clamped down to DEFAULT_SHELL_TIMEOUT (30s).
        assert_eq!(
            effective_shell_exec_proc_timeout(Some(45_000)),
            Ok(Duration::from_millis(45_000))
        );
        assert_eq!(
            effective_shell_exec_proc_timeout(Some(600_000)),
            Ok(Duration::from_millis(600_000))
        );
        // Above MAX_GUEST_TIMEOUT_MS (600s) MUST clamp to 600s.
        assert_eq!(
            effective_shell_exec_proc_timeout(Some(900_000)),
            Ok(Duration::from_millis(600_000))
        );
    }
}
