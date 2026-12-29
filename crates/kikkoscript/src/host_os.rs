//! Hardened `#![forbid(unsafe_code)]`, zero-external-dependency OS,
//! filesystem, CSPRNG, and jailed directory-capability primitives backing
//! [`crate::host::Host`].
//!
//! Security properties enforced without `unsafe`:
//! - Component-by-component ancestor traversal with `fs::symlink_metadata` so
//!   absolute paths, `..`, NUL bytes, and intermediate symlinks are rejected
//!   before opening any file or directory.
//! - Kernel `O_NOFOLLOW | O_NONBLOCK` flags via `OpenOptionsExt::custom_flags`
//!   so a concurrent symlink swap fails with `ELOOP` and a race-injected FIFO
//!   never hangs `open(2)`.
//! - Post-open `(dev, ino)` identity verification and bounded `Read::take`
//!   caps on all file reads.
//! - Atomic symlink-safe `write_bytes` via sibling `create_new` + `0o600` +
//!   `O_NOFOLLOW` temp file followed by destination re-check and `rename`.
//! - Atomic `0o700` temporary directory creation via `DirBuilderExt::mode`
//!   with 128-bit OS CSPRNG suffixes from verified char-device `/dev/urandom`.
//! - Fork-free Linux `/proc/self/status` `uid`/`euid`/`umask` inspection.

use std::{
    collections::VecDeque,
    ffi::OsString,
    fs::{self, OpenOptions},
    io::{self, Read, Write},
    path::{Component, Path, PathBuf},
    sync::{
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
        Arc,
    },
};

use crate::{
    common::{Bytes, UserDataHandle},
    kernel::{DirWalkEntry, FsEntryKind, FsStat, MktempDirResult, OsUidInfo},
};

/// Maximum bytes readable in a single `Csprng-Bytes` invocation (64 KiB).
pub const MAX_CSPRNG_BYTES: usize = 64 * 1024;

/// Maximum directory entries returned by a single `Dir-List` invocation.
pub const MAX_DIR_LIST_ENTRIES: usize = 16_384;

/// Maximum directory nesting depth traversed by a single `Dir-Walk-Entries` / `dir-walk` invocation.
pub const MAX_DIR_WALK_DEPTH: usize = 64;

/// Maximum relative entries returned by a single `Dir-Walk-Entries` / `dir-walk` invocation.
pub const MAX_DIR_WALK_ENTRIES: usize = 16_384;

/// Maximum cumulative path bytes accumulated across results and queued
/// directories in a single `Dir-Walk-Entries` / `dir-walk` invocation (4 MiB).
pub const MAX_DIR_WALK_BYTES: usize = 4 * 1024 * 1024;

/// Maximum password length in bytes accepted by default in `Read-Password`.
pub const MAX_PASSWORD_BYTES: usize = 4096;

/// Default maximum file size in bytes hashed by a single `Dir-Sha256-Hex` call
/// on non-sandbox hosts (64 MiB; sandbox hosts default to `SANDBOX_MAX_READ_BYTES`).
pub const DEFAULT_MAX_HASH_BYTES: usize = 64 * 1024 * 1024;

/// Maximum `Fs-Mktemp-Dir` collision retry attempts.
const MAX_MKTEMP_ATTEMPTS: usize = 8;

/// Maximum symlink hops followed during jailed `stat` resolution (matches POSIX
/// `SYMLOOP_MAX` / Linux `MAXSYMLINKS`).
const MAX_SYMLINK_HOPS: usize = 40;

/// Maximum total path components expanded during jailed `stat` symlink
/// resolution (bounds symlink expansion amplification).
const MAX_SYMLINK_COMPONENTS: usize = 4096;

/// Clamps a caller-supplied per-operation I/O byte cap to at most
/// `(usize::MAX - 1).min(i64::MAX as usize)` on both 32-bit and 64-bit targets
/// so `limit + 1` sentinel reads can never saturate or overflow.
pub(crate) const fn clamp_safe_io_bytes(max_bytes: usize) -> usize {
    let cap = if (usize::MAX as u128) > (i64::MAX as u128) {
        i64::MAX as usize
    } else {
        usize::MAX - 1
    };
    if max_bytes > cap {
        cap
    } else {
        max_bytes
    }
}

/// Platform-accurate `O_NOFOLLOW` constant for `OpenOptionsExt::custom_flags`
/// (verified by unit test `o_nofollow_rejects_symlinks_without_following`).
#[cfg(unix)]
pub fn platform_o_nofollow() -> i32 {
    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "powerpc",
            target_arch = "powerpc64"
        )
    ))]
    {
        0x0000_8000 // 0o100000 on Linux ARM/AArch64/PowerPC
    }
    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "riscv64",
            target_arch = "riscv32",
            target_arch = "loongarch64",
            target_arch = "s390x",
            target_arch = "mips",
            target_arch = "mips64",
            target_arch = "sparc",
            target_arch = "sparc64"
        )
    ))]
    {
        0x0002_0000 // 0o400000 on Linux x86_64/x86/riscv/s390x/loongarch/mips/sparc
    }
    #[cfg(any(
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly",
        target_os = "macos"
    ))]
    {
        0x0100
    }
    #[cfg(not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "powerpc",
                target_arch = "powerpc64",
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "loongarch64",
                target_arch = "s390x",
                target_arch = "mips",
                target_arch = "mips64",
                target_arch = "sparc",
                target_arch = "sparc64"
            )
        ),
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly",
        target_os = "macos"
    )))]
    {
        compile_error!(
            "Unsupported Unix target: verify platform O_NOFOLLOW constant explicitly"
        )
    }
}

/// Platform-accurate `O_NONBLOCK` constant so `open(2)` never hangs on FIFOs.
#[cfg(unix)]
pub fn platform_o_nonblock() -> i32 {
    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "riscv64",
            target_arch = "riscv32",
            target_arch = "loongarch64",
            target_arch = "powerpc",
            target_arch = "powerpc64",
            target_arch = "s390x"
        )
    ))]
    {
        0x0000_0800
    }
    #[cfg(all(target_os = "linux", any(target_arch = "mips", target_arch = "mips64")))]
    {
        0x0000_0080
    }
    #[cfg(all(target_os = "linux", any(target_arch = "sparc", target_arch = "sparc64")))]
    {
        0x0000_4000
    }
    #[cfg(any(
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly",
        target_os = "macos"
    ))]
    {
        0x0004
    }
    #[cfg(not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "loongarch64",
                target_arch = "powerpc",
                target_arch = "powerpc64",
                target_arch = "s390x",
                target_arch = "mips",
                target_arch = "mips64",
                target_arch = "sparc",
                target_arch = "sparc64"
            )
        ),
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly",
        target_os = "macos"
    )))]
    {
        compile_error!(
            "Unsupported Unix target: verify platform O_NONBLOCK constant explicitly"
        )
    }
}

/// Captures `(dev, ino)` for `root` at capability-grant time so any later
/// concurrent root swap is detected and rejected fail-closed.
pub(crate) fn pin_root_dev_ino(root: &Path) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let canonical = fs::canonicalize(root).ok()?;
        let meta = fs::symlink_metadata(&canonical).ok()?;
        if meta.file_type().is_dir() {
            Some((meta.dev(), meta.ino()))
        } else {
            None
        }
    }
    #[cfg(not(unix))]
    {
        let _ = root;
        None
    }
}

/// Seeds a 256-bit per-capability PRNG key once at `JailedDirCap` construction
/// from `/dev/urandom`, falling back cleanly in `/dev`-less cages by mixing
/// timestamp, PID, a process-wide monotonic counter, and root path via SHA-256.
fn init_dir_cap_seed(root: &Path) -> [u8; 32] {
    if let Ok(bytes) = read_os_csprng_bytes(32) {
        if bytes.0.len() == 32 {
            let mut seed = [0u8; 32];
            seed.copy_from_slice(&bytes.0);
            return seed;
        }
    }
    static FALLBACK_NONCE: AtomicU64 = AtomicU64::new(1);
    let mut hasher = crate::common::sha256::Sha256::new();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    hasher.update(&nanos.to_le_bytes());
    hasher.update(&std::process::id().to_le_bytes());
    hasher.update(&FALLBACK_NONCE.fetch_add(1, Ordering::Relaxed).to_le_bytes());
    let addr = (root as *const Path as *const () as usize) as u64;
    hasher.update(&addr.to_le_bytes());
    hasher.update(root.to_string_lossy().as_bytes());
    hasher.finalize_bytes()
}

/// Metadata tracked for a host-minted temporary directory created by
/// `Fs-Mktemp-Dir`, enabling safe revocation, parent/root `(dev, ino)`
/// verification, and quota accounting in `Dir-Remove-Temp`.
#[derive(Debug)]
pub(crate) struct TempDirMeta {
    pub(crate) parent: PathBuf,
    pub(crate) parent_dev_ino: Option<(u64, u64)>,
    pub(crate) revoked: Arc<AtomicBool>,
    pub(crate) host_counter: Arc<AtomicUsize>,
    pub(crate) counter_released: AtomicBool,
}

/// Opaque jailed directory capability handle stored inside [`UserDataHandle`].
///
/// Separate read-only (`Read-Dir`) and read-write (`Write-Dir`) capabilities
/// structurally enforce least privilege across `Dir-*` effects and pin the
/// root directory's `(dev, ino)` identity against concurrent root swaps.
#[derive(Debug, Clone)]
pub struct JailedDirCap {
    pub(crate) root: PathBuf,
    pub(crate) root_dev_ino: Option<(u64, u64)>,
    pub(crate) writable: bool,
    pub(crate) max_read_bytes: usize,
    pub(crate) max_write_bytes: usize,
    rng_seed: [u8; 32],
    rng_counter: Arc<AtomicU64>,
    pub(crate) revoked: Option<Arc<AtomicBool>>,
    pub(crate) temp_meta: Option<Arc<TempDirMeta>>,
}

impl JailedDirCap {
    pub fn read_only(root: PathBuf, max_read_bytes: usize) -> Self {
        let root = fs::canonicalize(&root).unwrap_or(root);
        let root_dev_ino = pin_root_dev_ino(&root);
        JailedDirCap {
            root,
            root_dev_ino,
            writable: false,
            max_read_bytes: clamp_safe_io_bytes(max_read_bytes),
            max_write_bytes: 0,
            rng_seed: [0u8; 32],
            rng_counter: Arc::new(AtomicU64::new(0)),
            revoked: None,
            temp_meta: None,
        }
    }

    pub fn read_write(root: PathBuf, max_read_bytes: usize, max_write_bytes: usize) -> Self {
        let root = fs::canonicalize(&root).unwrap_or(root);
        let root_dev_ino = pin_root_dev_ino(&root);
        let rng_seed = init_dir_cap_seed(&root);
        JailedDirCap {
            root,
            root_dev_ino,
            writable: true,
            max_read_bytes: clamp_safe_io_bytes(max_read_bytes),
            max_write_bytes: clamp_safe_io_bytes(max_write_bytes),
            rng_seed,
            rng_counter: Arc::new(AtomicU64::new(0)),
            revoked: None,
            temp_meta: None,
        }
    }

    fn read_write_temp(
        root: PathBuf,
        max_read_bytes: usize,
        max_write_bytes: usize,
        parent: PathBuf,
        parent_dev_ino: Option<(u64, u64)>,
        host_counter: Arc<AtomicUsize>,
    ) -> Self {
        let root = fs::canonicalize(&root).unwrap_or(root);
        let root_dev_ino = pin_root_dev_ino(&root);
        let rng_seed = init_dir_cap_seed(&root);
        let revoked = Arc::new(AtomicBool::new(false));
        let meta = Arc::new(TempDirMeta {
            parent,
            parent_dev_ino,
            revoked: Arc::clone(&revoked),
            host_counter,
            counter_released: AtomicBool::new(false),
        });
        JailedDirCap {
            root,
            root_dev_ino,
            writable: true,
            max_read_bytes: clamp_safe_io_bytes(max_read_bytes),
            max_write_bytes: clamp_safe_io_bytes(max_write_bytes),
            rng_seed,
            rng_counter: Arc::new(AtomicU64::new(0)),
            revoked: Some(revoked),
            temp_meta: Some(meta),
        }
    }

    /// Returns `true` if this capability (or the temporary directory it was
    /// derived from) has been revoked by `Dir-Remove-Temp`.
    pub(crate) fn is_revoked(&self) -> bool {
        self.revoked
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Acquire))
    }

    /// Generates an unpredictable 24-hex-char (96-bit) temporary filename suffix
    /// using `SHA-256(seed || counter)` without opening `/dev/urandom` per write.
    pub(crate) fn next_temp_suffix(&self) -> String {
        let ctr = self.rng_counter.fetch_add(1, Ordering::Relaxed);
        let mut hasher = crate::common::sha256::Sha256::new();
        hasher.update(&self.rng_seed);
        hasher.update(&ctr.to_le_bytes());
        let hex = hasher.finalize_hex();
        hex[..24].to_string()
    }
}

/// Fails closed when `cap` (or its originating temp directory) has been revoked.
pub(crate) fn verify_cap_active(cap: &JailedDirCap) -> Result<(), String> {
    if cap.is_revoked() {
        return Err("Access denied: directory capability has been revoked".to_string());
    }
    Ok(())
}

/// Validates a base directory candidate for `Host::with_mktemp_dir` (such as
/// `TMPDIR` or `std::env::temp_dir()`): rejects empty paths, NUL bytes, `..`
/// components, filesystem roots (`/`), leaf symlinks, and non-directories,
/// canonicalizes once, and rejects canonical filesystem roots.
pub fn validate_temp_base_dir(dir: &Path) -> Result<PathBuf, String> {
    let raw = dir.as_os_str().as_encoded_bytes();
    if raw.is_empty() {
        return Err("Temporary base directory path cannot be empty".to_string());
    }
    if raw.contains(&0) {
        return Err("Temporary base directory path cannot contain NUL byte".to_string());
    }
    let mut normalized = PathBuf::new();
    let mut has_normal = false;
    for comp in dir.components() {
        match comp {
            Component::ParentDir => {
                return Err(format!(
                    "Temporary base directory '{}' cannot contain `..` components",
                    dir.display()
                ));
            }
            Component::CurDir => {
                if normalized.as_os_str().is_empty() {
                    normalized.push(comp);
                }
            }
            Component::Normal(_) => {
                has_normal = true;
                normalized.push(comp);
            }
            Component::RootDir | Component::Prefix(_) => {
                normalized.push(comp);
            }
        }
    }
    if !has_normal && normalized.parent().is_none() {
        return Err(format!(
            "Temporary base directory '{}' cannot be a filesystem root",
            dir.display()
        ));
    }
    let meta = fs::symlink_metadata(&normalized).map_err(|err| {
        format!(
            "Temporary base directory '{}' is unavailable: {}",
            dir.display(),
            err
        )
    })?;
    if meta.file_type().is_symlink() {
        #[cfg(target_os = "macos")]
        {
            if normalized == Path::new("/tmp") {
                if let Ok(canon_tmp) = fs::canonicalize(&normalized) {
                    if canon_tmp == Path::new("/private/tmp") {
                        if let Ok(priv_meta) = fs::symlink_metadata(&canon_tmp) {
                            if !priv_meta.file_type().is_symlink() && priv_meta.file_type().is_dir()
                            {
                                return Ok(canon_tmp);
                            }
                        }
                    }
                }
            }
        }
        return Err(format!(
            "Temporary base directory '{}' cannot be a symlink",
            dir.display()
        ));
    }
    if !meta.file_type().is_dir() {
        return Err(format!(
            "Temporary base directory '{}' is not a directory",
            dir.display()
        ));
    }
    let canonical = fs::canonicalize(&normalized).map_err(|err| {
        format!(
            "Unable to canonicalize temporary base directory '{}': {}",
            dir.display(),
            err
        )
    })?;
    if canonical.parent().is_none() {
        return Err(format!(
            "Temporary base directory '{}' cannot resolve to filesystem root",
            dir.display()
        ));
    }
    Ok(canonical)
}

/// Canonicalizes `root`, verifies it is a directory, and checks that its Unix
/// `(dev, ino)` still matches `pinned_dev_ino` (failing closed whenever root
/// identity was not pinned or changed concurrently).
pub(crate) fn verify_jailed_root_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
) -> Result<PathBuf, String> {
    let canonical_root =
        fs::canonicalize(root).map_err(|err| format!("Invalid sandbox root: {}", err))?;
    let root_meta = fs::symlink_metadata(&canonical_root)
        .map_err(|err| format!("Unable to inspect sandbox root: {}", err))?;
    if !root_meta.file_type().is_dir() {
        return Err("Invalid sandbox root: not a directory".to_string());
    }
    #[cfg(unix)]
    {
        let Some((exp_dev, exp_ino)) = pinned_dev_ino else {
            return Err("Unable to verify sandbox root directory identity".to_string());
        };
        use std::os::unix::fs::MetadataExt;
        if root_meta.dev() != exp_dev || root_meta.ino() != exp_ino {
            return Err(
                "Access denied: sandbox root directory identity changed concurrently".to_string(),
            );
        }
    }
    #[cfg(not(unix))]
    let _ = pinned_dev_ino;
    Ok(canonical_root)
}

/// Validates `rel` as a safe relative path strictly inside `root` and walks
/// every ancestor component with `symlink_metadata`, rejecting NUL bytes,
/// absolute paths, `..`, root `(dev, ino)` swaps, and any intermediate symlink.
///
/// Returns `(canonical_root, target_path, is_root)`.
fn resolve_jailed_target_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
    allow_root: bool,
) -> Result<(PathBuf, PathBuf, bool), String> {
    if rel.bytes().any(|b| b == 0) {
        return Err("Access denied: path contains NUL byte".to_string());
    }
    let rel_path = Path::new(rel);
    if rel_path.is_absolute() || rel.starts_with('/') || rel.starts_with('\\') {
        return Err(format!(
            "Access denied: absolute path '{}' is not permitted in sandbox",
            rel
        ));
    }
    let canonical_root = verify_jailed_root_pinned(root, pinned_dev_ino)?;

    let mut components: Vec<&std::ffi::OsStr> = Vec::new();
    for comp in rel_path.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(seg) => components.push(seg),
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "Access denied: '{}' escapes sandbox root via disallowed path component",
                    rel
                ));
            }
        }
    }

    if components.is_empty() {
        if allow_root {
            return Ok((canonical_root.clone(), canonical_root, true));
        }
        return Err("Access denied: empty relative path".to_string());
    }

    // Walk every ancestor component strictly without following symlinks.
    let mut cur = canonical_root.clone();
    let last_idx = components.len() - 1;
    for seg in &components[..last_idx] {
        cur.push(seg);
        let meta = fs::symlink_metadata(&cur)
            .map_err(|err| format!("Unable to traverse '{}': {}", rel, err))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Access denied: '{}' traverses symlink ancestor",
                rel
            ));
        }
        if !meta.file_type().is_dir() {
            return Err(format!(
                "Access denied: '{}' has non-directory ancestor",
                rel
            ));
        }
    }

    cur.push(components[last_idx]);
    Ok((canonical_root, cur, false))
}

/// Converts a [`std::time::SystemTime`] to signed Unix epoch milliseconds,
/// preserving pre-epoch timestamps cleanly and clamping on extreme ranges.
fn system_time_to_epoch_ms(t: std::time::SystemTime) -> i64 {
    use std::time::UNIX_EPOCH;
    match t.duration_since(UNIX_EPOCH) {
        Ok(d) => d.as_millis().min(i64::MAX as u128) as i64,
        Err(err) => {
            let ms = err.duration().as_millis();
            if ms > i64::MAX as u128 {
                i64::MIN
            } else {
                -(ms as i64)
            }
        }
    }
}

/// Classifies `fs::Metadata` (from `symlink_metadata` or canonicalized
/// `metadata`) into exact POSIX [`FsStat`].
pub(crate) fn metadata_to_fs_stat(meta: &fs::Metadata) -> FsStat {
    let ft = meta.file_type();
    #[cfg(unix)]
    let (kind, mode, uid, gid, nlink, dev, ino) = {
        use std::os::unix::fs::{FileTypeExt, MetadataExt};
        let kind = if ft.is_symlink() {
            FsEntryKind::Symlink
        } else if ft.is_fifo() {
            FsEntryKind::Fifo
        } else if ft.is_socket() {
            FsEntryKind::Socket
        } else if ft.is_char_device() {
            FsEntryKind::CharDev
        } else if ft.is_block_device() {
            FsEntryKind::BlockDev
        } else if ft.is_dir() {
            FsEntryKind::Dir
        } else if ft.is_file() {
            FsEntryKind::File
        } else {
            FsEntryKind::Other
        };
        (
            kind,
            (meta.mode() & 0o7777) as i64,
            meta.uid() as i64,
            meta.gid() as i64,
            meta.nlink().min(i64::MAX as u64) as i64,
            meta.dev() as i64,
            meta.ino() as i64,
        )
    };
    #[cfg(not(unix))]
    let (kind, mode, uid, gid, nlink, dev, ino) = {
        let kind = if ft.is_symlink() {
            FsEntryKind::Symlink
        } else if ft.is_dir() {
            FsEntryKind::Dir
        } else if ft.is_file() {
            FsEntryKind::File
        } else {
            FsEntryKind::Other
        };
        (
            kind,
            if meta.permissions().readonly() { 0o444 } else { 0o644 },
            0i64,
            0i64,
            1i64,
            0i64,
            0i64,
        )
    };
    let mtime_ms = meta.modified().map(system_time_to_epoch_ms).unwrap_or(0);
    FsStat {
        kind,
        mode,
        size: meta.len().min(i64::MAX as u64) as i64,
        uid,
        gid,
        nlink,
        dev,
        ino,
        mtime_ms,
    }
}

/// Performs jailed `lstat` on `rel` inside `root` without following the final
/// component (while rejecting any intermediate symlink traversal or root swap).
pub(crate) fn lstat_jailed_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
) -> Result<FsStat, String> {
    let (_, target, _) = resolve_jailed_target_pinned(root, pinned_dev_ino, rel, true)?;
    let meta = fs::symlink_metadata(&target)
        .map_err(|err| format!("Unable to lstat '{}': {}", rel, err))?;
    Ok(metadata_to_fs_stat(&meta))
}

/// Returns `true` when raw encoded path bytes carry a trailing directory
/// indicator (`/`, `\`, `/.`, or `\.`) requiring the final resolved entry to be
/// a directory under POSIX semantics.
fn encoded_bytes_require_dir(bytes: &[u8]) -> bool {
    bytes.ends_with(b"/")
        || bytes.ends_with(b"\\")
        || bytes.ends_with(b"/.")
        || bytes.ends_with(b"\\.")
}

/// Performs symlink-following `stat` on `rel` strictly confined inside `root`
/// using iterative component-by-component `symlink_metadata` + `read_link`
/// resolution bounded by [`MAX_SYMLINK_HOPS`] and [`MAX_SYMLINK_COMPONENTS`].
///
/// Unlike `fs::canonicalize`, this never asks the OS kernel to traverse any
/// path outside `canonical_root`, so absolute symlinks, `..` escapes that
/// bounce back into the jail, and out-of-jail existence or permission oracles
/// all fail closed immediately with a uniform error.
pub(crate) fn stat_jailed_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
) -> Result<FsStat, String> {
    const JAIL_ESCAPE_ERR: &str = "Access denied: path escapes sandbox root";

    enum StatComp {
        CurDir,
        ParentDir,
        Normal(OsString),
    }

    if rel.bytes().any(|b| b == 0) {
        return Err("Access denied: path contains NUL byte".to_string());
    }
    let rel_path = Path::new(rel);
    if rel_path.is_absolute() || rel.starts_with('/') || rel.starts_with('\\') {
        return Err(JAIL_ESCAPE_ERR.to_string());
    }
    let canonical_root = verify_jailed_root_pinned(root, pinned_dev_ino)?;

    let mut queue: VecDeque<StatComp> = VecDeque::new();
    let mut total_components: usize = 0;
    for comp in rel_path.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(seg) => {
                total_components = total_components.saturating_add(1);
                if total_components > MAX_SYMLINK_COMPONENTS {
                    return Err(format!(
                        "Access denied: '{}' exceeded maximum path expansion ({} components)",
                        rel, MAX_SYMLINK_COMPONENTS
                    ));
                }
                queue.push_back(StatComp::Normal(seg.to_os_string()));
            }
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(JAIL_ESCAPE_ERR.to_string());
            }
        }
    }

    let mut must_be_dir = encoded_bytes_require_dir(rel.as_bytes());
    let mut cur = canonical_root.clone();
    let mut depth: usize = 0;
    let mut hops: usize = 0;
    let mut last_meta: Option<fs::Metadata> = None;

    while let Some(comp) = queue.pop_front() {
        match comp {
            StatComp::CurDir => {}
            StatComp::ParentDir => {
                if depth == 0 {
                    return Err(JAIL_ESCAPE_ERR.to_string());
                }
                cur.pop();
                depth -= 1;
                last_meta = None;
            }
            StatComp::Normal(seg) => {
                cur.push(&seg);
                depth += 1;
                let meta = fs::symlink_metadata(&cur).map_err(|err| {
                    if queue.is_empty() {
                        format!("Unable to stat '{}': {}", rel, err)
                    } else {
                        format!("Unable to traverse '{}': {}", rel, err)
                    }
                })?;

                if meta.file_type().is_symlink() {
                    hops = hops.saturating_add(1);
                    if hops > MAX_SYMLINK_HOPS {
                        return Err(format!(
                            "Access denied: '{}' exceeded maximum symlink depth ({} levels: too many symlink levels)",
                            rel, MAX_SYMLINK_HOPS
                        ));
                    }
                    let target = fs::read_link(&cur).map_err(|err| {
                        format!("Unable to read symlink while resolving '{}': {}", rel, err)
                    })?;
                    let target_bytes = target.as_os_str().as_encoded_bytes();
                    if target_bytes.is_empty() || target_bytes.contains(&0) {
                        return Err(format!(
                            "Access denied: invalid symlink target while resolving '{}'",
                            rel
                        ));
                    }
                    // Reject absolute targets immediately before any further
                    // resolution so escape-and-return symlinks and out-of-jail
                    // probes never invoke the kernel outside `canonical_root`.
                    if target.is_absolute()
                        || target_bytes.starts_with(b"/")
                        || target_bytes.starts_with(b"\\")
                    {
                        return Err(JAIL_ESCAPE_ERR.to_string());
                    }
                    if encoded_bytes_require_dir(target_bytes) && queue.is_empty() {
                        must_be_dir = true;
                    }

                    // Pop the symlink leaf so relative target components resolve
                    // against the symlink's parent directory inside the jail.
                    cur.pop();
                    depth -= 1;
                    last_meta = None;

                    let mut expanded: Vec<StatComp> = Vec::new();
                    for tcomp in target.components() {
                        match tcomp {
                            Component::CurDir => expanded.push(StatComp::CurDir),
                            Component::ParentDir => expanded.push(StatComp::ParentDir),
                            Component::Normal(tseg) => {
                                expanded.push(StatComp::Normal(tseg.to_os_string()));
                            }
                            Component::RootDir | Component::Prefix(_) => {
                                return Err(JAIL_ESCAPE_ERR.to_string());
                            }
                        }
                    }
                    total_components = total_components.saturating_add(expanded.len());
                    if total_components > MAX_SYMLINK_COMPONENTS
                        || queue.len().saturating_add(expanded.len()) > MAX_SYMLINK_COMPONENTS
                    {
                        return Err(format!(
                            "Access denied: '{}' exceeded maximum symlink path expansion ({} components)",
                            rel, MAX_SYMLINK_COMPONENTS
                        ));
                    }
                    for tcomp in expanded.into_iter().rev() {
                        queue.push_front(tcomp);
                    }
                } else {
                    if !queue.is_empty() && !meta.file_type().is_dir() {
                        return Err(format!(
                            "Access denied: '{}' has non-directory ancestor",
                            rel
                        ));
                    }
                    last_meta = Some(meta);
                }
            }
        }
    }

    let recheck_root = verify_jailed_root_pinned(root, pinned_dev_ino)?;
    if recheck_root != canonical_root {
        return Err(
            "Access denied: sandbox root directory identity changed concurrently".to_string(),
        );
    }

    let meta = match last_meta {
        Some(m) => m,
        None => {
            // Re-verify every ancestor from `canonical_root` down to `cur` when
            // resolution ended via `.` or `..`, closing concurrent intermediate
            // symlink-swap races.
            let rel_tail = cur.strip_prefix(&canonical_root).map_err(|_| {
                "Access denied: path escapes sandbox root".to_string()
            })?;
            let mut walk = canonical_root.clone();
            let mut ancestor_meta = fs::symlink_metadata(&walk)
                .map_err(|err| format!("Unable to stat '{}': {}", rel, err))?;
            if ancestor_meta.file_type().is_symlink() || !ancestor_meta.file_type().is_dir() {
                return Err(
                    "Access denied: sandbox root directory identity changed concurrently"
                        .to_string(),
                );
            }
            for comp in rel_tail.components() {
                match comp {
                    Component::Normal(seg) => {
                        walk.push(seg);
                        let m = fs::symlink_metadata(&walk)
                            .map_err(|err| format!("Unable to stat '{}': {}", rel, err))?;
                        if m.file_type().is_symlink() {
                            return Err(format!(
                                "Access denied: '{}' changed concurrently into a symlink during stat",
                                rel
                            ));
                        }
                        if walk != cur && !m.file_type().is_dir() {
                            return Err(format!(
                                "Access denied: '{}' has non-directory ancestor",
                                rel
                            ));
                        }
                        ancestor_meta = m;
                    }
                    _ => {
                        return Err("Access denied: path escapes sandbox root".to_string());
                    }
                }
            }
            let after_root = verify_jailed_root_pinned(root, pinned_dev_ino)?;
            if after_root != canonical_root {
                return Err(
                    "Access denied: sandbox root directory identity changed concurrently"
                        .to_string(),
                );
            }
            ancestor_meta
        }
    };

    if must_be_dir && !meta.file_type().is_dir() {
        return Err(format!("Unable to stat '{}': not a directory", rel));
    }

    Ok(metadata_to_fs_stat(&meta))
}

#[cfg(all(test, unix))]
pub(crate) fn lstat_jailed(root: &Path, rel: &str) -> Result<FsStat, String> {
    lstat_jailed_pinned(root, pin_root_dev_ino(root), rel)
}

/// Opens a verified regular file strictly inside `root` with
/// `O_NOFOLLOW | O_NONBLOCK`, post-open `(dev, ino)` verification, and pinned
/// root checks so symlinks, FIFOs, sockets, devices, and directories are
/// rejected before reading.
fn open_jailed_regular_file_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
) -> Result<(fs::File, fs::Metadata), String> {
    let (canonical_root, target, _) =
        resolve_jailed_target_pinned(root, pinned_dev_ino, rel, false)?;

    // Pre-check file type without following symlinks so FIFOs, symlinks,
    // sockets, and devices fail immediately before `open(2)`.
    let pre_meta = fs::symlink_metadata(&target)
        .map_err(|err| format!("Unable to inspect '{}': {}", rel, err))?;
    if pre_meta.file_type().is_symlink() {
        return Err(format!("Access denied: '{}' is a symlink", rel));
    }
    if !pre_meta.file_type().is_file() {
        return Err(format!("Access denied: '{}' is not a regular file", rel));
    }

    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(platform_o_nofollow() | platform_o_nonblock());
    }
    let file = opts
        .open(&target)
        .map_err(|err| format!("Unable to open '{}': {}", rel, err))?;

    let meta = file
        .metadata()
        .map_err(|err| format!("Unable to inspect '{}': {}", rel, err))?;
    if !meta.is_file() {
        return Err(format!("Access denied: '{}' is not a regular file", rel));
    }

    // Re-verify canonical containment, pinned root identity, and inode stability post-open.
    let recheck_root = verify_jailed_root_pinned(root, pinned_dev_ino)?;
    if recheck_root != canonical_root {
        return Err(
            "Access denied: sandbox root directory identity changed concurrently".to_string(),
        );
    }
    let post_canonical = fs::canonicalize(&target)
        .map_err(|err| format!("Unable to verify '{}': {}", rel, err))?;
    if !post_canonical.starts_with(&canonical_root) {
        return Err(format!("Access denied: '{}' escapes sandbox root", rel));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let path_meta = fs::symlink_metadata(&post_canonical)
            .map_err(|err| format!("Unable to verify '{}': {}", rel, err))?;
        if path_meta.file_type().is_symlink()
            || path_meta.dev() != meta.dev()
            || path_meta.ino() != meta.ino()
        {
            return Err(format!(
                "Access denied: '{}' changed concurrently while opening",
                rel
            ));
        }
    }

    Ok((file, meta))
}

/// Opens and reads raw bytes of a regular file jailed inside `root`, rejecting
/// symlinks, FIFOs, sockets, devices, directories, ancestor-symlink escapes,
/// root `(dev, ino)` swaps, and oversized files (`> max_bytes`).
pub(crate) fn read_jailed_bytes_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
    max_bytes: usize,
) -> Result<Vec<u8>, String> {
    let (file, meta) = open_jailed_regular_file_pinned(root, pinned_dev_ino, rel)?;

    let max_bytes = clamp_safe_io_bytes(max_bytes);
    if meta.len() > max_bytes as u64 {
        return Err(format!(
            "Access denied: '{}' exceeds sandbox read limit ({} > {} bytes)",
            rel,
            meta.len(),
            max_bytes
        ));
    }

    let prealloc = meta.len().min(max_bytes as u64).min(64 * 1024) as usize;
    let mut buf = Vec::with_capacity(prealloc);
    let mut limited = file.take((max_bytes as u64).saturating_add(1));
    limited
        .read_to_end(&mut buf)
        .map_err(|err| format!("Unable to read '{}': {}", rel, err))?;
    if buf.len() > max_bytes {
        return Err(format!(
            "Access denied: '{}' exceeds sandbox read limit ({} bytes)",
            rel, max_bytes
        ));
    }
    Ok(buf)
}

/// Computes the raw 32-byte FIPS 180-4 SHA-256 digest of a regular file
/// strictly inside `root` by streaming 64 KiB chunks bounded by
/// `max_hash_bytes` without loading the entire file into memory. Records bytes
/// hashed into `bytes_out` (even on early limit rejection) so callers can debit
/// proportional VM step budgets, and zeroizes the internal hasher state and
/// chunk buffer on all exit paths.
pub(crate) fn sha256_bytes_jailed_pinned_counted(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
    max_hash_bytes: usize,
    bytes_out: Option<&AtomicU64>,
) -> Result<[u8; 32], String> {
    struct ZeroizeVecOnDrop(Vec<u8>);
    impl Drop for ZeroizeVecOnDrop {
        fn drop(&mut self) {
            zeroize_bytes(&mut self.0);
        }
    }

    let (file, meta) = open_jailed_regular_file_pinned(root, pinned_dev_ino, rel)?;
    let max_hash_bytes = clamp_safe_io_bytes(max_hash_bytes);
    let limit = max_hash_bytes as u64;
    if meta.len() > limit {
        return Err(format!(
            "Access denied: '{}' exceeds maximum hash byte limit ({} > {} bytes)",
            rel,
            meta.len(),
            max_hash_bytes
        ));
    }
    let mut limited = file.take(limit.saturating_add(1));
    let mut hasher = crate::common::sha256::Sha256::new();
    let mut chunk = ZeroizeVecOnDrop(vec![0u8; 64 * 1024]);
    let mut total_read: u64 = 0;
    loop {
        match limited.read(&mut chunk.0) {
            Ok(0) => break,
            Ok(n) => {
                total_read = total_read.saturating_add(n as u64);
                if let Some(counter) = bytes_out {
                    counter.store(total_read, Ordering::Release);
                }
                if total_read > limit {
                    let _ = hasher.finalize_bytes_zeroizing();
                    return Err(format!(
                        "Access denied: '{}' exceeds maximum hash byte limit ({} bytes)",
                        rel, max_hash_bytes
                    ));
                }
                hasher.update(&chunk.0[..n]);
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => {
                let _ = hasher.finalize_bytes_zeroizing();
                return Err(format!("Unable to read '{}': {}", rel, err));
            }
        }
    }
    Ok(hasher.finalize_bytes_zeroizing())
}

/// Computes the lowercase 64-character hex FIPS 180-4 SHA-256 digest of a
/// regular file strictly inside `root` by streaming 64 KiB chunks bounded by
/// `max_hash_bytes` without loading the entire file into memory. Records bytes
/// hashed into `bytes_out` (even on early limit rejection) so callers can debit
/// proportional VM step budgets.
pub(crate) fn sha256_hex_jailed_pinned_counted(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
    max_hash_bytes: usize,
    bytes_out: Option<&AtomicU64>,
) -> Result<String, String> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let digest = sha256_bytes_jailed_pinned_counted(
        root,
        pinned_dev_ino,
        rel,
        max_hash_bytes,
        bytes_out,
    )?;
    let mut out = String::with_capacity(64);
    for b in digest {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    Ok(out)
}

/// Convenience wrapper over [`sha256_hex_jailed_pinned_counted`] without a
/// separate byte-counter sink.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn sha256_hex_jailed_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
    max_hash_bytes: usize,
) -> Result<String, String> {
    sha256_hex_jailed_pinned_counted(root, pinned_dev_ino, rel, max_hash_bytes, None)
}

/// Opens an attenuated [`JailedDirCap`] scoped strictly to an existing real
/// subdirectory `rel` inside `cap`, inheriting `writable` and byte caps while
/// rejecting symlinks, non-directories, path escapes, revoked caps, and root swaps.
pub(crate) fn open_sub_jailed(cap: &JailedDirCap, rel: &str) -> Result<JailedDirCap, String> {
    verify_cap_active(cap)?;
    let (canonical_root, target, is_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    if is_root {
        return Err("Access denied: subdirectory path must not be the capability root".to_string());
    }
    let meta = fs::symlink_metadata(&target)
        .map_err(|err| format!("Unable to inspect '{}': {}", rel, err))?;
    if meta.file_type().is_symlink() {
        return Err(format!("Access denied: '{}' is a symlink", rel));
    }
    if !meta.file_type().is_dir() {
        return Err(format!("Access denied: '{}' is not a directory", rel));
    }
    let canonical_sub = fs::canonicalize(&target)
        .map_err(|err| format!("Unable to canonicalize '{}': {}", rel, err))?;
    if !canonical_sub.starts_with(&canonical_root) || canonical_sub == canonical_root {
        return Err(format!(
            "Access denied: '{}' escapes parent directory capability",
            rel
        ));
    }
    let recheck_root = verify_jailed_root_pinned(&cap.root, cap.root_dev_ino)?;
    if recheck_root != canonical_root {
        return Err(
            "Access denied: parent directory capability root changed concurrently".to_string(),
        );
    }
    #[cfg(unix)]
    let sub_dev_ino = {
        use std::os::unix::fs::MetadataExt;
        let post_meta = fs::symlink_metadata(&canonical_sub)
            .map_err(|err| format!("Unable to verify '{}': {}", rel, err))?;
        if post_meta.file_type().is_symlink()
            || !post_meta.file_type().is_dir()
            || post_meta.dev() != meta.dev()
            || post_meta.ino() != meta.ino()
        {
            return Err(format!(
                "Access denied: '{}' changed concurrently while opening subdirectory capability",
                rel
            ));
        }
        Some((post_meta.dev(), post_meta.ino()))
    };
    #[cfg(not(unix))]
    let sub_dev_ino = None;

    let rng_seed = if cap.writable {
        init_dir_cap_seed(&canonical_sub)
    } else {
        [0u8; 32]
    };
    Ok(JailedDirCap {
        root: canonical_sub,
        root_dev_ino: sub_dev_ino,
        writable: cap.writable,
        max_read_bytes: cap.max_read_bytes,
        max_write_bytes: cap.max_write_bytes,
        rng_seed,
        rng_counter: Arc::new(AtomicU64::new(0)),
        revoked: cap.revoked.clone(),
        temp_meta: None,
    })
}

/// Attenuates `cap` into a read-only [`JailedDirCap`] over the same pinned
/// root directory after verifying the root pin and revocation state.
pub(crate) fn downgrade_ro_jailed(cap: &JailedDirCap) -> Result<JailedDirCap, String> {
    verify_cap_active(cap)?;
    let canonical_root = verify_jailed_root_pinned(&cap.root, cap.root_dev_ino)?;
    Ok(JailedDirCap {
        root: canonical_root,
        root_dev_ino: cap.root_dev_ino,
        writable: false,
        max_read_bytes: cap.max_read_bytes,
        max_write_bytes: 0,
        rng_seed: [0u8; 32],
        rng_counter: Arc::new(AtomicU64::new(0)),
        revoked: cap.revoked.clone(),
        temp_meta: None,
    })
}

/// Recursively walks a real directory inside `root` without following symlinks,
/// bounded by [`MAX_DIR_WALK_DEPTH`], [`MAX_DIR_WALK_ENTRIES`], and
/// [`MAX_DIR_WALK_BYTES`], returning deterministically sorted POSIX
/// (`/`-separated) paths relative to the walked start directory.
pub(crate) fn walk_jailed_dir_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
) -> Result<Vec<String>, String> {
    walk_jailed_dir_with_limits(
        root,
        pinned_dev_ino,
        rel,
        MAX_DIR_WALK_DEPTH,
        MAX_DIR_WALK_ENTRIES,
        MAX_DIR_WALK_BYTES,
    )
}

fn walk_jailed_dir_with_limits(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
    max_depth: usize,
    max_entries: usize,
    max_bytes: usize,
) -> Result<Vec<String>, String> {
    walk_jailed_dir_entries_with_limits(
        root,
        pinned_dev_ino,
        rel,
        max_depth,
        max_entries,
        max_bytes,
    )
    .map(|entries| entries.into_iter().map(|e| e.path).collect())
}

/// Recursively walks a real directory inside `root` without following symlinks,
/// bounded by [`MAX_DIR_WALK_DEPTH`], [`MAX_DIR_WALK_ENTRIES`], and
/// [`MAX_DIR_WALK_BYTES`], returning deterministically sorted [`DirWalkEntry`]
/// items pairing each relative POSIX path with its `symlink_metadata` captured
/// during traversal (zero extra stat syscalls, zero walk-to-stat TOCTOU).
pub(crate) fn walk_jailed_dir_entries_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
) -> Result<Vec<DirWalkEntry>, String> {
    walk_jailed_dir_entries_with_limits(
        root,
        pinned_dev_ino,
        rel,
        MAX_DIR_WALK_DEPTH,
        MAX_DIR_WALK_ENTRIES,
        MAX_DIR_WALK_BYTES,
    )
}

fn walk_jailed_dir_entries_with_limits(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
    max_depth: usize,
    max_entries: usize,
    max_bytes: usize,
) -> Result<Vec<DirWalkEntry>, String> {
    let (canonical_root, start_target, _) =
        resolve_jailed_target_pinned(root, pinned_dev_ino, rel, true)?;
    let start_meta = fs::symlink_metadata(&start_target)
        .map_err(|err| format!("Unable to inspect '{}': {}", rel, err))?;
    if start_meta.file_type().is_symlink() || !start_meta.file_type().is_dir() {
        return Err(format!("Access denied: '{}' is not a real directory", rel));
    }

    let start_rel: String = Path::new(rel)
        .components()
        .filter_map(|comp| match comp {
            Component::Normal(seg) => seg.to_str(),
            _ => None,
        })
        .collect::<Vec<_>>()
        .join("/");

    let mut total_bytes: usize = start_rel.len();
    if total_bytes > max_bytes {
        return Err(format!(
            "Access denied: directory walk '{}' exceeded maximum path byte limit ({})",
            rel, max_bytes
        ));
    }

    let mut results: Vec<DirWalkEntry> = Vec::new();
    // Store paths relative to `root` on `stack` so every popped directory is
    // re-resolved from the pinned root through `resolve_jailed_target_pinned`
    // (closing concurrent ancestor-symlink swap TOCTOU windows).
    let mut stack: Vec<(String, usize)> = vec![(start_rel.clone(), 0)];

    while let Some((full_rel, depth)) = stack.pop() {
        let (cur_root, dir_path, _) =
            resolve_jailed_target_pinned(root, pinned_dev_ino, &full_rel, true)?;
        if cur_root != canonical_root {
            return Err(
                "Access denied: sandbox root directory identity changed concurrently".to_string(),
            );
        }
        let dir_meta = fs::symlink_metadata(&dir_path)
            .map_err(|err| format!("Unable to inspect directory during walk '{}': {}", rel, err))?;
        if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
            return Err(format!(
                "Access denied: directory changed concurrently during walk '{}'",
                rel
            ));
        }

        let prefix: &str = if start_rel.is_empty() {
            full_rel.as_str()
        } else if full_rel == start_rel {
            ""
        } else if let Some(rest) = full_rel
            .strip_prefix(start_rel.as_str())
            .and_then(|s| s.strip_prefix('/'))
        {
            rest
        } else {
            return Err(format!(
                "Access denied: directory walk '{}' escaped start prefix",
                rel
            ));
        };

        let entries = fs::read_dir(&dir_path)
            .map_err(|err| format!("Unable to read directory during walk '{}': {}", rel, err))?;
        for entry in entries {
            if results.len() >= max_entries {
                return Err(format!(
                    "Access denied: directory walk '{}' exceeded maximum entry limit ({})",
                    rel, max_entries
                ));
            }
            let entry = entry
                .map_err(|err| format!("Unable to read dir entry during walk '{}': {}", rel, err))?;
            let name = entry.file_name().into_string().map_err(|_| {
                format!(
                    "Access denied: non-UTF-8 directory entry encountered during walk '{}'",
                    rel
                )
            })?;
            if name.is_empty()
                || name == "."
                || name == ".."
                || name.contains('/')
                || name.contains('\\')
                || name.contains('\0')
            {
                return Err(format!(
                    "Access denied: invalid directory entry name encountered during walk '{}'",
                    rel
                ));
            }
            let entry_rel = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{}/{}", prefix, name)
            };
            let child_path = dir_path.join(&name);
            let child_meta = fs::symlink_metadata(&child_path).map_err(|err| {
                format!("Unable to inspect '{}' during walk '{}': {}", entry_rel, rel, err)
            })?;
            let is_real_dir =
                !child_meta.file_type().is_symlink() && child_meta.file_type().is_dir();
            let child_full_rel = if is_real_dir {
                if depth >= max_depth {
                    return Err(format!(
                        "Access denied: directory walk '{}' exceeded maximum nesting depth ({})",
                        rel, max_depth
                    ));
                }
                Some(if full_rel.is_empty() {
                    name
                } else {
                    format!("{}/{}", full_rel, name)
                })
            } else {
                None
            };
            let added_bytes = entry_rel
                .len()
                .saturating_add(child_full_rel.as_ref().map_or(0, String::len));
            let next_bytes = total_bytes.saturating_add(added_bytes);
            if next_bytes > max_bytes {
                return Err(format!(
                    "Access denied: directory walk '{}' exceeded maximum path byte limit ({})",
                    rel, max_bytes
                ));
            }
            total_bytes = next_bytes;
            if let Some(next_dir_rel) = child_full_rel {
                stack.push((next_dir_rel, depth + 1));
            }
            results.push(DirWalkEntry {
                path: entry_rel,
                stat: metadata_to_fs_stat(&child_meta),
            });
        }
    }

    results.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(results)
}

/// Lists sorted directory entry names inside a jailed directory without
/// following symlinks, capped at [`MAX_DIR_LIST_ENTRIES`].
pub(crate) fn list_jailed_dir_pinned(
    root: &Path,
    pinned_dev_ino: Option<(u64, u64)>,
    rel: &str,
) -> Result<Vec<String>, String> {
    let (_, target, _) = resolve_jailed_target_pinned(root, pinned_dev_ino, rel, true)?;
    let meta = fs::symlink_metadata(&target)
        .map_err(|err| format!("Unable to inspect '{}': {}", rel, err))?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(format!("Access denied: '{}' is not a real directory", rel));
    }
    let mut names = Vec::new();
    let entries = fs::read_dir(&target)
        .map_err(|err| format!("Unable to list '{}': {}", rel, err))?;
    for entry in entries {
        if names.len() >= MAX_DIR_LIST_ENTRIES {
            return Err(format!(
                "Access denied: directory listing '{}' exceeded maximum entry limit ({})",
                rel, MAX_DIR_LIST_ENTRIES
            ));
        }
        let entry = entry.map_err(|err| format!("Unable to read dir entry in '{}': {}", rel, err))?;
        let name = entry.file_name().into_string().map_err(|_| {
            format!(
                "Access denied: non-UTF-8 directory entry encountered in '{}'",
                rel
            )
        })?;
        names.push(name);
    }
    names.sort();
    Ok(names)
}

/// Validates a sandboxed POSIX permission mode (`0..=0o777`), explicitly
/// forbidding setuid (`0o4000`), setgid (`0o2000`), and sticky (`0o1000`) bits.
fn validate_sandbox_mode(mode: i64) -> Result<u32, String> {
    if !(0..=0o777).contains(&mode) {
        return Err(format!(
            "Invalid POSIX mode {} (expected 0..=0o777; setuid/setgid/sticky bits are forbidden)",
            mode
        ));
    }
    Ok(mode as u32)
}

/// Removes `tmp_path` only when it still matches the regular file `(dev, ino)`
/// created by this process, preventing destructive unlinks after concurrent
/// symlink or file swaps.
#[cfg(unix)]
fn cleanup_owned_tmp(tmp_path: &Path, expected_dev: u64, expected_ino: u64) {
    use std::os::unix::fs::MetadataExt;
    if let Ok(meta) = fs::symlink_metadata(tmp_path) {
        if !meta.file_type().is_symlink()
            && meta.file_type().is_file()
            && meta.dev() == expected_dev
            && meta.ino() == expected_ino
        {
            let _ = fs::remove_file(tmp_path);
        }
    }
}

/// Removes `dir_path` only when it still matches the real directory `(dev, ino)`
/// created by this process, preventing destructive `rmdir` after concurrent
/// directory or symlink swaps.
#[cfg(unix)]
fn cleanup_owned_dir(dir_path: &Path, expected_dev: u64, expected_ino: u64) {
    use std::os::unix::fs::MetadataExt;
    if let Ok(meta) = fs::symlink_metadata(dir_path) {
        if !meta.file_type().is_symlink()
            && meta.file_type().is_dir()
            && meta.dev() == expected_dev
            && meta.ino() == expected_ino
        {
            let _ = fs::remove_dir(dir_path);
        }
    }
}

/// Atomically writes `data` to `rel` inside a writable jailed directory using
/// a `create_new` + `O_NOFOLLOW | O_NONBLOCK` sibling temp file, fd-level
/// `fchmod` (`File::set_permissions`) to the explicit mode (`0o600` by default,
/// or `Some mode` in `0..=0o777` such as `0o644` / `0o755`), optional
/// `sync_all()` flushing both data and final permissions, ancestor and
/// destination re-verification, and atomic `rename`.
pub(crate) fn write_jailed_bytes_sync(
    cap: &JailedDirCap,
    rel: &str,
    data: &[u8],
    mode: Option<i64>,
    sync: bool,
) -> Result<(), String> {
    verify_cap_active(cap)?;
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let target_mode = match mode {
        None => 0o600u32,
        Some(m) => validate_sandbox_mode(m)?,
    };
    if data.len() > cap.max_write_bytes {
        return Err(format!(
            "Access denied: write payload exceeds sandbox write limit ({} > {} bytes)",
            data.len(),
            cap.max_write_bytes
        ));
    }
    let (canonical_root, target, _) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    let parent = target
        .parent()
        .ok_or_else(|| format!("Invalid destination path '{}'", rel))?;

    // Reject existing symlinks, directories, FIFOs, sockets, or devices.
    if let Ok(existing) = fs::symlink_metadata(&target) {
        if existing.file_type().is_symlink() || !existing.file_type().is_file() {
            return Err(format!(
                "Access denied: destination '{}' is not a regular file",
                rel
            ));
        }
    }

    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600)
            .custom_flags(platform_o_nofollow() | platform_o_nonblock());
    }

    let (tmp_path, mut tmp) = {
        const MAX_TMP_ATTEMPTS: usize = 4;
        let mut opened = None;
        for attempt in 0..MAX_TMP_ATTEMPTS {
            let suffix = cap.next_temp_suffix();
            let candidate = parent.join(format!(".kk-tmp-{}", suffix));
            match opts.open(&candidate) {
                Ok(f) => {
                    opened = Some((candidate, f));
                    break;
                }
                Err(err)
                    if err.kind() == io::ErrorKind::AlreadyExists
                        && attempt + 1 < MAX_TMP_ATTEMPTS =>
                {
                    continue;
                }
                Err(err) => {
                    return Err(format!(
                        "Unable to create temp file for '{}': {}",
                        rel, err
                    ));
                }
            }
        }
        opened.ok_or_else(|| {
            format!(
                "Exhausted collision retries creating temp file for '{}'",
                rel
            )
        })?
    };

    let tmp_meta = tmp.metadata().map_err(|err| {
        let _ = fs::remove_file(&tmp_path);
        format!("Unable to inspect temp file for '{}': {}", rel, err)
    })?;
    if !tmp_meta.is_file() {
        drop(tmp);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "Access denied: temp file for '{}' is not a regular file",
            rel
        ));
    }
    #[cfg(unix)]
    let (tmp_dev, tmp_ino) = {
        use std::os::unix::fs::MetadataExt;
        (tmp_meta.dev(), tmp_meta.ino())
    };

    let remove_if_owned = |path: &Path| {
        #[cfg(unix)]
        cleanup_owned_tmp(path, tmp_dev, tmp_ino);
        #[cfg(not(unix))]
        let _ = fs::remove_file(path);
    };

    // Re-verify pinned root identity and canonical containment BEFORE writing
    // any payload bytes so a concurrent parent-directory symlink swap can never
    // leak payload contents outside the jail.
    let pre_write_root = match verify_jailed_root_pinned(&cap.root, cap.root_dev_ino) {
        Ok(r) => r,
        Err(err) => {
            drop(tmp);
            return Err(err);
        }
    };
    if pre_write_root != canonical_root {
        drop(tmp);
        return Err(
            "Access denied: sandbox root directory identity changed concurrently".to_string(),
        );
    }
    let canon_tmp = match fs::canonicalize(&tmp_path) {
        Ok(p) => p,
        Err(err) => {
            drop(tmp);
            return Err(format!("Unable to verify temp file for '{}': {}", rel, err));
        }
    };
    if !canon_tmp.starts_with(&canonical_root) {
        drop(tmp);
        return Err(format!(
            "Access denied: temp file for '{}' escaped sandbox root before write",
            rel
        ));
    }

    if let Err(err) = tmp.write_all(data).and_then(|()| tmp.flush()) {
        drop(tmp);
        remove_if_owned(&tmp_path);
        return Err(format!("Unable to write '{}': {}", rel, err));
    }

    // Apply exact requested mode on the open file descriptor (`fchmod`) before
    // `sync_all` and `rename`, so final inode permissions are flushed durably
    // alongside file data regardless of ambient process `umask` and with zero
    // path TOCTOU.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let perms = fs::Permissions::from_mode(target_mode);
        if let Err(err) = tmp.set_permissions(perms) {
            drop(tmp);
            remove_if_owned(&tmp_path);
            return Err(format!(
                "Unable to set mode on temp file for '{}': {}",
                rel, err
            ));
        }
    }
    #[cfg(not(unix))]
    {
        let mut perms = tmp_meta.permissions();
        perms.set_readonly((target_mode & 0o222) == 0);
        if let Err(err) = tmp.set_permissions(perms) {
            drop(tmp);
            remove_if_owned(&tmp_path);
            return Err(format!(
                "Unable to set mode on temp file for '{}': {}",
                rel, err
            ));
        }
    }

    if sync {
        if let Err(err) = tmp.sync_all() {
            drop(tmp);
            remove_if_owned(&tmp_path);
            return Err(format!("Unable to sync '{}': {}", rel, err));
        }
    }
    drop(tmp);

    // Re-verify ancestor chain, temp-file inode stability, and destination
    // file type immediately prior to atomic `rename`.
    let (_, rechecked_target, _) =
        match resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false) {
            Ok(v) => v,
            Err(err) => {
                // Do not unlink `tmp_path` if the sandbox root or ancestor chain changed.
                return Err(err);
            }
        };
    if rechecked_target != target {
        return Err(format!(
            "Access denied: destination path '{}' changed concurrently",
            rel
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let check_tmp = fs::symlink_metadata(&tmp_path)
            .map_err(|err| format!("Unable to verify temp file for '{}': {}", rel, err))?;
        if check_tmp.file_type().is_symlink()
            || !check_tmp.file_type().is_file()
            || check_tmp.dev() != tmp_dev
            || check_tmp.ino() != tmp_ino
        {
            // Do not unlink `tmp_path`: it is no longer the inode we created.
            return Err(format!(
                "Access denied: temp file for '{}' changed concurrently",
                rel
            ));
        }
    }
    if let Ok(existing) = fs::symlink_metadata(&target) {
        if existing.file_type().is_symlink() || !existing.file_type().is_file() {
            remove_if_owned(&tmp_path);
            return Err(format!(
                "Access denied: destination '{}' changed into non-regular file",
                rel
            ));
        }
    }

    if let Err(err) = fs::rename(&tmp_path, &target) {
        remove_if_owned(&tmp_path);
        return Err(format!("Unable to commit write to '{}': {}", rel, err));
    }
    if sync {
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            let parent_file = OpenOptions::new()
                .read(true)
                .custom_flags(platform_o_nofollow() | platform_o_nonblock())
                .open(parent)
                .map_err(|err| {
                    format!("Unable to open parent directory to sync '{}': {}", rel, err)
                })?;
            let parent_meta = parent_file.metadata().map_err(|err| {
                format!(
                    "Unable to inspect parent directory to sync '{}': {}",
                    rel, err
                )
            })?;
            if !parent_meta.is_dir() {
                return Err(format!(
                    "Access denied: parent of '{}' is not a directory when syncing",
                    rel
                ));
            }
            parent_file.sync_all().map_err(|err| {
                format!("Unable to sync parent directory for '{}': {}", rel, err)
            })?;
        }
    }
    Ok(())
}

/// Atomically writes `data` to `rel` inside a writable jailed directory without
/// forcing `fsync` (see [`write_jailed_bytes_sync`] for durable `sync_all`).
pub(crate) fn write_jailed_bytes(
    cap: &JailedDirCap,
    rel: &str,
    data: &[u8],
    mode: Option<i64>,
) -> Result<(), String> {
    write_jailed_bytes_sync(cap, rel, data, mode, false)
}

/// Creates a directory inside a writable jailed directory with an atomic POSIX
/// creation mode (`0..=0o777`; setuid/setgid/sticky bits are forbidden).
pub(crate) fn mkdir_jailed(cap: &JailedDirCap, rel: &str, mode: i64) -> Result<(), String> {
    verify_cap_active(cap)?;
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let validated = validate_sandbox_mode(mode)?;
    let (_, target, _) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    let builder = {
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            let mut b = fs::DirBuilder::new();
            b.mode(validated);
            b
        }
        #[cfg(not(unix))]
        {
            let _ = validated;
            fs::DirBuilder::new()
        }
    };
    builder
        .create(&target)
        .map_err(|err| format!("Unable to create directory '{}': {}", rel, err))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        // `mkdir(2)` masks the requested mode with the process `umask`. If
        // `umask` stripped requested bits (for example `0o770` becoming
        // `0o750`), apply the exact validated mode via fd-level `chmod_jailed`
        // so callers get deterministic permissions without touching `umask`.
        let meta = fs::symlink_metadata(&target).map_err(|err| {
            format!(
                "Unable to inspect created directory '{}': {}",
                rel, err
            )
        })?;
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            return Err(format!(
                "Access denied: created directory '{}' changed concurrently",
                rel
            ));
        }
        let (created_dev, created_ino) = (meta.dev(), meta.ino());
        let actual_mode = meta.permissions().mode() & 0o777;
        if actual_mode != validated {
            if let Err(err) = chmod_jailed(cap, rel, mode) {
                if verify_jailed_root_pinned(&cap.root, cap.root_dev_ino).is_ok() {
                    cleanup_owned_dir(&target, created_dev, created_ino);
                }
                return Err(err);
            }
        }
    }
    Ok(())
}

/// Applies POSIX mode bits (`0..=0o777`; setuid/setgid/sticky bits forbidden)
/// to a non-symlink regular file or directory inside a writable jailed
/// directory, preferring `O_NOFOLLOW | O_NONBLOCK` + fd-level `fchmod`
/// (`File::set_permissions`) on Unix and falling back safely on `EACCES` for
/// non-readable modes (`0o000`, `0o100`, `0o200`, `0o300`) with pre- and
/// post-operation root-pin and `(dev, ino)` verification.
pub(crate) fn chmod_jailed(cap: &JailedDirCap, rel: &str, mode: i64) -> Result<(), String> {
    verify_cap_active(cap)?;
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let validated = validate_sandbox_mode(mode)?;
    let (canonical_root, target, is_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, true)?;
    let pre_meta = fs::symlink_metadata(&target)
        .map_err(|err| format!("Unable to inspect '{}': {}", rel, err))?;
    if pre_meta.file_type().is_symlink() {
        return Err(format!(
            "Access denied: refusing to chmod symlink '{}'",
            rel
        ));
    }
    if !pre_meta.file_type().is_file() && !pre_meta.file_type().is_dir() {
        return Err(format!(
            "Access denied: refusing to chmod special file '{}'",
            rel
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
        let pre_dev = pre_meta.dev();
        let pre_ino = pre_meta.ino();
        let is_dir = pre_meta.file_type().is_dir();
        let flags = platform_o_nofollow() | platform_o_nonblock();

        let opened = match OpenOptions::new().read(true).custom_flags(flags).open(&target) {
            Ok(f) => Ok(Some(f)),
            Err(err) if err.kind() == io::ErrorKind::PermissionDenied && !is_dir => {
                match OpenOptions::new().write(true).custom_flags(flags).open(&target) {
                    Ok(f) => Ok(Some(f)),
                    Err(werr) if werr.kind() == io::ErrorKind::PermissionDenied => Ok(None),
                    Err(werr) => Err(format!("Unable to open '{}' for chmod: {}", rel, werr)),
                }
            }
            Err(err) if err.kind() == io::ErrorKind::PermissionDenied => Ok(None),
            Err(err) => Err(format!("Unable to open '{}' for chmod: {}", rel, err)),
        }?;

        let perms = fs::Permissions::from_mode(validated);
        if let Some(file) = opened {
            let post_meta = file
                .metadata()
                .map_err(|err| format!("Unable to inspect opened '{}': {}", rel, err))?;
            if !post_meta.is_file() && !post_meta.is_dir() {
                return Err(format!(
                    "Access denied: refusing to chmod non-regular/non-directory '{}'",
                    rel
                ));
            }
            let recheck_root = verify_jailed_root_pinned(&cap.root, cap.root_dev_ino)?;
            if recheck_root != canonical_root {
                return Err(
                    "Access denied: sandbox root directory identity changed concurrently"
                        .to_string(),
                );
            }
            let post_canonical = fs::canonicalize(&target)
                .map_err(|err| format!("Unable to verify '{}': {}", rel, err))?;
            if !post_canonical.starts_with(&canonical_root) {
                return Err(format!("Access denied: '{}' escapes sandbox root", rel));
            }
            let path_meta = fs::symlink_metadata(&post_canonical)
                .map_err(|err| format!("Unable to verify '{}': {}", rel, err))?;
            if path_meta.file_type().is_symlink()
                || path_meta.dev() != post_meta.dev()
                || path_meta.ino() != post_meta.ino()
            {
                return Err(format!(
                    "Access denied: '{}' changed concurrently before chmod",
                    rel
                ));
            }
            file.set_permissions(perms)
                .map_err(|err| format!("Unable to chmod '{}': {}", rel, err))
        } else {
            // Narrow `EACCES`-only path fallback under `#![forbid(unsafe_code)]`:
            // POSIX `open(O_RDONLY)` / `open(O_WRONLY)` fails with `EACCES` on
            // non-readable/non-writable modes (`0o000`..`0o300`), and safe Rust
            // `std` provides no fd-level `fchmod` / `O_PATH` equivalent for
            // those modes. Re-verify the pinned root, ancestor containment, and
            // non-symlink `(dev, ino)` immediately before and after
            // `fs::set_permissions`.
            let (recheck_root, recheck_target, _) =
                resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, true)?;
            if recheck_root != canonical_root || recheck_target != target {
                return Err(format!(
                    "Access denied: '{}' changed concurrently before chmod",
                    rel
                ));
            }
            if !is_root {
                let parent = target
                    .parent()
                    .ok_or_else(|| format!("Invalid chmod target '{}'", rel))?;
                let canon_parent = fs::canonicalize(parent)
                    .map_err(|err| format!("Unable to verify parent of '{}': {}", rel, err))?;
                if !canon_parent.starts_with(&canonical_root) {
                    return Err(format!("Access denied: '{}' escapes sandbox root", rel));
                }
            }
            let cur_meta = fs::symlink_metadata(&target)
                .map_err(|err| format!("Unable to verify '{}': {}", rel, err))?;
            if cur_meta.file_type().is_symlink()
                || (!cur_meta.file_type().is_file() && !cur_meta.file_type().is_dir())
                || cur_meta.dev() != pre_dev
                || cur_meta.ino() != pre_ino
            {
                return Err(format!(
                    "Access denied: '{}' changed concurrently before chmod",
                    rel
                ));
            }
            fs::set_permissions(&target, perms)
                .map_err(|err| format!("Unable to chmod '{}': {}", rel, err))?;
            let after_root = verify_jailed_root_pinned(&cap.root, cap.root_dev_ino)?;
            let post_meta = fs::symlink_metadata(&target)
                .map_err(|err| format!("Unable to verify '{}' after chmod: {}", rel, err))?;
            if after_root != canonical_root
                || post_meta.file_type().is_symlink()
                || post_meta.dev() != pre_dev
                || post_meta.ino() != pre_ino
            {
                return Err(format!(
                    "Access denied: '{}' changed concurrently during chmod",
                    rel
                ));
            }
            Ok(())
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (canonical_root, is_root);
        let mut perms = pre_meta.permissions();
        perms.set_readonly((validated & 0o222) == 0);
        fs::set_permissions(&target, perms)
            .map_err(|err| format!("Unable to chmod '{}': {}", rel, err))
    }
}

/// Removes a single file, symlink, or empty directory inside a writable jailed
/// directory (never removes the jail root itself and never recurses).
pub(crate) fn remove_jailed(cap: &JailedDirCap, rel: &str) -> Result<(), String> {
    verify_cap_active(cap)?;
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let (_, target, is_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    if is_root {
        return Err("Access denied: cannot remove directory capability root".to_string());
    }
    let meta = fs::symlink_metadata(&target)
        .map_err(|err| format!("Unable to inspect '{}': {}", rel, err))?;
    if meta.file_type().is_dir() && !meta.file_type().is_symlink() {
        fs::remove_dir(&target)
            .map_err(|err| format!("Unable to remove directory '{}': {}", rel, err))
    } else {
        fs::remove_file(&target)
            .map_err(|err| format!("Unable to remove '{}': {}", rel, err))
    }
}

/// Maximum directory depth for `mkdir_all_jailed` (matches `MAX_REMOVE_ALL_DEPTH`).
const MAX_MKDIR_ALL_DEPTH: usize = MAX_REMOVE_ALL_DEPTH;

/// Recursively creates directories inside a writable jailed directory with an
/// explicit POSIX mode in `0..=0o777`, validating every intermediate component
/// against symlink traversal, excessive depth, and root swaps.
pub(crate) fn mkdir_all_jailed(cap: &JailedDirCap, rel: &str, mode: i64) -> Result<(), String> {
    verify_cap_active(cap)?;
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let validated = validate_sandbox_mode(mode)?;
    if rel.bytes().any(|b| b == 0) {
        return Err("Access denied: path contains NUL byte".to_string());
    }
    if Path::new(rel).is_absolute() || rel.starts_with('/') || rel.starts_with('\\') {
        return Err(format!(
            "Access denied: absolute path '{}' is not permitted in sandbox",
            rel
        ));
    }
    let mut normal_segments: Vec<&std::ffi::OsStr> = Vec::new();
    for comp in Path::new(rel).components() {
        match comp {
            Component::Normal(seg) => {
                normal_segments.push(seg);
                if normal_segments.len() > MAX_MKDIR_ALL_DEPTH {
                    return Err(format!(
                        "Access denied: directory creation exceeded maximum nesting depth ({})",
                        MAX_MKDIR_ALL_DEPTH
                    ));
                }
            }
            Component::CurDir => {}
            _ => {
                return Err(format!(
                    "Access denied: path '{}' must stay inside directory capability",
                    rel
                ));
            }
        }
    }
    let (canonical_root, _, _) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, ".", true)?;
    let mut cur = canonical_root;
    let mut partial = String::new();
    for seg in normal_segments {
        let s = seg.to_string_lossy();
        if !partial.is_empty() {
            partial.push('/');
        }
        partial.push_str(&s);
        cur.push(seg);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                    return Err(format!(
                        "Access denied: '{}' already exists and is not a real directory",
                        partial
                    ));
                }
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                mkdir_jailed(cap, &partial, validated as i64)?;
            }
            Err(err) => {
                return Err(format!("Unable to inspect '{}': {}", partial, err));
            }
        }
    }
    Ok(())
}

/// Maximum entries removed by a single `remove_all_jailed` call (DoS guard).
const MAX_REMOVE_ALL_ENTRIES: usize = 65_536;
/// Maximum directory depth for `remove_all_jailed` (stack safety guard).
const MAX_REMOVE_ALL_DEPTH: usize = 64;
/// Maximum cumulative relative path bytes tracked on the removal stack (16 MiB).
const MAX_REMOVE_ALL_PATH_BYTES: usize = 16 * 1024 * 1024;

/// Restores owner `rwx` (`0o700`) permissions on a verified real non-symlink
/// directory strictly inside `(root, root_dev_ino)` during temporary-directory
/// teardown so read-only subdirectories (e.g. `0o500` or `0o000`) can be
/// enumerated and removed cleanly without following symlinks.
fn restore_dir_0700_jailed(
    root: &Path,
    root_dev_ino: Option<(u64, u64)>,
    target: &Path,
    pre_meta: &fs::Metadata,
    label: &str,
) -> Result<(), String> {
    if pre_meta.file_type().is_symlink() || !pre_meta.file_type().is_dir() {
        return Ok(());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
        if (pre_meta.permissions().mode() & 0o700) == 0o700 {
            return Ok(());
        }
        let pre_dev = pre_meta.dev();
        let pre_ino = pre_meta.ino();
        let perms = fs::Permissions::from_mode(0o700);
        let flags = platform_o_nofollow() | platform_o_nonblock();
        match OpenOptions::new().read(true).custom_flags(flags).open(target) {
            Ok(dir_fd) => {
                let fd_meta = dir_fd
                    .metadata()
                    .map_err(|err| format!("Unable to inspect '{}' for teardown: {}", label, err))?;
                if !fd_meta.is_dir() || fd_meta.dev() != pre_dev || fd_meta.ino() != pre_ino {
                    return Err(format!(
                        "Access denied: '{}' changed concurrently during teardown",
                        label
                    ));
                }
                dir_fd
                    .set_permissions(perms)
                    .map_err(|err| format!("Unable to restore 0700 on '{}': {}", label, err))
            }
            Err(err) if err.kind() == io::ErrorKind::PermissionDenied => {
                let recheck_root = if label == "." {
                    let r = verify_jailed_root_pinned(root, root_dev_ino)?;
                    if r != target {
                        return Err(format!(
                            "Access denied: '{}' changed concurrently during teardown",
                            label
                        ));
                    }
                    r
                } else {
                    let (recheck_root, recheck_target, _) =
                        resolve_jailed_target_pinned(root, root_dev_ino, label, true)?;
                    if recheck_target != target {
                        return Err(format!(
                            "Access denied: '{}' changed concurrently during teardown",
                            label
                        ));
                    }
                    let parent = target
                        .parent()
                        .ok_or_else(|| format!("Invalid teardown target '{}'", label))?;
                    let canon_parent = fs::canonicalize(parent).map_err(|e| {
                        format!(
                            "Unable to verify parent of '{}' for teardown: {}",
                            label, e
                        )
                    })?;
                    if !canon_parent.starts_with(&recheck_root) {
                        return Err(format!("Access denied: '{}' escapes sandbox root", label));
                    }
                    recheck_root
                };
                let lmeta = fs::symlink_metadata(target)
                    .map_err(|e| format!("Unable to inspect '{}' for teardown: {}", label, e))?;
                if lmeta.file_type().is_symlink()
                    || !lmeta.file_type().is_dir()
                    || lmeta.dev() != pre_dev
                    || lmeta.ino() != pre_ino
                    || !target.starts_with(&recheck_root)
                {
                    return Err(format!(
                        "Access denied: '{}' changed concurrently during teardown",
                        label
                    ));
                }
                fs::set_permissions(target, perms)
                    .map_err(|e| format!("Unable to restore 0700 on '{}': {}", label, e))?;
                let after_root = verify_jailed_root_pinned(root, root_dev_ino)?;
                let post_meta = fs::symlink_metadata(target).map_err(|e| {
                    format!(
                        "Unable to verify '{}' after restoring teardown permissions: {}",
                        label, e
                    )
                })?;
                if after_root != recheck_root
                    || post_meta.file_type().is_symlink()
                    || !post_meta.file_type().is_dir()
                    || post_meta.dev() != pre_dev
                    || post_meta.ino() != pre_ino
                {
                    return Err(format!(
                        "Access denied: '{}' changed concurrently during teardown",
                        label
                    ));
                }
                Ok(())
            }
            Err(err) => Err(format!(
                "Unable to open '{}' to restore teardown permissions: {}",
                label, err
            )),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (root, root_dev_ino, label);
        let mut perms = pre_meta.permissions();
        if perms.readonly() {
            perms.set_readonly(false);
            fs::set_permissions(target, perms)
                .map_err(|err| format!("Unable to clear readonly on '{}': {}", label, err))?;
        }
        Ok(())
    }
}

/// Decrements a temporary directory's host quota counter at most once across
/// explicit `dir-remove-temp` and `Host` drop cleanup.
fn release_temp_host_counter_once(meta: &TempDirMeta) {
    if meta
        .counter_released
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
    {
        let mut cur = meta.host_counter.load(Ordering::Acquire);
        while cur > 0 {
            match meta.host_counter.compare_exchange_weak(
                cur,
                cur - 1,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => break,
                Err(actual) => cur = actual,
            }
        }
    }
}

/// Bounded iterative non-symlink-following recursive removal of one or more
/// relative subpaths strictly inside `(root, root_dev_ino)`, checking both
/// entry count and cumulative path-byte caps BEFORE pushing each child onto the
/// stack so wide directories cannot cause unbounded heap growth.
fn remove_subpaths_jailed_with_limits(
    root: &Path,
    root_dev_ino: Option<(u64, u64)>,
    initial_entries: Vec<String>,
    max_entries: usize,
    max_depth: usize,
    max_path_bytes: usize,
    restore_dir_perms: bool,
) -> Result<(), String> {
    let mut discovered: usize = 0;
    let mut cumulative_path_bytes: usize = 0;
    let mut stack: Vec<(String, usize, bool)> = Vec::with_capacity(initial_entries.len());
    for entry_rel in initial_entries {
        discovered = discovered.saturating_add(1);
        if discovered > max_entries {
            return Err(format!(
                "Directory removal exceeded maximum entry limit ({})",
                max_entries
            ));
        }
        cumulative_path_bytes = cumulative_path_bytes.saturating_add(entry_rel.len());
        if cumulative_path_bytes > max_path_bytes {
            return Err(format!(
                "Directory removal exceeded maximum path byte limit ({})",
                max_path_bytes
            ));
        }
        stack.push((entry_rel, 0, false));
    }

    while let Some((entry_rel, depth, visited)) = stack.pop() {
        let (_, path, entry_is_root) =
            resolve_jailed_target_pinned(root, root_dev_ino, &entry_rel, false)?;
        if entry_is_root {
            return Err("Access denied: cannot remove directory capability root".to_string());
        }
        let meta = fs::symlink_metadata(&path)
            .map_err(|err| format!("Unable to inspect '{}': {}", entry_rel, err))?;
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            #[cfg(not(unix))]
            if restore_dir_perms && !meta.file_type().is_symlink() {
                let mut perms = meta.permissions();
                if perms.readonly() {
                    perms.set_readonly(false);
                    fs::set_permissions(&path, perms).map_err(|err| {
                        format!("Unable to clear readonly on '{}': {}", entry_rel, err)
                    })?;
                }
            }
            fs::remove_file(&path)
                .map_err(|err| format!("Unable to remove '{}': {}", entry_rel, err))?;
            continue;
        }
        if visited {
            if restore_dir_perms {
                restore_dir_0700_jailed(root, root_dev_ino, &path, &meta, &entry_rel)?;
            }
            fs::remove_dir(&path)
                .map_err(|err| format!("Unable to remove directory '{}': {}", entry_rel, err))?;
            continue;
        }
        if depth >= max_depth {
            return Err(format!(
                "Directory removal exceeded maximum nesting depth ({})",
                max_depth
            ));
        }
        if restore_dir_perms {
            restore_dir_0700_jailed(root, root_dev_ino, &path, &meta, &entry_rel)?;
        }
        stack.push((entry_rel.clone(), depth, true));
        let entries = fs::read_dir(&path)
            .map_err(|err| format!("Unable to read directory '{}': {}", entry_rel, err))?;
        for entry in entries {
            let entry = entry.map_err(|err| format!("Unable to read entry: {}", err))?;
            let name = entry.file_name().into_string().map_err(|_| {
                format!(
                    "Access denied: non-UTF-8 directory entry encountered while removing '{}'",
                    entry_rel
                )
            })?;
            if name.is_empty()
                || name == "."
                || name == ".."
                || name.contains('/')
                || name.contains('\\')
                || name.contains('\0')
            {
                return Err(format!(
                    "Access denied: invalid directory entry name inside '{}'",
                    entry_rel
                ));
            }
            let child_rel = format!("{}/{}", entry_rel, name);
            discovered = discovered.saturating_add(1);
            if discovered > max_entries {
                return Err(format!(
                    "Directory removal exceeded maximum entry limit ({})",
                    max_entries
                ));
            }
            let next_bytes = cumulative_path_bytes.saturating_add(child_rel.len());
            if next_bytes > max_path_bytes {
                return Err(format!(
                    "Directory removal exceeded maximum path byte limit ({})",
                    max_path_bytes
                ));
            }
            cumulative_path_bytes = next_bytes;
            stack.push((child_rel, depth + 1, false));
        }
    }
    Ok(())
}

/// Recursively removes a non-root file, symlink, or directory tree inside a
/// writable jailed directory without ever following symlinks, re-verifying
/// pinned root `(dev, ino)` and non-symlinked ancestry before every filesystem
/// operation.
pub(crate) fn remove_all_jailed(cap: &JailedDirCap, rel: &str) -> Result<(), String> {
    remove_all_jailed_with_limits(
        cap,
        rel,
        MAX_REMOVE_ALL_ENTRIES,
        MAX_REMOVE_ALL_DEPTH,
        MAX_REMOVE_ALL_PATH_BYTES,
    )
}

fn remove_all_jailed_with_limits(
    cap: &JailedDirCap,
    rel: &str,
    max_entries: usize,
    max_depth: usize,
    max_path_bytes: usize,
) -> Result<(), String> {
    verify_cap_active(cap)?;
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let (_, _, is_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    if is_root {
        return Err("Access denied: cannot remove directory capability root".to_string());
    }
    remove_subpaths_jailed_with_limits(
        &cap.root,
        cap.root_dev_ino,
        vec![rel.to_string()],
        max_entries,
        max_depth,
        max_path_bytes,
        false,
    )
}

/// Recursively removes a host-minted temporary directory created by
/// `Fs-Mktemp-Dir`, atomically revoking `cap` (and any attenuated sub/ro caps
/// derived from it), restoring `0o700` permissions on restricted subdirectories
/// inside the jailed root, verifying both parent and root `(dev, ino)` against
/// swaps, and decrementing the host's active temp-directory quota counter once
/// removed without permanently bricking or leaking quota on failure.
pub(crate) fn remove_temp_jailed(cap: &JailedDirCap) -> Result<(), String> {
    let Some(meta) = cap.temp_meta.as_ref() else {
        return Err(
            "Access denied: dir-remove-temp requires a temporary directory capability created by mktemp-dir"
                .to_string(),
        );
    };
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    if meta.revoked.load(Ordering::Acquire) {
        return Err("Temporary directory capability has already been removed".to_string());
    }

    let canonical_parent = verify_jailed_root_pinned(&meta.parent, meta.parent_dev_ino)?;
    let canonical_root = match verify_jailed_root_pinned(&cap.root, cap.root_dev_ino) {
        Ok(r) => r,
        Err(err) => {
            if fs::symlink_metadata(&cap.root)
                .is_err_and(|e| e.kind() == io::ErrorKind::NotFound)
            {
                meta.revoked.store(true, Ordering::Release);
                release_temp_host_counter_once(meta);
            }
            return Err(err);
        }
    };
    if canonical_root == canonical_parent
        || canonical_root.parent() != Some(canonical_parent.as_path())
    {
        return Err(
            "Access denied: temporary directory is no longer confined under its pinned parent"
                .to_string(),
        );
    }

    if meta
        .revoked
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .is_err()
    {
        return Err("Temporary directory capability has already been removed".to_string());
    }

    let teardown_res: Result<(), String> = (|| {
        if let Ok(root_meta) = fs::symlink_metadata(&canonical_root) {
            restore_dir_0700_jailed(
                &cap.root,
                cap.root_dev_ino,
                &canonical_root,
                &root_meta,
                ".",
            )?;
        }

        // Enumerate immediate children inside `canonical_root` with entry and
        // path-byte caps checked before pushing, then remove all descendants
        // without following symlinks (restoring 0o700 on restricted subdirs).
        let mut top_children: Vec<String> = Vec::new();
        let mut top_bytes: usize = 0;
        let entries = fs::read_dir(&canonical_root)
            .map_err(|err| format!("Unable to read temporary directory: {}", err))?;
        for entry in entries {
            let entry = entry.map_err(|err| format!("Unable to read entry: {}", err))?;
            let name = entry.file_name().into_string().map_err(|_| {
                "Access denied: non-UTF-8 directory entry encountered while removing temporary directory"
                    .to_string()
            })?;
            if name.is_empty()
                || name == "."
                || name == ".."
                || name.contains('/')
                || name.contains('\\')
                || name.contains('\0')
            {
                return Err(
                    "Access denied: invalid directory entry name inside temporary directory"
                        .to_string(),
                );
            }
            if top_children.len().saturating_add(1) > MAX_REMOVE_ALL_ENTRIES {
                return Err(format!(
                    "Directory removal exceeded maximum entry limit ({})",
                    MAX_REMOVE_ALL_ENTRIES
                ));
            }
            top_bytes = top_bytes.saturating_add(name.len());
            if top_bytes > MAX_REMOVE_ALL_PATH_BYTES {
                return Err(format!(
                    "Directory removal exceeded maximum path byte limit ({})",
                    MAX_REMOVE_ALL_PATH_BYTES
                ));
            }
            top_children.push(name);
        }

        if !top_children.is_empty() {
            remove_subpaths_jailed_with_limits(
                &cap.root,
                cap.root_dev_ino,
                top_children,
                MAX_REMOVE_ALL_ENTRIES,
                MAX_REMOVE_ALL_DEPTH,
                MAX_REMOVE_ALL_PATH_BYTES,
                true,
            )?;
        }

        let recheck_parent = verify_jailed_root_pinned(&meta.parent, meta.parent_dev_ino)?;
        let recheck_root = verify_jailed_root_pinned(&cap.root, cap.root_dev_ino)?;
        if recheck_parent != canonical_parent
            || recheck_root != canonical_root
            || recheck_root.parent() != Some(recheck_parent.as_path())
        {
            return Err(
                "Access denied: temporary directory identity changed concurrently".to_string(),
            );
        }

        fs::remove_dir(&canonical_root)
            .map_err(|err| format!("Unable to remove temporary directory: {}", err))
    })();

    match teardown_res {
        Ok(()) => {
            release_temp_host_counter_once(meta);
            Ok(())
        }
        Err(err) => {
            if fs::symlink_metadata(&canonical_root)
                .is_err_and(|e| e.kind() == io::ErrorKind::NotFound)
            {
                // Directory is already gone on disk: keep capability revoked and
                // release its host quota slot so it is not permanently leaked.
                release_temp_host_counter_once(meta);
            } else {
                // Directory still exists on disk: roll back revocation so the
                // caller or `Host` drop cleanup can retry removal and reclaim
                // the quota slot instead of permanently leaking it.
                meta.revoked.store(false, Ordering::Release);
            }
            Err(err)
        }
    }
}

/// Creates a symbolic link inside a writable jailed directory without following
/// intermediate symlinks, confining the symlink target strictly inside the
/// directory capability root (rejecting absolute paths and `..` escapes).
pub(crate) fn symlink_jailed(
    cap: &JailedDirCap,
    target: &str,
    link_rel: &str,
) -> Result<(), String> {
    verify_cap_active(cap)?;
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    if target.is_empty() || target.contains('\0') {
        return Err("Invalid symlink target: must be non-empty without NUL bytes".to_string());
    }
    let target_path = Path::new(target);
    if target_path.is_absolute() || target.starts_with('/') || target.starts_with('\\') {
        return Err(format!(
            "Access denied: symlink target '{}' cannot be an absolute path",
            target
        ));
    }
    let (_, link_path, is_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, link_rel, false)?;
    if is_root {
        return Err("Access denied: cannot create symlink at directory capability root".to_string());
    }
    // Reject `..`, root, and prefix components outright so chained relative
    // symlinks (`d0 -> "."`, `d1 -> "d0/.."`) and `dir-rename` depth promotion
    // (`a/esc -> ".."`, rename to `esc`) can never plant an out-of-jail target.
    for comp in target_path.components() {
        match comp {
            Component::CurDir | Component::Normal(_) => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "Access denied: symlink target '{}' escapes directory capability root (relative targets without `..` only)",
                    target
                ));
            }
        }
    }
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(target, &link_path)
            .map_err(|err| format!("Unable to create symlink '{}': {}", link_rel, err))
    }
    #[cfg(not(unix))]
    {
        let _ = link_path;
        Err("Symbolic links are only supported on Unix hosts".to_string())
    }
}

/// Reads the raw UTF-8 target of a symbolic link inside a jailed directory
/// without following intermediate symlinks, rejecting non-UTF-8 targets cleanly.
pub(crate) fn readlink_jailed(cap: &JailedDirCap, rel: &str) -> Result<String, String> {
    verify_cap_active(cap)?;
    let (_, link_path, is_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    if is_root {
        return Err("Access denied: capability root is not a symlink".to_string());
    }
    let dest = fs::read_link(&link_path)
        .map_err(|err| format!("Unable to read symlink '{}': {}", rel, err))?;
    dest.into_os_string()
        .into_string()
        .map_err(|_| format!("Unable to read symlink '{}': symlink target is not valid UTF-8", rel))
}

/// Atomically renames `from_rel` to `to_rel` strictly within the same writable
/// jailed directory (rejecting root renames and symlink ancestor escapes).
pub(crate) fn rename_jailed(
    cap: &JailedDirCap,
    from_rel: &str,
    to_rel: &str,
) -> Result<(), String> {
    verify_cap_active(cap)?;
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let (_, from_path, from_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, from_rel, false)?;
    if from_root {
        return Err("Access denied: cannot rename directory capability root".to_string());
    }
    let (_, to_path, to_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, to_rel, false)?;
    if to_root {
        return Err("Access denied: cannot overwrite directory capability root".to_string());
    }
    fs::rename(&from_path, &to_path).map_err(|err| {
        format!(
            "Unable to rename '{}' to '{}': {}",
            from_rel, to_rel, err
        )
    })
}

/// Searches the current process `PATH` for an executable file named `program`,
/// skipping empty and relative `PATH` entries so CWD shadowing is never
/// possible (pure safe Rust, zero subprocess forks). Inputs containing path
/// separators (`/` or `\`) are rejected so `Os-Which` stays strictly confined
/// to absolute `PATH` directories and never probes arbitrary host paths.
pub fn os_which(program: &str) -> Option<String> {
    let path_var = std::env::var_os("PATH")?;
    os_which_in_path(program, &path_var)
}

#[cfg_attr(not(all(unix, not(target_os = "linux"))), allow(dead_code))]
fn parse_id_groups(text: &str) -> Vec<u32> {
    let mut groups = Vec::new();
    for tok in text.split_whitespace() {
        if !tok.is_empty() && tok.bytes().all(|b| b.is_ascii_digit()) {
            if let Ok(g) = tok.parse::<u32>() {
                groups.push(g);
            }
        }
    }
    groups
}

#[cfg(unix)]
fn current_euid_egid_groups() -> Option<(u32, u32, Vec<u32>)> {
    #[cfg(target_os = "linux")]
    {
        let status = fs::read_to_string("/proc/self/status").ok()?;
        let mut euid: Option<u32> = None;
        let mut egid: Option<u32> = None;
        let mut groups: Vec<u32> = Vec::new();
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("Uid:") {
                let mut parts = rest.split_whitespace();
                let _real = parts.next()?;
                euid = parts.next()?.parse::<u32>().ok();
            } else if let Some(rest) = line.strip_prefix("Gid:") {
                let mut parts = rest.split_whitespace();
                let _real = parts.next()?;
                egid = parts.next()?.parse::<u32>().ok();
            } else if let Some(rest) = line.strip_prefix("Groups:") {
                for tok in rest.split_whitespace() {
                    if let Ok(g) = tok.parse::<u32>() {
                        groups.push(g);
                    }
                }
            }
        }
        Some((euid?, egid?, groups))
    }
    #[cfg(all(unix, not(target_os = "linux")))]
    {
        use std::process::Command;
        use std::time::Duration;
        let pid_str = std::process::id().to_string();
        for ps_bin in ["/bin/ps", "/usr/bin/ps"] {
            if Path::new(ps_bin).is_file() {
                let mut cmd = Command::new(ps_bin);
                cmd.args(["-o", "uid=", "-o", "gid=", "-p", &pid_str])
                    .env_clear();
                if let Ok(out) = crate::kernel::run_command_bounded_with_timeout(
                    &mut cmd,
                    "ps euid egid",
                    512,
                    Some(Duration::from_secs(2)),
                ) {
                    if let Some(pair) = parse_ps_ruid_euid(&out) {
                        if let (Ok(eu), Ok(eg)) = (u32::try_from(pair.uid), u32::try_from(pair.euid))
                        {
                            let mut supp_gids = Vec::new();
                            for id_bin in ["/usr/bin/id", "/bin/id"] {
                                if Path::new(id_bin).is_file() {
                                    let mut id_cmd = Command::new(id_bin);
                                    id_cmd.arg("-G").env_clear();
                                    if let Ok(g_out) =
                                        crate::kernel::run_command_bounded_with_timeout(
                                            &mut id_cmd,
                                            "id -G",
                                            4096,
                                            Some(Duration::from_secs(2)),
                                        )
                                    {
                                        supp_gids = parse_id_groups(&g_out);
                                        break;
                                    }
                                }
                            }
                            return Some((eu, eg, supp_gids));
                        }
                    }
                }
            }
        }
        None
    }
}

#[cfg(unix)]
fn is_path_executable(
    p: &Path,
    cached_creds: &mut Option<Option<(u32, u32, Vec<u32>)>>,
) -> bool {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let Ok(meta) = fs::metadata(p) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    let mode = meta.permissions().mode();
    let exec_bits = mode & 0o111;
    if exec_bits == 0 {
        return false;
    }
    if exec_bits == 0o111 {
        return true;
    }
    let creds = cached_creds.get_or_insert_with(current_euid_egid_groups);
    match creds {
        Some((euid, egid, supp_gids)) => {
            if *euid == 0 {
                true
            } else if meta.uid() == *euid {
                (mode & 0o100) != 0
            } else if meta.gid() == *egid || supp_gids.contains(&meta.gid()) {
                (mode & 0o010) != 0
            } else {
                (mode & 0o001) != 0
            }
        }
        None => exec_bits != 0,
    }
}

fn os_which_in_path(program: &str, path_var: &std::ffi::OsStr) -> Option<String> {
    if program.is_empty()
        || program.contains('\0')
        || program.contains('/')
        || program.contains('\\')
        || program.contains(':')
    {
        return None;
    }
    let mut comps = Path::new(program).components();
    match (comps.next(), comps.next()) {
        (Some(Component::Normal(s)), None) if s == program => {}
        _ => return None,
    }
    #[cfg(unix)]
    let mut cached_creds: Option<Option<(u32, u32, Vec<u32>)>> = None;
    for dir in std::env::split_paths(path_var) {
        if !dir.is_absolute() {
            continue;
        }
        let cand = dir.join(program);
        #[cfg(unix)]
        let ok = is_path_executable(&cand, &mut cached_creds);
        #[cfg(not(unix))]
        let ok = fs::metadata(&cand).is_ok_and(|m| m.is_file());
        if ok {
            return Some(cand.to_string_lossy().into_owned());
        }
    }
    None
}

/// Checks whether `:stdin`, `:stdout`, or `:stderr` is attached to an
/// interactive terminal using Rust's safe `std::io::IsTerminal`.
pub fn is_stream_tty(stream: &str) -> Result<bool, String> {
    use std::io::IsTerminal;
    match stream {
        "stdin" => Ok(io::stdin().is_terminal()),
        "stdout" => Ok(io::stdout().is_terminal()),
        "stderr" => Ok(io::stderr().is_terminal()),
        other => Err(format!(
            "`Is-Tty` expects `:stdin`, `:stdout`, or `:stderr`, found `{}`",
            other
        )),
    }
}

/// Zeroizes a temporary byte buffer before dropping it.
#[inline(never)]
fn zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        *b = core::hint::black_box(0u8);
    }
    core::hint::black_box(&mut *buf);
    core::sync::atomic::compiler_fence(Ordering::SeqCst);
}

/// Zeroizes every byte across a `Vec<u8>`'s entire allocated capacity
/// (including any spare tail bytes) before clearing it without `unsafe`.
#[inline(never)]
fn zeroize_vec_full_capacity(buf: &mut Vec<u8>) {
    let cap = buf.capacity();
    if cap > 0 {
        buf.resize(cap, 0u8);
        zeroize_bytes(buf.as_mut_slice());
    }
    buf.clear();
}

/// Pushes a single secret byte onto `buf` without ever allowing `Vec::push` to
/// implicitly reallocate and drop an unzeroized backing buffer.
fn push_secret_byte_zeroizing(buf: &mut Vec<u8>, b: u8, max_cap: usize) {
    if buf.len() == buf.capacity() {
        let next_cap = buf
            .capacity()
            .max(64)
            .saturating_mul(2)
            .min(max_cap)
            .max(buf.len().saturating_add(1));
        let mut next = Vec::with_capacity(next_cap);
        next.extend_from_slice(buf.as_slice());
        zeroize_vec_full_capacity(buf);
        *buf = next;
    }
    buf.push(b);
}

/// Reads a single bounded password line byte-by-byte (1 byte per `read`) up to
/// `max_bytes`, trimming a trailing `\r` before `\n` (or EOF), returning
/// `Ok(None)` on immediate EOF, and draining any remaining bytes of an
/// oversized line up to `\n` (bounded) before returning `Err`.
#[cfg_attr(not(unix), allow(dead_code))]
fn read_password_bytes_from_reader<R: Read + ?Sized>(
    reader: &mut R,
    max_bytes: usize,
    effect_name: &str,
) -> Result<Option<Vec<u8>>, String> {
    const MAX_OVERSIZE_DRAIN: usize = 64 * 1024;
    let limit = clamp_safe_io_bytes(max_bytes);
    let max_cap = limit.saturating_add(1);
    let mut buf: Vec<u8> = Vec::with_capacity(limit.min(MAX_PASSWORD_BYTES).saturating_add(1));
    let mut byte = [0u8; 1];
    let mut saw_newline = false;
    let mut oversized = false;

    loop {
        match reader.read(&mut byte) {
            Ok(0) => break,
            Ok(_) => {
                if byte[0] == b'\n' {
                    saw_newline = true;
                    break;
                }
                // Allow at most one trailing `\r` past `limit` in case CRLF arrives.
                if buf.len() < limit || (buf.len() == limit && byte[0] == b'\r') {
                    push_secret_byte_zeroizing(&mut buf, byte[0], max_cap);
                } else {
                    oversized = true;
                    break;
                }
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => {
                zeroize_bytes(&mut byte);
                zeroize_vec_full_capacity(&mut buf);
                return Err(format!("{} IO error: {}", effect_name, err));
            }
        }
    }

    if oversized {
        zeroize_vec_full_capacity(&mut buf);
        // Drain the rest of the oversized canonical line so trailing password
        // bytes do not leak into subsequent stdin reads.
        for _ in 0..MAX_OVERSIZE_DRAIN {
            match reader.read(&mut byte) {
                Ok(0) => break,
                Ok(_) if byte[0] == b'\n' => break,
                Ok(_) => {}
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => break,
            }
        }
        zeroize_bytes(&mut byte);
        return Err(format!(
            "{} exceeded maximum limit of {} bytes",
            effect_name, limit
        ));
    }

    zeroize_bytes(&mut byte);

    if buf.is_empty() && !saw_newline {
        zeroize_vec_full_capacity(&mut buf);
        return Ok(None);
    }
    if let Some(last) = buf.last_mut() {
        if *last == b'\r' {
            *last = core::hint::black_box(0u8);
            buf.pop();
        }
    }
    if buf.len() > limit {
        zeroize_vec_full_capacity(&mut buf);
        return Err(format!(
            "{} exceeded maximum limit of {} bytes",
            effect_name, limit
        ));
    }
    Ok(Some(buf))
}

/// Reads a single bounded UTF-8 password line from `reader`, zeroizing its
/// temporary staging buffer across its full capacity on both `Ok` and `Err`
/// paths.
#[cfg_attr(not(unix), allow(dead_code))]
fn read_password_line_from_reader<R: Read + ?Sized>(
    reader: &mut R,
    max_bytes: usize,
) -> Result<Option<String>, String> {
    let Some(mut buf) = read_password_bytes_from_reader(reader, max_bytes, "Read-Password")? else {
        return Ok(None);
    };
    let result = match core::str::from_utf8(&buf) {
        Ok(text) => Ok(Some(String::from(text))),
        Err(_) => Err("Read-Password input was not valid UTF-8".to_string()),
    };
    zeroize_vec_full_capacity(&mut buf);
    result
}

/// Reads a single bounded raw password line from `reader` directly into a
/// zeroize-on-drop [`SecretBytes`](crate::common::SecretBytes) without any
/// intermediate `String` allocation, zeroizing the temporary staging buffer
/// across its full capacity on all exit paths.
#[cfg_attr(not(unix), allow(dead_code))]
fn read_password_secret_from_reader<R: Read + ?Sized>(
    reader: &mut R,
    max_bytes: usize,
) -> Result<Option<crate::common::SecretBytes>, String> {
    let Some(mut buf) =
        read_password_bytes_from_reader(reader, max_bytes, "Read-Password-Secret")?
    else {
        return Ok(None);
    };
    let secret = crate::common::SecretBytes::from_slice(&buf);
    zeroize_vec_full_capacity(&mut buf);
    Ok(Some(secret))
}

/// Resolves the POSIX `stty` executable from fixed standard system paths,
/// falling back to absolute-`PATH`-only [`os_which`] lookup.
pub(crate) fn resolve_stty_path() -> Result<PathBuf, String> {
    for fixed in [
        "/bin/stty",
        "/usr/bin/stty",
        "/run/current-system/sw/bin/stty",
    ] {
        let p = Path::new(fixed);
        if p.is_file() {
            return Ok(p.to_path_buf());
        }
    }
    os_which("stty")
        .map(PathBuf::from)
        .ok_or_else(|| "Unable to locate `stty` executable".to_string())
}

/// Invokes `stty` with a cleared environment and inherited stdin (the
/// controlling TTY), returning trimmed stdout on success.
pub(crate) fn run_stty(args: &[&str]) -> Result<String, String> {
    use std::process::{Command, Stdio};
    let stty_bin = resolve_stty_path()?;
    let out = Command::new(stty_bin)
        .args(args)
        .env_clear()
        .stdin(Stdio::inherit())
        .output()
        .map_err(|err| format!("Unable to invoke `stty`: {}", err))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("`stty {:?}` failed: {}", args, stderr.trim()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn with_echo_off_tty<T, F>(prompt: &str, effect_name: &str, read_fn: F) -> Result<T, String>
where
    F: FnOnce(&mut dyn Read) -> Result<T, String>,
{
    use std::io::IsTerminal;

    const MAX_PROMPT_BYTES: usize = 64 * 1024;
    if !io::stdin().is_terminal() {
        return Err(format!(
            "{} requires an interactive terminal (TTY)",
            effect_name
        ));
    }
    if prompt.len() > MAX_PROMPT_BYTES {
        return Err(format!(
            "{} prompt exceeds maximum length ({} bytes)",
            effect_name, MAX_PROMPT_BYTES
        ));
    }

    #[cfg(unix)]
    {
        struct SttyEchoGuard {
            saved: Option<String>,
        }
        impl Drop for SttyEchoGuard {
            fn drop(&mut self) {
                if let Some(saved) = self.saved.take() {
                    if run_stty(&[&saved]).is_err() {
                        let _ = run_stty(&["sane"]);
                    }
                }
            }
        }

        let saved = run_stty(&["-g"])?;
        let guard = SttyEchoGuard { saved: Some(saved) };
        run_stty(&["-echo"])?;

        {
            let mut err = io::stderr().lock();
            err.write_all(prompt.as_bytes())
                .and_then(|()| err.flush())
                .map_err(|e| format!("{} prompt write error: {}", effect_name, e))?;
        }

        // Duplicate fd 0 into an unbuffered `File` while holding `stdin().lock()`
        // for serialization so password bytes read 1 byte at a time via
        // `File::read` never enter `std::io::stdin()`'s unzeroized 8 KiB BufReader.
        let res = {
            use std::os::fd::AsFd;
            let _stdin_guard = io::stdin().lock();
            match io::stdin().as_fd().try_clone_to_owned() {
                Ok(owned_fd) => {
                    let mut raw_stdin_file = fs::File::from(owned_fd);
                    read_fn(&mut raw_stdin_file)
                }
                Err(err) => Err(format!(
                    "{} unable to duplicate stdin descriptor: {}",
                    effect_name, err
                )),
            }
        };

        {
            let mut err = io::stderr().lock();
            let _ = err.write_all(b"\n").and_then(|()| err.flush());
        }

        drop(guard);
        res
    }

    #[cfg(not(unix))]
    {
        let _ = read_fn;
        Err(format!(
            "{} requires a Unix interactive terminal or a custom Host password handler",
            effect_name
        ))
    }
}

/// Reads a single password line from an interactive terminal with echo
/// disabled, writing `prompt` to stderr and unconditionally restoring saved
/// `stty` settings via an RAII drop guard. Fails closed when stdin is not a
/// TTY so piped or redirected input never silently echoes or misreads.
pub fn read_password_tty(prompt: &str, max_bytes: usize) -> Result<Option<String>, String> {
    with_echo_off_tty(prompt, "Read-Password", |stdin| {
        read_password_line_from_reader(stdin, max_bytes)
    })
}

/// Reads a single raw password line from an interactive terminal with echo
/// disabled directly into a zeroize-on-drop
/// [`SecretBytes`](crate::common::SecretBytes) buffer without allocating a
/// `String`. Fails closed when stdin is not a TTY.
pub fn read_password_secret_tty(
    prompt: &str,
    max_bytes: usize,
) -> Result<Option<crate::common::SecretBytes>, String> {
    with_echo_off_tty(prompt, "Read-Password-Secret", |stdin| {
        read_password_secret_from_reader(stdin, max_bytes)
    })
}

/// Atomically creates a `0o700` temporary directory under `base_dir` (verifying
/// `pinned_base` `(dev, ino)` against root swaps) using 128-bit OS CSPRNG hex
/// suffixes, applying `0o700` via `O_NOFOLLOW` fd `fchmod` on Unix, and
/// returning both its path and a jailed read-write [`JailedDirCap`] handle.
pub(crate) fn create_mktemp_dir_pinned(
    base_dir: &Path,
    pinned_base: Option<(u64, u64)>,
    prefix: &str,
    max_read_bytes: usize,
    max_write_bytes: usize,
    host_counter: Arc<AtomicUsize>,
) -> Result<MktempDirResult, String> {
    if prefix.is_empty()
        || prefix.len() > 32
        || !prefix
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(
            "Invalid mktemp-dir prefix: must be 1..=32 ASCII `[A-Za-z0-9_-]` characters"
                .to_string(),
        );
    }
    let canonical_base = verify_jailed_root_pinned(base_dir, pinned_base)?;

    for _ in 0..MAX_MKTEMP_ATTEMPTS {
        let suffix = random_hex_suffix(16)?;
        let candidate = canonical_base.join(format!("{}-{}", prefix, suffix));
        let builder = {
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                let mut b = fs::DirBuilder::new();
                b.mode(0o700);
                b
            }
            #[cfg(not(unix))]
            {
                fs::DirBuilder::new()
            }
        };
        match builder.create(&candidate) {
            Ok(()) => {
                // Explicitly enforce `0o700` regardless of ambient process umask
                // using `O_NOFOLLOW` fd-level `fchmod` (`File::set_permissions`).
                #[cfg(unix)]
                {
                    use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
                    let lmeta = fs::symlink_metadata(&candidate)
                        .map_err(|err| format!("Unable to inspect temp dir: {}", err))?;
                    if lmeta.file_type().is_symlink() || !lmeta.file_type().is_dir() {
                        return Err(
                            "Access denied: created temp dir was replaced concurrently".to_string()
                        );
                    }
                    let (dir_dev, dir_ino) = (lmeta.dev(), lmeta.ino());
                    let dir_fd = OpenOptions::new()
                        .read(true)
                        .custom_flags(platform_o_nofollow() | platform_o_nonblock())
                        .open(&candidate)
                        .map_err(|err| {
                            cleanup_owned_dir(&candidate, dir_dev, dir_ino);
                            format!("Unable to open temp dir for fchmod: {}", err)
                        })?;
                    let fd_meta = dir_fd.metadata().map_err(|err| {
                        cleanup_owned_dir(&candidate, dir_dev, dir_ino);
                        format!("Unable to inspect opened temp dir: {}", err)
                    })?;
                    if !fd_meta.is_dir()
                        || fd_meta.dev() != dir_dev
                        || fd_meta.ino() != dir_ino
                    {
                        cleanup_owned_dir(&candidate, dir_dev, dir_ino);
                        return Err(
                            "Access denied: created temp dir identity changed concurrently"
                                .to_string(),
                        );
                    }
                    dir_fd
                        .set_permissions(fs::Permissions::from_mode(0o700))
                        .map_err(|err| {
                            cleanup_owned_dir(&candidate, dir_dev, dir_ino);
                            format!("Unable to set 0700 mode on temp dir: {}", err)
                        })?;
                }
                let path_str = candidate.to_string_lossy().into_owned();
                let cap = JailedDirCap::read_write_temp(
                    candidate,
                    max_read_bytes,
                    max_write_bytes,
                    canonical_base,
                    pinned_base,
                    host_counter,
                );
                return Ok(MktempDirResult {
                    path: path_str,
                    dir: UserDataHandle::new(cap),
                });
            }
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(err) => {
                return Err(format!(
                    "Unable to create temporary directory under '{}': {}",
                    canonical_base.display(),
                    err
                ));
            }
        }
    }
    Err("Exhausted collision retries creating temporary directory".to_string())
}

/// Reads `count` cryptographically secure random bytes from the OS kernel
/// CSPRNG (`/dev/urandom` on Unix, verified via `symlink_metadata` to be a
/// genuine character device opened with `O_NOFOLLOW`), strictly bounded by
/// [`MAX_CSPRNG_BYTES`].
pub fn read_os_csprng_bytes(count: i64) -> Result<Bytes, String> {
    if count < 0 {
        return Err("Csprng-Bytes count must be non-negative".to_string());
    }
    if count > MAX_CSPRNG_BYTES as i64 {
        return Err(format!(
            "Csprng-Bytes count {} exceeds maximum per-call limit ({})",
            count, MAX_CSPRNG_BYTES
        ));
    }
    let n = usize::try_from(count).map_err(|_| {
        format!(
            "Csprng-Bytes count {} exceeds maximum per-call limit ({})",
            count, MAX_CSPRNG_BYTES
        )
    })?;
    if n == 0 {
        return Ok(Bytes(Vec::new()));
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
        let dev = Path::new("/dev/urandom");
        let meta = fs::symlink_metadata(dev)
            .map_err(|err| format!("Unable to inspect /dev/urandom: {}", err))?;
        if meta.file_type().is_symlink() || !meta.file_type().is_char_device() {
            return Err("Refusing to read CSPRNG: /dev/urandom is not a character device".to_string());
        }
        let mut f = OpenOptions::new()
            .read(true)
            .custom_flags(platform_o_nofollow())
            .open(dev)
            .map_err(|err| format!("Unable to open /dev/urandom: {}", err))?;
        let post_meta = f
            .metadata()
            .map_err(|err| format!("Unable to inspect opened /dev/urandom: {}", err))?;
        if !post_meta.file_type().is_char_device() {
            return Err("Refusing to read CSPRNG: opened /dev/urandom is not a character device".to_string());
        }
        let mut buf = vec![0u8; n];
        f.read_exact(&mut buf)
            .map_err(|err| format!("Unable to read from /dev/urandom: {}", err))?;
        Ok(Bytes(buf))
    }

    #[cfg(not(unix))]
    {
        Err("OS CSPRNG device is unavailable on this platform without a custom host handler".to_string())
    }
}

fn random_hex_suffix(num_bytes: usize) -> Result<String, String> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let raw = read_os_csprng_bytes(num_bytes as i64)?;
    let mut out = String::with_capacity(num_bytes * 2);
    for &b in raw.0.iter() {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    Ok(out)
}

/// Parses a non-negative decimal UID string without allowing signs or overflow.
#[cfg_attr(not(all(unix, not(target_os = "linux"))), allow(dead_code))]
fn parse_nonneg_uid(token: &str) -> Option<i64> {
    if token.is_empty() || !token.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    token.parse::<i64>().ok().filter(|&v| v >= 0)
}

/// Extracts the verified per-PID JSON object from FreeBSD
/// `/usr/bin/procstat --libxo=json -s <pid>` output.
#[cfg_attr(not(target_os = "freebsd"), allow(dead_code))]
fn extract_procstat_json_entry(
    root: &crate::json::JsonValue,
    expected_pid: u32,
) -> Option<&crate::json::JsonValue> {
    let procstat = root.get("procstat")?;
    let container = procstat.get("cred").or_else(|| procstat.get("security"))?;
    let pid_key = expected_pid.to_string();
    let entry = container.get(&pid_key)?;
    if let Some(pid_val) = entry.get("process_id") {
        if *pid_val != crate::json::JsonValue::Int(i64::from(expected_pid)) {
            return None;
        }
    }
    Some(entry)
}

/// Parses FreeBSD `/usr/bin/procstat --libxo=json -s <pid>` output using our
/// strict RFC 8259 JSON parser (immune to `COMM` whitespace/digit injection and
/// duplicate-key smuggling) into `[ruid, euid, svuid, euid]`.
#[cfg_attr(not(target_os = "freebsd"), allow(dead_code))]
fn parse_procstat_json_uids(text: &str, expected_pid: u32) -> Option<[i64; 4]> {
    let root = crate::json::parse_strict(text).ok()?;
    let entry = extract_procstat_json_entry(&root, expected_pid)?;
    let extract_uid = |field: &str| -> Option<i64> {
        match entry.get(field)? {
            crate::json::JsonValue::Int(v) if *v >= 0 => Some(*v),
            _ => None,
        }
    };
    let ruid = extract_uid("ruid")?;
    let euid = extract_uid("euid")?;
    let svuid = extract_uid("svuid")?;
    Some([ruid, euid, svuid, euid])
}

/// Parses FreeBSD `/usr/bin/procstat --libxo=json -s <pid>` output using our
/// strict RFC 8259 JSON parser, extracting `"umask"` as strictly `1..=4` ASCII
/// octal digits in `0..=0o777` (rejecting `"-"`, empty, non-octal, or
/// out-of-range values).
#[cfg_attr(not(target_os = "freebsd"), allow(dead_code))]
fn parse_procstat_json_umask(text: &str, expected_pid: u32) -> Option<i64> {
    let root = crate::json::parse_strict(text).ok()?;
    let entry = extract_procstat_json_entry(&root, expected_pid)?;
    let raw = entry.get("umask")?.as_str()?;
    if raw.is_empty()
        || raw.len() > 4
        || !raw.bytes().all(|b| (b'0'..=b'7').contains(&b))
    {
        return None;
    }
    let val = i64::from_str_radix(raw, 8).ok()?;
    if (0..=0o777).contains(&val) {
        Some(val)
    } else {
        None
    }
}

/// Parses shell-free `/bin/ps -o ruid= -o uid= -p <pid>` (or two non-negative
/// numeric columns) into [`OsUidInfo`], rejecting multi-line, malformed,
/// negative, or extra tokens.
#[cfg_attr(not(all(unix, not(target_os = "linux"))), allow(dead_code))]
fn parse_ps_ruid_euid(text: &str) -> Option<OsUidInfo> {
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    let line = lines.next()?;
    if lines.next().is_some() {
        return None;
    }
    let mut parts = line.split_whitespace();
    let uid = parse_nonneg_uid(parts.next()?)?;
    let euid = parse_nonneg_uid(parts.next()?)?;
    if parts.next().is_some() {
        return None;
    }
    Some(OsUidInfo {
        uid,
        euid,
        svuid: None,
        fsuid: None,
    })
}

/// Parses shell-free `/bin/ps -o ruid= -o uid= -o svuid= -p <pid>` output into
/// `[ruid, euid, svuid, euid]`, rejecting multi-line, malformed, negative, or
/// extra tokens.
#[cfg_attr(not(all(unix, not(target_os = "linux"))), allow(dead_code))]
fn parse_ps_uids(text: &str) -> Option<[i64; 4]> {
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    let line = lines.next()?;
    if lines.next().is_some() {
        return None;
    }
    let mut parts = line.split_whitespace();
    let ruid = parse_nonneg_uid(parts.next()?)?;
    let euid = parse_nonneg_uid(parts.next()?)?;
    let svuid = parse_nonneg_uid(parts.next()?)?;
    if parts.next().is_some() {
        return None;
    }
    Some([ruid, euid, svuid, euid])
}

/// Queries all four Linux process UIDs `[real, effective, saved-set-UID,
/// filesystem-UID]` via `/proc/self/status`, or `[real, effective,
/// saved-set-UID, effective]` on non-Linux Unix via shell-free
/// `ps -o ruid= -o uid= -o svuid= -p <pid>` (with FreeBSD `--libxo=json`
/// `procstat -s` as secondary fallback), failing closed whenever all three UID
/// slots cannot be inspected so `--forbid-root` never synthesizes `svuid` or
/// misses a root privilege slot.
pub fn current_os_all_uids() -> Result<[i64; 4], String> {
    #[cfg(target_os = "linux")]
    {
        let status = fs::read_to_string("/proc/self/status")
            .map_err(|err| format!("Unable to read /proc/self/status: {}", err))?;
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("Uid:") {
                let mut parts = rest.split_whitespace();
                let mut vals = [0i64; 4];
                for slot in &mut vals {
                    *slot = parts
                        .next()
                        .and_then(|s| s.parse::<i64>().ok())
                        .ok_or_else(|| "Malformed 4-field Uid line in /proc/self/status".to_string())?;
                }
                return Ok(vals);
            }
        }
        Err("Missing Uid entry in /proc/self/status".to_string())
    }

    #[cfg(all(unix, not(target_os = "linux")))]
    {
        use std::process::Command;
        use std::time::Duration;

        let pid = std::process::id();
        let pid_str = pid.to_string();

        // Query `ps` FIRST on all non-Linux Unix targets (macOS, FreeBSD,
        // OpenBSD, NetBSD, DragonFly): `-o ruid= -o uid= -o svuid=` omits
        // `COMM` entirely (immune to executable basename whitespace injection)
        // and uses three separate `-o` arguments (strict POSIX / macOS treats
        // `ruid=,uid=,svuid=` as a single custom header for `ruid`).
        for ps_bin in ["/bin/ps", "/usr/bin/ps"] {
            if Path::new(ps_bin).is_file() {
                let mut cmd = Command::new(ps_bin);
                cmd.args(["-o", "ruid=", "-o", "uid=", "-o", "svuid=", "-p", &pid_str])
                    .env_clear();
                if let Ok(out) = crate::kernel::run_command_bounded_with_timeout(
                    &mut cmd,
                    "ps uids",
                    4096,
                    Some(Duration::from_secs(2)),
                ) {
                    if let Some(uids) = parse_ps_uids(&out) {
                        return Ok(uids);
                    }
                }
            }
        }

        // Secondary FreeBSD fallback when `ps` is absent or fails: parse
        // structured JSON from `procstat --libxo=json -s <pid>` via strict
        // RFC 8259 JSON decoding (never whitespace-splitting over `COMM`).
        #[cfg(target_os = "freebsd")]
        {
            if Path::new("/usr/bin/procstat").is_file() {
                let mut cmd = Command::new("/usr/bin/procstat");
                cmd.args(["--libxo=json", "-s", &pid_str]).env_clear();
                if let Ok(out) = crate::kernel::run_command_bounded_with_timeout(
                    &mut cmd,
                    "procstat --libxo=json -s",
                    16_384,
                    Some(Duration::from_secs(2)),
                ) {
                    if let Some(uids) = parse_procstat_json_uids(&out, pid) {
                        return Ok(uids);
                    }
                }
            }
        }

        // Fail closed: never synthesize `svuid = euid` from `current_os_uid()`.
        Err("Unable to inspect real, effective, and saved UIDs via ps".to_string())
    }

    #[cfg(not(unix))]
    {
        Err("Os-Uid is only available on Unix platforms".to_string())
    }
}

/// Converts a non-Linux 4-slot `[uid, euid, svuid, _]` tuple returned by
/// [`current_os_all_uids`] into an [`OsUidInfo`], dropping the 4th slot and
/// always setting `fsuid: None` because filesystem UID (`fsuid`) is a
/// Linux-only kernel concept (never fabricated as `Some(euid)` on BSD/macOS).
#[cfg_attr(not(all(unix, not(target_os = "linux"))), allow(dead_code))]
fn non_linux_uid_info_from_all_uids([uid, euid, svuid, _]: [i64; 4]) -> OsUidInfo {
    OsUidInfo {
        uid,
        euid,
        svuid: Some(svuid),
        fsuid: None,
    }
}

/// Queries the current process real, effective, and optional saved-set /
/// Linux-only filesystem user IDs (`uid`, `euid`, `svuid`, `fsuid`), reading
/// `/proc/self/status` fork-free on Linux and invoking shell-free `ps` / `id`
/// on non-Linux Unix without ever spoofing `uid == euid`.
///
/// `fsuid` is Linux-only: `Some` on Linux (from `/proc/self/status`) and
/// always `None` on non-Linux Unix such as BSD and macOS.
pub fn current_os_uid() -> Result<OsUidInfo, String> {
    #[cfg(target_os = "linux")]
    {
        let status = fs::read_to_string("/proc/self/status")
            .map_err(|err| format!("Unable to read /proc/self/status: {}", err))?;
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("Uid:") {
                let mut parts = rest.split_whitespace();
                let real = parts
                    .next()
                    .and_then(|s| s.parse::<i64>().ok())
                    .ok_or_else(|| "Malformed Uid line in /proc/self/status".to_string())?;
                let eff = parts
                    .next()
                    .and_then(|s| s.parse::<i64>().ok())
                    .ok_or_else(|| "Malformed effective Uid in /proc/self/status".to_string())?;
                let saved = parts.next().and_then(|s| s.parse::<i64>().ok());
                let fs_uid = parts.next().and_then(|s| s.parse::<i64>().ok());
                return Ok(OsUidInfo {
                    uid: real,
                    euid: eff,
                    svuid: saved,
                    fsuid: fs_uid,
                });
            }
        }
        Err("Missing Uid entry in /proc/self/status".to_string())
    }

    #[cfg(all(unix, not(target_os = "linux")))]
    {
        use std::process::Command;
        use std::time::Duration;

        if let Ok(uids) = current_os_all_uids() {
            return Ok(non_linux_uid_info_from_all_uids(uids));
        }

        // Prefer a single shell-free `ps -o ruid= -o uid= -p <pid>` invocation
        // to avoid double-forking `id`, falling back cleanly to `id -ru` + `id -u`.
        let pid_str = std::process::id().to_string();
        for ps_bin in ["/bin/ps", "/usr/bin/ps"] {
            if Path::new(ps_bin).is_file() {
                let mut cmd = Command::new(ps_bin);
                cmd.args(["-o", "ruid=", "-o", "uid=", "-p", &pid_str])
                    .env_clear();
                if let Ok(out) = crate::kernel::run_command_bounded_with_timeout(
                    &mut cmd,
                    "ps ruid uid",
                    256,
                    Some(Duration::from_secs(2)),
                ) {
                    if let Some(info) = parse_ps_ruid_euid(&out) {
                        return Ok(info);
                    }
                }
            }
        }

        // Shell-free direct execve fallback on BSD/macOS (never uses
        // `fs::metadata("/proc/self")`, which only exposes a single UID slot
        // and spoofs `uid == euid` on FreeBSD linprocfs).
        let id_bin = ["/usr/bin/id", "/bin/id"]
            .into_iter()
            .find(|p| Path::new(p).is_file())
            .unwrap_or("/usr/bin/id");
        let parse_id = |flag: &str| -> Result<i64, String> {
            let mut cmd = Command::new(id_bin);
            cmd.arg(flag).env_clear();
            let out = crate::kernel::run_command_bounded_with_timeout(
                &mut cmd,
                &format!("{} {}", id_bin, flag),
                256,
                Some(Duration::from_secs(2)),
            )?;
            parse_nonneg_uid(out.trim())
                .ok_or_else(|| format!("Malformed numeric output from {} {}", id_bin, flag))
        };
        let real = parse_id("-ru")?;
        let eff = parse_id("-u")?;
        Ok(OsUidInfo {
            uid: real,
            euid: eff,
            svuid: None,
            fsuid: None,
        })
    }

    #[cfg(not(unix))]
    {
        Err("Os-Uid is only available on Unix platforms".to_string())
    }
}

/// Queries the current process `umask` value (octal bits, e.g. `0o022`) without
/// mutating global process state or invoking `unsafe`.
///
/// On Linux this reads `/proc/self/status` fork-free. On FreeBSD this queries
/// `/usr/bin/procstat --libxo=json -s <pid>` via strict JSON decoding. On other
/// hosts where `umask(2)` is `unsafe` and mutates process-wide state, embedders
/// can install a custom handler via [`crate::Host::with_os_umask`].
pub fn current_os_umask() -> Result<i64, String> {
    #[cfg(target_os = "linux")]
    {
        let status = fs::read_to_string("/proc/self/status")
            .map_err(|err| format!("Unable to read /proc/self/status: {}", err))?;
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("Umask:") {
                let trimmed = rest.trim();
                let val = i64::from_str_radix(trimmed, 8)
                    .map_err(|_| format!("Malformed Umask value '{}' in /proc/self/status", trimmed))?;
                return Ok(val);
            }
        }
        Err("Missing Umask entry in /proc/self/status".to_string())
    }

    #[cfg(target_os = "freebsd")]
    {
        use std::process::Command;
        use std::time::Duration;

        if Path::new("/usr/bin/procstat").is_file() {
            let pid = std::process::id();
            let pid_str = pid.to_string();
            let mut cmd = Command::new("/usr/bin/procstat");
            cmd.args(["--libxo=json", "-s", &pid_str]).env_clear();
            if let Ok(out) = crate::kernel::run_command_bounded_with_timeout(
                &mut cmd,
                "procstat --libxo=json -s",
                16_384,
                Some(Duration::from_secs(2)),
            ) {
                if let Some(val) = parse_procstat_json_umask(&out, pid) {
                    return Ok(val);
                }
            }
        }
        Err(
            "Unable to inspect process umask via /usr/bin/procstat on FreeBSD; install Host::with_os_umask if unavailable"
                .to_string(),
        )
    }

    #[cfg(not(any(target_os = "linux", target_os = "freebsd")))]
    {
        Err("Os-Umask requires Linux /proc/self/status, FreeBSD procstat, or a host-provided handler via Host::with_os_umask on this OS".to_string())
    }
}

/// Extracts a [`JailedDirCap`] from a script-supplied [`UserDataHandle`]
/// without checking revocation status (used by `Dir-Remove-Temp`).
pub(crate) fn downcast_dir_cap_raw(handle: &UserDataHandle) -> Result<&JailedDirCap, String> {
    handle
        .downcast_ref::<JailedDirCap>()
        .ok_or_else(|| "Invalid directory capability handle (expected Dir-Cap)".to_string())
}

/// Extracts an active (non-revoked) [`JailedDirCap`] from a script-supplied
/// [`UserDataHandle`].
pub(crate) fn downcast_dir_cap(handle: &UserDataHandle) -> Result<&JailedDirCap, String> {
    let cap = downcast_dir_cap_raw(handle)?;
    verify_cap_active(cap)?;
    Ok(cap)
}

/// Resolves a capability-bearing `(Dir-Cap, rel)` working directory strictly
/// inside an active (non-revoked), root-pinned [`JailedDirCap`], verifying
/// that the target is a non-symlink directory and returning its canonical path.
pub(crate) fn resolve_dir_cap_cwd(
    handle: &UserDataHandle,
    rel: &str,
) -> Result<PathBuf, String> {
    let cap = downcast_dir_cap(handle)?;
    let (canonical_root, target, _) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, true)?;
    let meta = fs::symlink_metadata(&target)
        .map_err(|err| format!("Unable to inspect Cwd-Dir '{}': {}", rel, err))?;
    if meta.file_type().is_symlink() {
        return Err(format!("Access denied: Cwd-Dir '{}' is a symlink", rel));
    }
    if !meta.file_type().is_dir() {
        return Err(format!("Access denied: Cwd-Dir '{}' is not a directory", rel));
    }
    let canonical_target = fs::canonicalize(&target)
        .map_err(|err| format!("Unable to canonicalize Cwd-Dir '{}': {}", rel, err))?;
    if !canonical_target.starts_with(&canonical_root) {
        return Err(format!(
            "Access denied: Cwd-Dir '{}' escapes directory capability root",
            rel
        ));
    }
    let recheck_root = verify_jailed_root_pinned(&cap.root, cap.root_dev_ino)?;
    if recheck_root != canonical_root {
        return Err(
            "Access denied: directory capability root changed concurrently".to_string(),
        );
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let post_meta = fs::symlink_metadata(&canonical_target)
            .map_err(|err| format!("Unable to verify Cwd-Dir '{}': {}", rel, err))?;
        if post_meta.file_type().is_symlink()
            || !post_meta.file_type().is_dir()
            || post_meta.dev() != meta.dev()
            || post_meta.ino() != meta.ino()
        {
            return Err(format!(
                "Access denied: Cwd-Dir '{}' changed concurrently",
                rel
            ));
        }
    }
    Ok(canonical_target)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn o_nofollow_rejects_symlinks_without_following() {
        use std::os::unix::fs::{symlink, OpenOptionsExt};

        let base = std::env::temp_dir().join(format!("kk_onofollow_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let real = base.join("real.txt");
        let link = base.join("link.txt");
        fs::write(&real, b"secret").unwrap();
        symlink(&real, &link).unwrap();

        let err = OpenOptions::new()
            .read(true)
            .custom_flags(platform_o_nofollow() | platform_o_nonblock())
            .open(&link)
            .expect_err("O_NOFOLLOW must reject symlink at kernel level");
        assert!(
            err.raw_os_error().is_some(),
            "expected OS ELOOP error, got: {}",
            err
        );

        let st = lstat_jailed(&base, "link.txt").unwrap();
        assert_eq!(st.kind, FsEntryKind::Symlink);

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn current_uid_umask_and_csprng_work_without_forks() {
        let u = current_os_uid().unwrap();
        assert!(u.uid >= 0 && u.euid >= 0);
        assert!(u.svuid.is_some_and(|v| v >= 0));
        assert!(u.fsuid.is_some_and(|v| v >= 0));
        let um = current_os_umask().unwrap();
        assert!((0..=0o777).contains(&um));
        let b1 = read_os_csprng_bytes(16).unwrap();
        let b2 = read_os_csprng_bytes(16).unwrap();
        assert_eq!(b1.0.len(), 16);
        assert_eq!(b2.0.len(), 16);
        assert_ne!(b1, b2);
    }

    #[cfg(unix)]
    #[test]
    fn jailed_write_modes_and_fd_fchmod_reject_special_bits_and_symlinks() {
        use std::os::unix::fs::symlink;

        let base = std::env::temp_dir().join(format!("kk_write_mode_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let cap = JailedDirCap::read_write(base.clone(), 65_536, 65_536);

        write_jailed_bytes(&cap, "default.bin", b"a", None).unwrap();
        assert_eq!(lstat_jailed(&base, "default.bin").unwrap().mode, 0o600);

        write_jailed_bytes(&cap, "config.nix", b"{}", Some(0o644)).unwrap();
        assert_eq!(lstat_jailed(&base, "config.nix").unwrap().mode, 0o644);

        write_jailed_bytes(&cap, "script.sh", b"echo ok\n", Some(0o755)).unwrap();
        assert_eq!(lstat_jailed(&base, "script.sh").unwrap().mode, 0o755);

        // Setuid, setgid, sticky, and negative modes must all be rejected.
        for bad in [-1, 0o1755, 0o2755, 0o4755, 0o7777] {
            assert!(write_jailed_bytes(&cap, "bad.bin", b"x", Some(bad)).is_err());
            assert!(chmod_jailed(&cap, "config.nix", bad).is_err());
            assert!(mkdir_jailed(&cap, "baddir", bad).is_err());
        }

        // fd-level fchmod works on both regular files and directories, rejects symlinks.
        mkdir_jailed(&cap, "sub", 0o700).unwrap();
        chmod_jailed(&cap, "sub", 0o750).unwrap();
        assert_eq!(lstat_jailed(&base, "sub").unwrap().mode, 0o750);
        chmod_jailed(&cap, "config.nix", 0o640).unwrap();
        assert_eq!(lstat_jailed(&base, "config.nix").unwrap().mode, 0o640);

        symlink(base.join("config.nix"), base.join("sym.nix")).unwrap();
        assert!(chmod_jailed(&cap, "sym.nix", 0o644).is_err());
        assert!(write_jailed_bytes(&cap, "sym.nix", b"clobber", Some(0o644)).is_err());

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn wave12b_jailed_root_pin_fail_closed_chmod_000_mkdir_300_100_and_sync_write() {
        let base = std::env::temp_dir().join(format!("kk_w12b_jail_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();

        // 1. `verify_jailed_root_pinned` must fail closed on Unix when `pinned_dev_ino` is `None`.
        let unpinned = verify_jailed_root_pinned(&base, None)
            .expect_err("unpinned sandbox root must fail closed on Unix");
        assert!(
            unpinned.contains("Unable to verify sandbox root directory identity"),
            "unexpected error: {}",
            unpinned
        );

        let cap = JailedDirCap::read_write(base.clone(), 65_536, 65_536);

        // 2. Per-cap CSPRNG generates unique 24-hex suffixes without touching `/dev/urandom` per write.
        let s1 = cap.next_temp_suffix();
        let s2 = cap.next_temp_suffix();
        assert_eq!(s1.len(), 24);
        assert_eq!(s2.len(), 24);
        assert_ne!(s1, s2);

        // 3. `write_jailed_bytes_sync` with `sync = true` commits durably with requested mode.
        write_jailed_bytes_sync(&cap, "durable.txt", b"checksum-ok", Some(0o640), true).unwrap();
        assert_eq!(fs::read(base.join("durable.txt")).unwrap(), b"checksum-ok");
        assert_eq!(lstat_jailed(&base, "durable.txt").unwrap().mode, 0o640);

        // 4. `chmod_jailed` succeeds to/from non-readable modes (`0o000`, `0o200`) and
        //    `mkdir_jailed` succeeds on non-readable directory modes (`0o300`, `0o100`)
        //    without deleting the newly created directory.
        chmod_jailed(&cap, "durable.txt", 0o000).unwrap();
        assert_eq!(lstat_jailed(&base, "durable.txt").unwrap().mode, 0o000);
        chmod_jailed(&cap, "durable.txt", 0o200).unwrap();
        assert_eq!(lstat_jailed(&base, "durable.txt").unwrap().mode, 0o200);
        chmod_jailed(&cap, "durable.txt", 0o640).unwrap();
        assert_eq!(lstat_jailed(&base, "durable.txt").unwrap().mode, 0o640);

        mkdir_jailed(&cap, "dir300", 0o300).unwrap();
        assert_eq!(lstat_jailed(&base, "dir300").unwrap().kind, FsEntryKind::Dir);
        assert_eq!(lstat_jailed(&base, "dir300").unwrap().mode, 0o300);

        mkdir_jailed(&cap, "dir100", 0o100).unwrap();
        assert_eq!(lstat_jailed(&base, "dir100").unwrap().kind, FsEntryKind::Dir);
        assert_eq!(lstat_jailed(&base, "dir100").unwrap().mode, 0o100);

        // Restore modes so temp dir cleanup succeeds even for non-root users.
        chmod_jailed(&cap, "dir300", 0o700).unwrap();
        chmod_jailed(&cap, "dir100", 0o700).unwrap();
        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn wave12b_os_which_skips_empty_and_relative_path_entries() {
        use std::os::unix::fs::PermissionsExt;

        let base = std::env::temp_dir().join(format!("kk_w12b_which_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let abs_dir = base.join("abs_bin");
        fs::create_dir_all(&abs_dir).unwrap();
        let tool = abs_dir.join("kk-test-tool");
        fs::write(&tool, b"#!/bin/sh\n").unwrap();
        fs::set_permissions(&tool, fs::Permissions::from_mode(0o755)).unwrap();

        // Empty and relative PATH entries must be ignored.
        let rel_only = std::ffi::OsString::from(":.:./bin:relative/dir");
        assert_eq!(os_which_in_path("kk-test-tool", &rel_only), None);

        // Mixed PATH resolves strictly from the absolute directory.
        let mixed = std::env::join_paths([
            Path::new(""),
            Path::new("."),
            Path::new("./rel"),
            abs_dir.as_path(),
        ])
        .unwrap();
        assert_eq!(
            os_which_in_path("kk-test-tool", &mixed),
            Some(tool.to_string_lossy().into_owned())
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn wave12b_bsd_macos_uid_parsers_preserve_distinct_uid_euid_svuid() {
        // `ps -o ruid= -o uid= -o svuid= -p <pid>` format (omits `COMM` completely).
        assert_eq!(parse_ps_uids("1000 1000 1000\n"), Some([1000, 1000, 1000, 1000]));
        assert_eq!(parse_ps_uids("  1000   1000   0  "), Some([1000, 1000, 0, 1000]));
        assert_eq!(parse_ps_uids("0 1000 1000"), Some([0, 1000, 1000, 1000]));
        assert_eq!(parse_ps_uids("1000 0 1000"), Some([1000, 0, 1000, 0]));
        assert_eq!(parse_ps_uids("0 0 0\n"), Some([0, 0, 0, 0]));
        assert_eq!(parse_ps_uids(""), None);
        assert_eq!(parse_ps_uids("-1 1000 1000"), None);
        assert_eq!(parse_ps_uids("+1000 1000 1000"), None);
        assert_eq!(parse_ps_uids("1000 1000"), None);
        assert_eq!(parse_ps_uids("1000 1000 1000 1000"), None);
        assert_eq!(parse_ps_uids("1000 1000 1000\n0 0 0\n"), None);
        assert_eq!(parse_ps_uids("1000\n1000\n0"), None);
        assert_eq!(parse_ps_uids("RUID UID SVUID"), None);
        assert_eq!(parse_ps_uids("a 1 1"), None);
        assert_eq!(parse_ps_uids("1000 1000 0x0"), None);

        // FreeBSD `procstat --libxo=json -s <pid>` secondary fallback:
        // executable/symlink basename `"a 1 1 1"` with spaces & digits MUST NOT
        // shift columns or hide root UIDs `euid=0, ruid=0, svuid=0`.
        let injected_comm_json = r#"{
            "procstat": {
                "cred": {
                    "1234": {
                        "process_id": 1234,
                        "command": "a 1 1 1",
                        "euid": 0,
                        "ruid": 0,
                        "svuid": 0,
                        "egid": 0,
                        "rgid": 0,
                        "svgid": 0
                    }
                }
            }
        }"#;
        assert_eq!(
            parse_procstat_json_uids(injected_comm_json, 1234),
            Some([0, 0, 0, 0])
        );

        // JSON-escaped quotes inside `command` cannot spoof UID fields either.
        let quote_smuggle_json = r#"{
            "procstat": {
                "security": {
                    "1234": {
                        "process_id": 1234,
                        "command": "\", \"euid\": 1000, \"ruid\": 1000, \"svuid\": 1000",
                        "euid": 0,
                        "ruid": 0,
                        "svuid": 0
                    }
                }
            }
        }"#;
        assert_eq!(
            parse_procstat_json_uids(quote_smuggle_json, 1234),
            Some([0, 0, 0, 0])
        );

        // Distinct non-root ruid/euid with root svuid = 0 is preserved accurately.
        let saved_root_json = r#"{
            "procstat": {
                "cred": {
                    "5678": {
                        "process_id": 5678,
                        "command": "kk",
                        "euid": 1000,
                        "ruid": 1000,
                        "svuid": 0
                    }
                }
            }
        }"#;
        assert_eq!(
            parse_procstat_json_uids(saved_root_json, 5678),
            Some([1000, 1000, 0, 1000])
        );

        // Mismatched PID, missing `svuid`, negative UID, string UID, or duplicate keys fail closed.
        assert_eq!(parse_procstat_json_uids(saved_root_json, 9999), None);
        assert_eq!(
            parse_procstat_json_uids(
                r#"{"procstat":{"cred":{"1":{"process_id":1,"euid":1000,"ruid":1000}}}}"#,
                1
            ),
            None
        );
        assert_eq!(
            parse_procstat_json_uids(
                r#"{"procstat":{"cred":{"1":{"process_id":1,"euid":1000,"ruid":-1,"svuid":1000}}}}"#,
                1
            ),
            None
        );
        assert_eq!(
            parse_procstat_json_uids(
                r#"{"procstat":{"cred":{"1":{"process_id":1,"euid":"1000","ruid":1000,"svuid":1000}}}}"#,
                1
            ),
            None
        );
        assert_eq!(
            parse_procstat_json_uids(
                r#"{"procstat":{"cred":{"1":{"process_id":1,"euid":0,"euid":1000,"ruid":1000,"svuid":1000}}}}"#,
                1
            ),
            None
        );
    }

    #[test]
    fn clamp_safe_io_bytes_prevents_limit_plus_one_saturation() {
        let clamped = clamp_safe_io_bytes(usize::MAX);
        assert!(clamped < usize::MAX);
        assert!(clamped as u64 <= i64::MAX as u64);
        assert_eq!((clamped as u64).saturating_add(1), (clamped as u64) + 1);
        assert_eq!(clamp_safe_io_bytes(4096), 4096);
        assert_eq!(clamp_safe_io_bytes(0), 0);
    }

    #[cfg(unix)]
    #[test]
    fn cleanup_owned_dir_verifies_dev_ino_and_ignores_swapped_symlink() {
        use std::os::unix::fs::{symlink, MetadataExt};

        let base = std::env::temp_dir().join(format!(
            "kk_cleanup_owned_dir_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let dir_a = base.join("a");
        let dir_b = base.join("b");
        fs::create_dir_all(&dir_a).unwrap();
        fs::create_dir_all(&dir_b).unwrap();

        let meta_a = fs::symlink_metadata(&dir_a).unwrap();
        let meta_b = fs::symlink_metadata(&dir_b).unwrap();

        // Wrong inode must NOT remove `dir_a`.
        cleanup_owned_dir(&dir_a, meta_b.dev(), meta_b.ino().wrapping_add(1));
        assert!(dir_a.is_dir());

        // Symlink to `dir_a` must NOT be removed even with matching target dev/ino.
        let sym = base.join("sym");
        symlink(&dir_a, &sym).unwrap();
        cleanup_owned_dir(&sym, meta_a.dev(), meta_a.ino());
        assert!(fs::symlink_metadata(&sym).unwrap().file_type().is_symlink());

        // Exact matching real directory `(dev, ino)` IS removed.
        cleanup_owned_dir(&dir_a, meta_a.dev(), meta_a.ino());
        assert!(!dir_a.exists());

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn wave12b_pass2a_fs_stat_extended_open_sub_downgrade_stat_walk_sha256() {
        use std::os::unix::fs::symlink;
        use std::time::{Duration, UNIX_EPOCH};

        // Pre-epoch and post-epoch timestamp conversions.
        assert_eq!(system_time_to_epoch_ms(UNIX_EPOCH), 0);
        assert_eq!(
            system_time_to_epoch_ms(UNIX_EPOCH + Duration::from_millis(1234)),
            1234
        );
        assert_eq!(
            system_time_to_epoch_ms(UNIX_EPOCH - Duration::from_millis(500)),
            -500
        );

        let base = std::env::temp_dir().join(format!(
            "kk_w12b_pass2a_jail_{}",
            std::process::id()
        ));
        let outside = std::env::temp_dir().join(format!(
            "kk_w12b_pass2a_outside_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let _ = fs::remove_dir_all(&outside);
        fs::create_dir_all(base.join("sub/nested")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        fs::write(outside.join("secret.txt"), b"outside-secret").unwrap();

        let cap = JailedDirCap::read_write(base.clone(), 1024, 1024);
        write_jailed_bytes(&cap, "sub/a.txt", b"alpha", Some(0o644)).unwrap();
        write_jailed_bytes(&cap, "sub/nested/b.txt", b"beta", Some(0o644)).unwrap();

        // Hardlink bumps `nlink` to 2 and shares `(dev, ino)` with positive `mtime_ms`.
        fs::hard_link(base.join("sub/a.txt"), base.join("sub/a-hard.txt")).unwrap();
        let st_a = lstat_jailed_pinned(&cap.root, cap.root_dev_ino, "sub/a.txt").unwrap();
        let st_h = lstat_jailed_pinned(&cap.root, cap.root_dev_ino, "sub/a-hard.txt").unwrap();
        assert_eq!(st_a.nlink, 2);
        assert_eq!(st_a.dev, st_h.dev);
        assert_eq!(st_a.ino, st_h.ino);
        assert!(st_a.ino != 0);
        assert!(st_a.mtime_ms > 0);

        // `dir-open-sub`: attenuates to existing real subdir, rejects escapes/symlinks/files.
        symlink("sub", base.join("sub_link")).unwrap();
        symlink(base.join("sub"), base.join("abs_sub_link")).unwrap();
        assert!(open_sub_jailed(&cap, "").is_err());
        assert!(open_sub_jailed(&cap, ".").is_err());
        assert!(open_sub_jailed(&cap, "..").is_err());
        assert!(open_sub_jailed(&cap, "/tmp").is_err());
        assert!(open_sub_jailed(&cap, "sub\0x").is_err());
        assert!(open_sub_jailed(&cap, "sub/a.txt").is_err());
        assert!(open_sub_jailed(&cap, "sub_link").is_err());
        assert!(open_sub_jailed(&cap, "sub_link/nested").is_err());

        let sub_cap = open_sub_jailed(&cap, "sub").unwrap();
        assert!(sub_cap.writable);
        assert_eq!(
            read_jailed_bytes_pinned(&sub_cap.root, sub_cap.root_dev_ino, "a.txt", 1024).unwrap(),
            b"alpha"
        );
        assert!(
            read_jailed_bytes_pinned(&sub_cap.root, sub_cap.root_dev_ino, "../sub/a.txt", 1024)
                .is_err()
        );

        // `dir-downgrade-ro`: revokes write rights and succeeds idempotently on RO caps.
        let ro_sub = downgrade_ro_jailed(&sub_cap).unwrap();
        assert!(!ro_sub.writable);
        assert_eq!(ro_sub.max_write_bytes, 0);
        assert!(write_jailed_bytes(&ro_sub, "nope.txt", b"x", None).is_err());
        assert_eq!(
            read_jailed_bytes_pinned(&ro_sub.root, ro_sub.root_dev_ino, "a.txt", 1024).unwrap(),
            b"alpha"
        );
        let ro_sub2 = downgrade_ro_jailed(&ro_sub).unwrap();
        assert!(!ro_sub2.writable);
        // Sub-cap opened from RO parent inherits RO.
        let ro_nested = open_sub_jailed(&ro_sub, "nested").unwrap();
        assert!(!ro_nested.writable);
        assert!(write_jailed_bytes(&ro_nested, "nope.txt", b"x", None).is_err());

        // `dir-stat`: follows in-jail symlinks, rejects escaping/dangling symlinks.
        symlink("sub/a.txt", base.join("in_link.txt")).unwrap();
        symlink(outside.join("secret.txt"), base.join("esc_link.txt")).unwrap();
        symlink(&outside, base.join("esc_dir")).unwrap();
        symlink("does_not_exist", base.join("dangling.txt")).unwrap();

        let st_followed = stat_jailed_pinned(&cap.root, cap.root_dev_ino, "in_link.txt").unwrap();
        assert_eq!(st_followed.kind, FsEntryKind::File);
        assert_eq!(st_followed.size, 5);
        assert_eq!(st_followed.ino, st_a.ino);
        // Intermediate in-jail relative symlink to dir works; absolute bounce-back symlink fails closed.
        let st_inter = stat_jailed_pinned(&cap.root, cap.root_dev_ino, "sub_link/a.txt").unwrap();
        assert_eq!(st_inter.kind, FsEntryKind::File);
        assert_eq!(st_inter.ino, st_a.ino);
        assert!(stat_jailed_pinned(&cap.root, cap.root_dev_ino, "abs_sub_link/a.txt").is_err());
        // Escaping final symlink, escaping intermediate dir symlink, dangling symlink fail closed.
        assert!(stat_jailed_pinned(&cap.root, cap.root_dev_ino, "esc_link.txt").is_err());
        assert!(stat_jailed_pinned(&cap.root, cap.root_dev_ino, "esc_dir/secret.txt").is_err());
        assert!(stat_jailed_pinned(&cap.root, cap.root_dev_ino, "dangling.txt").is_err());

        // `dir-walk`: relative to start dir, deterministic lexicographic order, never follows symlinks.
        let walked_sub = walk_jailed_dir_pinned(&cap.root, cap.root_dev_ino, "sub").unwrap();
        assert_eq!(
            walked_sub,
            vec!["a-hard.txt", "a.txt", "nested", "nested/b.txt"]
        );
        let walked_root = walk_jailed_dir_pinned(&cap.root, cap.root_dev_ino, "").unwrap();
        assert!(walked_root.contains(&String::from("sub/nested/b.txt")));
        assert!(walked_root.contains(&String::from("esc_dir")));
        assert!(!walked_root.iter().any(|p| p.contains("secret.txt")));
        // Depth, entry, and cumulative path byte limits fail closed, and
        // symlinked start/ancestor directories are rejected.
        assert!(
            walk_jailed_dir_with_limits(&cap.root, cap.root_dev_ino, "sub", 0, 100, MAX_DIR_WALK_BYTES)
                .is_err()
        );
        assert!(
            walk_jailed_dir_with_limits(&cap.root, cap.root_dev_ino, "sub", 64, 2, MAX_DIR_WALK_BYTES)
                .is_err()
        );
        let byte_cap_err = walk_jailed_dir_with_limits(&cap.root, cap.root_dev_ino, "sub", 64, 100, 20)
            .expect_err("walk exceeding cumulative path byte cap must fail closed");
        assert!(
            byte_cap_err.contains("maximum path byte limit"),
            "unexpected byte cap error: {}",
            byte_cap_err
        );
        let sym_ancestor_err =
            walk_jailed_dir_with_limits(&cap.root, cap.root_dev_ino, "sub_link/nested", 64, 100, MAX_DIR_WALK_BYTES)
                .expect_err("walk traversing symlink ancestor must fail closed");
        assert!(
            sym_ancestor_err.contains("symlink ancestor"),
            "unexpected symlink ancestor error: {}",
            sym_ancestor_err
        );
        assert!(
            walk_jailed_dir_with_limits(&cap.root, cap.root_dev_ino, "esc_dir", 64, 100, MAX_DIR_WALK_BYTES)
                .is_err()
        );

        // Read-only caps skip `/dev/urandom` seeding cleanly.
        let ro_direct = JailedDirCap::read_only(base.clone(), 1024);
        assert_eq!(ro_direct.rng_seed, [0u8; 32]);
        assert_eq!(ro_sub.rng_seed, [0u8; 32]);
        assert_eq!(ro_nested.rng_seed, [0u8; 32]);

        // `dir-sha256-hex`: streams files larger than both 64 KiB chunk size and `cap.max_read_bytes`.
        let big_payload = vec![0x5au8; 140_000];
        fs::write(base.join("big.bin"), &big_payload).unwrap();
        let expected_hex = crate::common::sha256::Sha256::digest_hex(&big_payload);
        let expected_bytes = crate::common::sha256::Sha256::digest_bytes(&big_payload);
        assert_eq!(
            sha256_hex_jailed_pinned(
                &cap.root,
                cap.root_dev_ino,
                "big.bin",
                DEFAULT_MAX_HASH_BYTES
            )
            .unwrap(),
            expected_hex
        );
        let counted = AtomicU64::new(0);
        assert_eq!(
            sha256_bytes_jailed_pinned_counted(
                &cap.root,
                cap.root_dev_ino,
                "big.bin",
                DEFAULT_MAX_HASH_BYTES,
                Some(&counted),
            )
            .unwrap(),
            expected_bytes
        );
        assert_eq!(counted.load(Ordering::Acquire), big_payload.len() as u64);
        // Rejects symlinks and directories.
        assert!(sha256_hex_jailed_pinned(
            &cap.root,
            cap.root_dev_ino,
            "in_link.txt",
            DEFAULT_MAX_HASH_BYTES
        )
        .is_err());
        assert!(sha256_hex_jailed_pinned(
            &cap.root,
            cap.root_dev_ino,
            "sub",
            DEFAULT_MAX_HASH_BYTES
        )
        .is_err());

        let _ = fs::remove_dir_all(&base);
        let _ = fs::remove_dir_all(&outside);
    }

    #[test]
    fn wave12b_pass2a_read_password_reader_bounds_and_crlf() {
        let mut cur = io::Cursor::new(b"secret123\nrest\n");
        assert_eq!(
            read_password_line_from_reader(&mut cur, 64).unwrap(),
            Some(String::from("secret123"))
        );
        assert_eq!(
            read_password_line_from_reader(&mut cur, 64).unwrap(),
            Some(String::from("rest"))
        );
        assert_eq!(read_password_line_from_reader(&mut cur, 64).unwrap(), None);

        // Empty line returns Some(""), CRLF trims `\r`, exact limit + CRLF succeeds.
        let mut crlf = io::Cursor::new(b"\nabc\r\n");
        assert_eq!(
            read_password_line_from_reader(&mut crlf, 3).unwrap(),
            Some(String::new())
        );
        assert_eq!(
            read_password_line_from_reader(&mut crlf, 3).unwrap(),
            Some(String::from("abc"))
        );

        // Oversized password returns Err and drains remainder up to `\n`.
        let mut over = io::Cursor::new(b"toolongpassword\nnextline\n");
        let err = read_password_line_from_reader(&mut over, 4).unwrap_err();
        assert!(err.contains("exceeded maximum limit"), "got: {}", err);
        assert_eq!(
            read_password_line_from_reader(&mut over, 16).unwrap(),
            Some(String::from("nextline"))
        );

        // Invalid UTF-8 rejected cleanly for String password reader.
        let mut bad_utf8 = io::Cursor::new([0xffu8, 0xfe, b'\n']);
        assert!(read_password_line_from_reader(&mut bad_utf8, 16).is_err());

        // `read_password_secret_from_reader` preserves arbitrary raw bytes,
        // trims trailing CRLF `\r`, handles EOF, and enforces limits.
        let mut raw_secret = io::Cursor::new(b"\xff\x00\xfeok\r\n");
        let got = read_password_secret_from_reader(&mut raw_secret, 16)
            .unwrap()
            .expect("raw secret line");
        assert_eq!(got.as_bytes(), b"\xff\x00\xfeok");
        assert_eq!(
            read_password_secret_from_reader(&mut raw_secret, 16).unwrap(),
            None
        );

        let mut over_secret = io::Cursor::new(b"toolongsecret\nsecond\n");
        let err_sec = read_password_secret_from_reader(&mut over_secret, 4).unwrap_err();
        assert!(
            err_sec.contains("Read-Password-Secret") && err_sec.contains("exceeded maximum limit"),
            "unexpected secret limit error: {}",
            err_sec
        );
        let second = read_password_secret_from_reader(&mut over_secret, 16)
            .unwrap()
            .expect("line after drained oversize secret");
        assert_eq!(second.as_bytes(), b"second");
    }

    #[cfg(unix)]
    #[test]
    fn wave12d_validate_temp_base_dir_remove_all_caps_sha256_csprng_readlink_and_which() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::{symlink, PermissionsExt};

        let base = std::env::temp_dir().join(format!("kk_w12d_host_os_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();

        // 1. `validate_temp_base_dir` rejects empty, root, `..`, NUL, files, and symlinks.
        assert!(validate_temp_base_dir(Path::new("")).is_err());
        assert!(validate_temp_base_dir(Path::new("/")).is_err());
        assert!(validate_temp_base_dir(Path::new("///")).is_err());
        assert!(validate_temp_base_dir(&base.join("..").join("tmp")).is_err());
        assert!(validate_temp_base_dir(Path::new(OsStr::from_bytes(b"/tmp/a\0b"))).is_err());
        let reg = base.join("regular.txt");
        fs::write(&reg, b"x").unwrap();
        assert!(validate_temp_base_dir(&reg).is_err());
        let real_tmp = base.join("real_tmp");
        fs::create_dir_all(&real_tmp).unwrap();
        let sym_tmp = base.join("sym_tmp");
        symlink(&real_tmp, &sym_tmp).unwrap();
        assert!(validate_temp_base_dir(&sym_tmp).is_err());
        let sym_slash = PathBuf::from(format!("{}/", sym_tmp.display()));
        assert!(validate_temp_base_dir(&sym_slash).is_err());
        assert_eq!(
            validate_temp_base_dir(&real_tmp).unwrap(),
            fs::canonicalize(&real_tmp).unwrap()
        );

        // 2. `remove_all_jailed` enforces entry and path-byte caps BEFORE pushing onto stack.
        let cap = JailedDirCap::read_write(base.clone(), 65_536, 65_536);
        mkdir_jailed(&cap, "wide", 0o700).unwrap();
        for i in 0..5 {
            write_jailed_bytes(&cap, &format!("wide/file_{}.txt", i), b"x", None).unwrap();
        }
        let entry_err = remove_all_jailed_with_limits(&cap, "wide", 3, 64, 16_384)
            .expect_err("wide directory exceeding entry limit must fail before pushing all children");
        assert!(
            entry_err.contains("maximum entry limit"),
            "unexpected entry cap error: {}",
            entry_err
        );
        let byte_err = remove_all_jailed_with_limits(&cap, "wide", 100, 64, 24)
            .expect_err("wide directory exceeding path byte cap must fail closed");
        assert!(
            byte_err.contains("maximum path byte limit"),
            "unexpected byte cap error: {}",
            byte_err
        );
        // Full removal still succeeds cleanly.
        remove_all_jailed(&cap, "wide").unwrap();
        assert!(!base.join("wide").exists());

        // 3. `sha256_hex_jailed_pinned` enforces `max_hash_bytes`.
        let payload = vec![b'a'; 1024];
        write_jailed_bytes_sync(&cap, "hash_exact.bin", &payload, Some(0o600), true).unwrap();
        let digest = sha256_hex_jailed_pinned(&cap.root, cap.root_dev_ino, "hash_exact.bin", 1024)
            .expect("exact max_hash_bytes must succeed");
        assert_eq!(digest, crate::common::sha256::Sha256::digest_hex(&payload));
        let over = sha256_hex_jailed_pinned(&cap.root, cap.root_dev_ino, "hash_exact.bin", 1023)
            .expect_err("file exceeding max_hash_bytes must fail closed");
        assert!(over.contains("maximum hash byte limit"), "got: {}", over);

        // 4. `read_os_csprng_bytes` rejects negative, > limit, and 32-bit-truncating `i64` counts.
        assert!(read_os_csprng_bytes(-1).is_err());
        assert!(read_os_csprng_bytes(i64::MIN).is_err());
        assert!(read_os_csprng_bytes((MAX_CSPRNG_BYTES as i64) + 1).is_err());
        assert!(read_os_csprng_bytes((1i64 << 32) + 16).is_err());
        assert!(read_os_csprng_bytes(i64::MAX).is_err());
        assert_eq!(read_os_csprng_bytes(0).unwrap().0.len(), 0);
        assert_eq!(read_os_csprng_bytes(16).unwrap().0.len(), 16);

        // 5. `readlink_jailed` rejects non-UTF-8 symlink target bytes cleanly.
        let bad_link = base.join("non_utf8_link");
        let bad_target = OsStr::from_bytes(b"target-\xff-\xfe");
        symlink(bad_target, &bad_link).unwrap();
        let rl_err = readlink_jailed(&cap, "non_utf8_link")
            .expect_err("non-UTF-8 symlink target must fail closed");
        assert!(
            rl_err.contains("symlink target is not valid UTF-8"),
            "unexpected readlink error: {}",
            rl_err
        );

        // 6. `os_which_in_path` checks effective user execute permissions on Unix.
        let bin_dir = base.join("perm_bin");
        fs::create_dir_all(&bin_dir).unwrap();
        let owner_exec = bin_dir.join("owner-exec");
        let group_only_exec = bin_dir.join("group-only-exec");
        fs::write(&owner_exec, b"#!/bin/sh\n").unwrap();
        fs::write(&group_only_exec, b"#!/bin/sh\n").unwrap();
        fs::set_permissions(&owner_exec, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&group_only_exec, fs::Permissions::from_mode(0o010)).unwrap();
        let path_env = std::env::join_paths([bin_dir.as_path()]).unwrap();
        assert_eq!(
            os_which_in_path("owner-exec", &path_env),
            Some(owner_exec.to_string_lossy().into_owned())
        );
        if let Ok(uid_info) = current_os_uid() {
            if uid_info.euid != 0 {
                assert_eq!(
                    os_which_in_path("group-only-exec", &path_env),
                    None,
                    "owned file without owner execute bit (0o010) must not match os_which for non-root owner"
                );
            }
        }

        // 6b. `os_which_in_path` rejects drive-relative (`C:evil.exe`), `.` / `..`, and path specs.
        for bad_prog in ["", ".", "..", "C:evil.exe", "C:", "/bin/.", "/bin/sh", "a/b", r"a\b"] {
            assert_eq!(
                os_which_in_path(bad_prog, &path_env),
                None,
                "os_which_in_path must reject {:?}",
                bad_prog
            );
        }

        // 7. `parse_ps_ruid_euid` and `parse_id_groups` parse cleanly and reject malformed input.
        assert_eq!(parse_id_groups("20 12 100 0\n"), vec![20, 12, 100, 0]);
        assert_eq!(parse_id_groups("  1000  -5  abc  42 "), vec![1000, 42]);
        assert!(parse_id_groups("").is_empty());
        assert_eq!(
            parse_ps_ruid_euid("1000 1000\n"),
            Some(OsUidInfo {
                uid: 1000,
                euid: 1000,
                svuid: None,
                fsuid: None,
            })
        );
        assert_eq!(
            parse_ps_ruid_euid("  1000   0 "),
            Some(OsUidInfo {
                uid: 1000,
                euid: 0,
                svuid: None,
                fsuid: None,
            })
        );
        assert_eq!(parse_ps_ruid_euid(""), None);
        assert_eq!(parse_ps_ruid_euid("1000"), None);
        assert_eq!(parse_ps_ruid_euid("1000 1000 1000"), None);
        assert_eq!(parse_ps_ruid_euid("-1 1000"), None);
        assert_eq!(parse_ps_ruid_euid("1000 1000\n0 0\n"), None);

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn wave12d_p3_parse_procstat_json_umask_cross_platform() {
        // Valid 1..=4 digit octal umask strings under both `cred` and `security` containers.
        assert_eq!(
            parse_procstat_json_umask(
                r#"{"procstat":{"cred":{"42":{"process_id":42,"command":"kk","umask":"0022"}}}}"#,
                42
            ),
            Some(0o022)
        );
        assert_eq!(
            parse_procstat_json_umask(
                r#"{"procstat":{"security":{"7":{"process_id":7,"umask":"077"}}}}"#,
                7
            ),
            Some(0o077)
        );
        assert_eq!(
            parse_procstat_json_umask(
                r#"{"procstat":{"cred":{"9":{"process_id":9,"umask":"0"}}}}"#,
                9
            ),
            Some(0)
        );
        assert_eq!(
            parse_procstat_json_umask(
                r#"{"procstat":{"cred":{"9":{"process_id":9,"umask":"0777"}}}}"#,
                9
            ),
            Some(0o777)
        );

        // Rejects "-", empty, >4 digits, non-octal, out-of-range (>0o777), non-string,
        // mismatched PID, and duplicate keys.
        for bad in [
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":"-"}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":""}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":"00022"}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":"0088"}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":"1000"}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":"0o22"}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":" 022"}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":22}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":99,"umask":"0022"}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42,"umask":"0077","umask":"0022"}}}}"#,
            r#"{"procstat":{"cred":{"42":{"process_id":42}}}}"#,
        ] {
            assert_eq!(
                parse_procstat_json_umask(bad, 42),
                None,
                "expected None for malformed procstat umask JSON: {}",
                bad
            );
        }
    }

    #[test]
    fn wave12e_p2_non_linux_uid_info_drops_fourth_slot_and_sets_fsuid_none() {
        // Distinct non-zero UID slots including non-zero 4th slot: `fsuid` must stay `None`.
        assert_eq!(
            non_linux_uid_info_from_all_uids([1000, 2000, 3000, 4000]),
            OsUidInfo {
                uid: 1000,
                euid: 2000,
                svuid: Some(3000),
                fsuid: None,
            }
        );
        // Matching UID slots (including duplicated `euid` in slot 3): `fsuid` must stay `None`.
        assert_eq!(
            non_linux_uid_info_from_all_uids([1001, 1001, 1001, 1001]),
            OsUidInfo {
                uid: 1001,
                euid: 1001,
                svuid: Some(1001),
                fsuid: None,
            }
        );
        // Mixed root/non-root slots: `svuid` preserved, `fsuid` stays `None`.
        assert_eq!(
            non_linux_uid_info_from_all_uids([0, 500, 501, 500]),
            OsUidInfo {
                uid: 0,
                euid: 500,
                svuid: Some(501),
                fsuid: None,
            }
        );
    }

    #[cfg(all(unix, not(target_os = "linux")))]
    #[test]
    fn wave12e_p2_non_linux_current_os_uid_has_fsuid_none() {
        let info = current_os_uid().expect("current_os_uid must succeed on non-Linux Unix");
        assert!(info.uid >= 0 && info.euid >= 0);
        assert!(
            info.fsuid.is_none(),
            "non-Linux Unix current_os_uid must return fsuid == None, got {:?}",
            info.fsuid
        );
    }

    #[test]
    fn read_password_secret_grows_beyond_default_capacity_and_strips_crlf() {
        // Trigger manual zeroizing reallocation past MAX_PASSWORD_BYTES + 1.
        let pw_len = MAX_PASSWORD_BYTES + 512;
        let mut raw = vec![b'x'; pw_len];
        raw.extend_from_slice(b"\r\nnext-line");
        let mut cursor = io::Cursor::new(raw);
        let sec = read_password_secret_from_reader(&mut cursor, MAX_PASSWORD_BYTES + 1024)
            .expect("password within configured max_bytes must succeed")
            .expect("non-empty password must return Some");
        assert_eq!(sec.len(), pw_len);
        assert!(sec.as_bytes().iter().all(|&b| b == b'x'));

        // Oversized line beyond configured limit returns Err and drains up to newline.
        let mut over = vec![b'y'; 64];
        over.push(b'\n');
        over.extend_from_slice(b"after");
        let mut over_cursor = io::Cursor::new(over);
        let err = read_password_secret_from_reader(&mut over_cursor, 16)
            .expect_err("oversized password must fail");
        assert!(err.contains("exceeded maximum limit of 16 bytes"));
        let mut rem = String::new();
        over_cursor.read_to_string(&mut rem).unwrap();
        assert_eq!(rem, "after");
    }
}
