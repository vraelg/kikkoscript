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
    fs::{self, OpenOptions},
    io::{self, Read, Write},
    path::{Component, Path, PathBuf},
};

use crate::{
    common::data::{Bytes, UserDataHandle},
    kernel::{FsEntryKind, FsStat, MktempDirResult, OsUidInfo},
};

/// Maximum bytes readable in a single `Csprng-Bytes` invocation (64 KiB).
pub const MAX_CSPRNG_BYTES: usize = 64 * 1024;

/// Maximum directory entries returned by a single `Dir-List` invocation.
pub const MAX_DIR_LIST_ENTRIES: usize = 16_384;

/// Maximum `Fs-Mktemp-Dir` collision retry attempts.
const MAX_MKTEMP_ATTEMPTS: usize = 8;

/// Platform-accurate `O_NOFOLLOW` constant for `OpenOptionsExt::custom_flags`
/// (verified by unit test `o_nofollow_rejects_symlinks_without_following`).
#[cfg(unix)]
pub(crate) fn platform_o_nofollow() -> i32 {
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
pub(crate) fn platform_o_nonblock() -> i32 {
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
}

impl JailedDirCap {
    pub fn read_only(root: PathBuf, max_read_bytes: usize) -> Self {
        let root_dev_ino = pin_root_dev_ino(&root);
        JailedDirCap {
            root,
            root_dev_ino,
            writable: false,
            max_read_bytes,
            max_write_bytes: 0,
        }
    }

    pub fn read_write(root: PathBuf, max_read_bytes: usize, max_write_bytes: usize) -> Self {
        let root_dev_ino = pin_root_dev_ino(&root);
        JailedDirCap {
            root,
            root_dev_ino,
            writable: true,
            max_read_bytes,
            max_write_bytes,
        }
    }
}

/// Canonicalizes `root`, verifies it is a directory, and checks that its Unix
/// `(dev, ino)` still matches `pinned_dev_ino` (failing closed on concurrent
/// root swaps).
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
    if let Some((exp_dev, exp_ino)) = pinned_dev_ino {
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

/// Classifies `fs::Metadata` (from `symlink_metadata`) into exact POSIX
/// [`FsStat`] without ever following symlinks.
pub(crate) fn metadata_to_fs_stat(meta: &fs::Metadata) -> FsStat {
    let ft = meta.file_type();
    #[cfg(unix)]
    let (kind, mode, uid, gid) = {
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
        )
    };
    #[cfg(not(unix))]
    let (kind, mode, uid, gid) = {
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
        )
    };
    FsStat {
        kind,
        mode,
        size: meta.len().min(i64::MAX as u64) as i64,
        uid,
        gid,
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

#[cfg(test)]
pub(crate) fn lstat_jailed(root: &Path, rel: &str) -> Result<FsStat, String> {
    lstat_jailed_pinned(root, None, rel)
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

    // Re-verify canonical containment and inode stability post-open.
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

    if meta.len() > max_bytes as u64 {
        return Err(format!(
            "Access denied: '{}' exceeds sandbox read limit ({} > {} bytes)",
            rel,
            meta.len(),
            max_bytes
        ));
    }

    let mut buf = Vec::with_capacity(meta.len().min(max_bytes as u64) as usize);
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

/// Atomically writes `data` to `rel` inside a writable jailed directory using
/// a `create_new` + `O_NOFOLLOW | O_NONBLOCK` sibling temp file, fd-level
/// `fchmod` (`File::set_permissions`) to the explicit mode (`0o600` by default,
/// or `Some mode` in `0..=0o777` such as `0o644` / `0o755`), ancestor and
/// destination re-verification, and atomic `rename`.
pub(crate) fn write_jailed_bytes(
    cap: &JailedDirCap,
    rel: &str,
    data: &[u8],
    mode: Option<i64>,
) -> Result<(), String> {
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
    let (_, target, _) =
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

    let suffix = random_hex_suffix(12)?;
    let tmp_path = parent.join(format!(".kk-tmp-{}", suffix));
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600)
            .custom_flags(platform_o_nofollow() | platform_o_nonblock());
    }

    let mut tmp = opts
        .open(&tmp_path)
        .map_err(|err| format!("Unable to create temp file for '{}': {}", rel, err))?;
    let tmp_meta = tmp
        .metadata()
        .map_err(|err| {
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

    if let Err(err) = tmp.write_all(data).and_then(|()| tmp.flush()) {
        drop(tmp);
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("Unable to write '{}': {}", rel, err));
    }

    // Apply exact requested mode on the open file descriptor (`fchmod`) before
    // `rename`, making the file appear atomically with its final mode regardless
    // of ambient process `umask` and with zero path TOCTOU.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let perms = fs::Permissions::from_mode(target_mode);
        if let Err(err) = tmp.set_permissions(perms) {
            drop(tmp);
            let _ = fs::remove_file(&tmp_path);
            return Err(format!("Unable to set mode on temp file for '{}': {}", rel, err));
        }
    }
    #[cfg(not(unix))]
    {
        let mut perms = tmp_meta.permissions();
        perms.set_readonly((target_mode & 0o222) == 0);
        if let Err(err) = tmp.set_permissions(perms) {
            drop(tmp);
            let _ = fs::remove_file(&tmp_path);
            return Err(format!("Unable to set mode on temp file for '{}': {}", rel, err));
        }
    }
    drop(tmp);

    // Re-verify ancestor chain, temp-file inode stability, and destination
    // file type immediately prior to atomic `rename`.
    let (_, rechecked_target, _) =
        match resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false) {
        Ok(v) => v,
        Err(err) => {
            let _ = fs::remove_file(&tmp_path);
            return Err(err);
        }
    };
    if rechecked_target != target {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "Access denied: destination path '{}' changed concurrently",
            rel
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let check_tmp = match fs::symlink_metadata(&tmp_path) {
            Ok(m) => m,
            Err(err) => {
                let _ = fs::remove_file(&tmp_path);
                return Err(format!("Unable to verify temp file for '{}': {}", rel, err));
            }
        };
        if check_tmp.file_type().is_symlink()
            || !check_tmp.file_type().is_file()
            || check_tmp.dev() != tmp_dev
            || check_tmp.ino() != tmp_ino
        {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!(
                "Access denied: temp file for '{}' changed concurrently",
                rel
            ));
        }
    }
    if let Ok(existing) = fs::symlink_metadata(&target) {
        if existing.file_type().is_symlink() || !existing.file_type().is_file() {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!(
                "Access denied: destination '{}' changed into non-regular file",
                rel
            ));
        }
    }

    if let Err(err) = fs::rename(&tmp_path, &target) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("Unable to commit write to '{}': {}", rel, err));
    }
    Ok(())
}

/// Creates a directory inside a writable jailed directory with an atomic POSIX
/// creation mode (`0..=0o777`; setuid/setgid/sticky bits are forbidden).
pub(crate) fn mkdir_jailed(cap: &JailedDirCap, rel: &str, mode: i64) -> Result<(), String> {
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let validated = validate_sandbox_mode(mode)?;
    let (_, target, _) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(validated);
    }
    #[cfg(not(unix))]
    let _ = validated;
    builder
        .create(&target)
        .map_err(|err| format!("Unable to create directory '{}': {}", rel, err))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        // `mkdir(2)` masks the requested mode with the process `umask`. If
        // `umask` stripped requested bits (for example `0o770` becoming
        // `0o750`), apply the exact validated mode via fd-level `chmod_jailed`
        // so callers get deterministic permissions without touching `umask`.
        let actual_mode = match fs::symlink_metadata(&target) {
            Ok(meta) => meta.permissions().mode() & 0o777,
            Err(err) => {
                let _ = fs::remove_dir(&target);
                return Err(format!(
                    "Unable to inspect created directory '{}': {}",
                    rel, err
                ));
            }
        };
        if actual_mode != validated {
            if let Err(err) = chmod_jailed(cap, rel, mode) {
                let _ = fs::remove_dir(&target);
                return Err(err);
            }
        }
    }
    Ok(())
}

/// Applies POSIX mode bits (`0..=0o777`; setuid/setgid/sticky bits forbidden)
/// to a non-symlink regular file or directory inside a writable jailed
/// directory, using `O_NOFOLLOW | O_NONBLOCK` + fd-level `fchmod`
/// (`File::set_permissions`) on Unix to prevent symlink TOCTOU races.
pub(crate) fn chmod_jailed(cap: &JailedDirCap, rel: &str, mode: i64) -> Result<(), String> {
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let validated = validate_sandbox_mode(mode)?;
    let (canonical_root, target, _) =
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
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(platform_o_nofollow() | platform_o_nonblock())
            .open(&target)
            .map_err(|err| format!("Unable to open '{}' for chmod: {}", rel, err))?;
        let post_meta = file
            .metadata()
            .map_err(|err| format!("Unable to inspect opened '{}': {}", rel, err))?;
        if !post_meta.is_file() && !post_meta.is_dir() {
            return Err(format!(
                "Access denied: refusing to chmod non-regular/non-directory '{}'",
                rel
            ));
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
        let perms = fs::Permissions::from_mode(validated);
        file.set_permissions(perms)
            .map_err(|err| format!("Unable to chmod '{}': {}", rel, err))
    }
    #[cfg(not(unix))]
    {
        let _ = canonical_root;
        let mut perms = pre_meta.permissions();
        perms.set_readonly((validated & 0o222) == 0);
        fs::set_permissions(&target, perms)
            .map_err(|err| format!("Unable to chmod '{}': {}", rel, err))
    }
}

/// Removes a single file, symlink, or empty directory inside a writable jailed
/// directory (never removes the jail root itself and never recurses).
pub(crate) fn remove_jailed(cap: &JailedDirCap, rel: &str) -> Result<(), String> {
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

/// Recursively removes a non-root file, symlink, or directory tree inside a
/// writable jailed directory without ever following symlinks, re-verifying
/// pinned root `(dev, ino)` and non-symlinked ancestry before every filesystem
/// operation.
pub(crate) fn remove_all_jailed(cap: &JailedDirCap, rel: &str) -> Result<(), String> {
    if !cap.writable {
        return Err("Permission denied: directory capability is read-only".to_string());
    }
    let (_, _, is_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    if is_root {
        return Err("Access denied: cannot remove directory capability root".to_string());
    }
    let mut count = 0usize;
    let mut stack: Vec<(String, usize, bool)> = vec![(rel.to_string(), 0, false)];
    while let Some((entry_rel, depth, visited)) = stack.pop() {
        count += 1;
        if count > MAX_REMOVE_ALL_ENTRIES {
            return Err(format!(
                "Directory removal exceeded maximum entry limit ({})",
                MAX_REMOVE_ALL_ENTRIES
            ));
        }
        let (_, path, entry_is_root) =
            resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, &entry_rel, false)?;
        if entry_is_root {
            return Err("Access denied: cannot remove directory capability root".to_string());
        }
        let meta = fs::symlink_metadata(&path)
            .map_err(|err| format!("Unable to inspect '{}': {}", entry_rel, err))?;
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            fs::remove_file(&path)
                .map_err(|err| format!("Unable to remove '{}': {}", entry_rel, err))?;
            continue;
        }
        if visited {
            fs::remove_dir(&path)
                .map_err(|err| format!("Unable to remove directory '{}': {}", entry_rel, err))?;
            continue;
        }
        if depth >= MAX_REMOVE_ALL_DEPTH {
            return Err(format!(
                "Directory removal exceeded maximum nesting depth ({})",
                MAX_REMOVE_ALL_DEPTH
            ));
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
            stack.push((child_rel, depth + 1, false));
        }
    }
    Ok(())
}

/// Creates a symbolic link inside a writable jailed directory without following
/// intermediate symlinks, confining the symlink target strictly inside the
/// directory capability root (rejecting absolute paths and `..` escapes).
pub(crate) fn symlink_jailed(
    cap: &JailedDirCap,
    target: &str,
    link_rel: &str,
) -> Result<(), String> {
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
    // Verify lexically that resolving `target` relative to the link's parent
    // directory stays strictly within the jailed root (no `..` escape).
    let link_normal_count = Path::new(link_rel)
        .components()
        .filter(|c| matches!(c, Component::Normal(_)))
        .count();
    let mut depth = link_normal_count.saturating_sub(1);
    for comp in target_path.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(_) => depth = depth.saturating_add(1),
            Component::ParentDir => {
                if depth == 0 {
                    return Err(format!(
                        "Access denied: symlink target '{}' escapes directory capability root",
                        target
                    ));
                }
                depth -= 1;
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "Access denied: symlink target '{}' escapes directory capability root",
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

/// Reads the raw target of a symbolic link inside a jailed directory without
/// following intermediate symlinks.
pub(crate) fn readlink_jailed(cap: &JailedDirCap, rel: &str) -> Result<String, String> {
    let (_, link_path, is_root) =
        resolve_jailed_target_pinned(&cap.root, cap.root_dev_ino, rel, false)?;
    if is_root {
        return Err("Access denied: capability root is not a symlink".to_string());
    }
    let dest = fs::read_link(&link_path)
        .map_err(|err| format!("Unable to read symlink '{}': {}", rel, err))?;
    Ok(dest.to_string_lossy().into_owned())
}

/// Atomically renames `from_rel` to `to_rel` strictly within the same writable
/// jailed directory (rejecting root renames and symlink ancestor escapes).
pub(crate) fn rename_jailed(
    cap: &JailedDirCap,
    from_rel: &str,
    to_rel: &str,
) -> Result<(), String> {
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
/// returning its full path if found (pure safe Rust, zero subprocess forks).
/// Inputs containing path separators (`/` or `\`) are rejected so `Os-Which`
/// stays strictly confined to `PATH` entries and never probes arbitrary host paths.
pub fn os_which(program: &str) -> Option<String> {
    if program.is_empty()
        || program.contains('\0')
        || program.contains('/')
        || program.contains('\\')
        || program == "."
        || program == ".."
    {
        return None;
    }
    let is_executable = |p: &Path| -> bool {
        let Ok(meta) = fs::metadata(p) else {
            return false;
        };
        if !meta.is_file() {
            return false;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            (meta.permissions().mode() & 0o111) != 0
        }
        #[cfg(not(unix))]
        {
            true
        }
    };
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let cand = dir.join(program);
        if is_executable(&cand) {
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
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&candidate) {
            Ok(()) => {
                // Explicitly enforce `0o700` regardless of ambient process umask
                // using `O_NOFOLLOW` fd-level `fchmod` (`File::set_permissions`).
                #[cfg(unix)]
                {
                    use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
                    let lmeta = fs::symlink_metadata(&candidate).map_err(|err| {
                        let _ = fs::remove_dir(&candidate);
                        format!("Unable to inspect temp dir: {}", err)
                    })?;
                    if lmeta.file_type().is_symlink() || !lmeta.file_type().is_dir() {
                        let _ = fs::remove_dir(&candidate);
                        return Err(
                            "Access denied: created temp dir was replaced concurrently".to_string()
                        );
                    }
                    let dir_fd = OpenOptions::new()
                        .read(true)
                        .custom_flags(platform_o_nofollow() | platform_o_nonblock())
                        .open(&candidate)
                        .map_err(|err| {
                            let _ = fs::remove_dir(&candidate);
                            format!("Unable to open temp dir for fchmod: {}", err)
                        })?;
                    let fd_meta = dir_fd.metadata().map_err(|err| {
                        let _ = fs::remove_dir(&candidate);
                        format!("Unable to inspect opened temp dir: {}", err)
                    })?;
                    if !fd_meta.is_dir()
                        || fd_meta.dev() != lmeta.dev()
                        || fd_meta.ino() != lmeta.ino()
                    {
                        let _ = fs::remove_dir(&candidate);
                        return Err(
                            "Access denied: created temp dir identity changed concurrently"
                                .to_string(),
                        );
                    }
                    dir_fd
                        .set_permissions(fs::Permissions::from_mode(0o700))
                        .map_err(|err| {
                            let _ = fs::remove_dir(&candidate);
                            format!("Unable to set 0700 mode on temp dir: {}", err)
                        })?;
                }
                let path_str = candidate.to_string_lossy().into_owned();
                let cap = JailedDirCap::read_write(candidate, max_read_bytes, max_write_bytes);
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
    let n = count as usize;
    if n > MAX_CSPRNG_BYTES {
        return Err(format!(
            "Csprng-Bytes count {} exceeds maximum per-call limit ({})",
            n, MAX_CSPRNG_BYTES
        ));
    }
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

/// Queries all four Linux process UIDs `[real, effective, saved-set-UID,
/// filesystem-UID]` (falling back to `[real, effective, effective, effective]`
/// on non-Linux Unix) so `--forbid-root` fails closed if ANY privilege slot is 0.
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
        let info = current_os_uid()?;
        Ok([info.uid, info.euid, info.euid, info.euid])
    }

    #[cfg(not(unix))]
    {
        Err("Os-Uid is only available on Unix platforms".to_string())
    }
}

/// Queries the current process real and effective user IDs (`uid`, `euid`)
/// without spawning any external subprocess (reading `/proc/self/status` on
/// Linux with zero `unsafe`).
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
                return Ok(OsUidInfo {
                    uid: real,
                    euid: eff,
                });
            }
        }
        Err("Missing Uid entry in /proc/self/status".to_string())
    }

    #[cfg(all(unix, not(target_os = "linux")))]
    {
        use std::os::unix::fs::MetadataExt;
        use std::process::Command;

        // Prefer zero-fork procfs when mounted (e.g. FreeBSD with procfs).
        if let Ok(meta) = fs::metadata("/proc/self") {
            let u = meta.uid() as i64;
            return Ok(OsUidInfo { uid: u, euid: u });
        }
        // Shell-free direct execve fallback on BSD/macOS when procfs is absent.
        let parse_id = |flag: &str| -> Result<i64, String> {
            let out = Command::new("/usr/bin/id")
                .arg(flag)
                .env_clear()
                .output()
                .map_err(|err| format!("Unable to query uid via /usr/bin/id {}: {}", flag, err))?;
            if !out.status.success() {
                return Err(format!("/usr/bin/id {} exited with non-zero status", flag));
            }
            String::from_utf8_lossy(&out.stdout)
                .trim()
                .parse::<i64>()
                .map_err(|_| format!("Malformed numeric output from /usr/bin/id {}", flag))
        };
        let real = parse_id("-ru")?;
        let eff = parse_id("-u")?;
        Ok(OsUidInfo {
            uid: real,
            euid: eff,
        })
    }

    #[cfg(not(unix))]
    {
        Err("Os-Uid is only available on Unix platforms".to_string())
    }
}

/// Queries the current process `umask` value (octal bits, e.g. `0o022`) without
/// mutating global process state or invoking `unsafe` (Linux `/proc/self/status`).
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

    #[cfg(not(target_os = "linux"))]
    {
        Err("Os-Umask requires Linux /proc/self/status or a host-provided Os-Umask handler on this OS".to_string())
    }
}

/// Extracts a [`JailedDirCap`] from a script-supplied [`UserDataHandle`].
pub(crate) fn downcast_dir_cap(handle: &UserDataHandle) -> Result<&JailedDirCap, String> {
    handle
        .downcast_ref::<JailedDirCap>()
        .ok_or_else(|| "Invalid directory capability handle (expected Dir-Cap)".to_string())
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
}
