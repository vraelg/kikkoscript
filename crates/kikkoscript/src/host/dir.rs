use std::path::{Path, PathBuf};

use crate::{
    common::UserDataHandle,
    compat::*,
    host_os::{self, JailedDirCap},
    kernel::{
        DirCaps, DirChmod, DirDowngradeRo, DirList, DirLookup, DirLstat, DirMkdir, DirMkdirAll,
        DirOpenSub, DirPathQuery, DirReadBytes, DirReadFile, DirReadlink, DirRemove, DirRemoveAll,
        DirRemoveTemp, DirRename, DirSha256Bytes, DirSha256Hex, DirStat, DirSymlink, DirWalk,
        DirWalkEntries, DirWalkEntry, DirWriteBytes, DirWriteBytesSync, FsLstat, FsMktempDir,
        FsStat, MktempDirResult, ReadBytes, ReadFile,
    },
};

use super::{Host, SANDBOX_MAX_READ_BYTES};

impl<'a> Host<'a> {
    /// Sets the maximum file size (in bytes) hashed by a single
    /// `Dir-Sha256-Hex` or `Dir-Sha256-Bytes` invocation (defaults to
    /// [`DEFAULT_MAX_HASH_BYTES`](crate::host::DEFAULT_MAX_HASH_BYTES) on
    /// `Host::new()` and [`SANDBOX_MAX_READ_BYTES`] on `Host::sandbox()`).
    pub fn with_max_hash_bytes(self, max_bytes: usize) -> Self {
        let clamped = host_os::clamp_safe_io_bytes(max_bytes);
        self.hash_budget
            .max_bytes
            .store(clamped, std::sync::atomic::Ordering::Release);
        self
    }

    /// Grants sandboxed, read-only `Read-File`, `Read-Bytes`, and `Fs-Lstat`
    /// access jailed strictly within `root_dir`, enforcing
    /// [`SANDBOX_MAX_READ_BYTES`] and rejecting symlinks escaping `root_dir`,
    /// directories, FIFOs, sockets, and device nodes.
    pub fn with_read_root(self, root_dir: impl AsRef<Path>) -> Self {
        self.with_read_root_max_bytes(root_dir, SANDBOX_MAX_READ_BYTES)
    }

    /// Like [`Host::with_read_root`], with an explicit maximum readable file
    /// size in bytes. Grants `Read-File` (`String`), `Read-Bytes` (raw
    /// non-UTF-8 `Bytes`), and `Fs-Lstat` (symlink-safe metadata).
    pub fn with_read_root_max_bytes(
        self,
        root_dir: impl AsRef<Path>,
        max_bytes: usize,
    ) -> Self {
        self.with_read_root_max_bytes_path(root_dir.as_ref(), max_bytes)
    }

    fn with_read_root_max_bytes_path(self, root_dir: &Path, max_bytes: usize) -> Self {
        let max_bytes = host_os::clamp_safe_io_bytes(max_bytes);
        let root_str: PathBuf =
            std::fs::canonicalize(root_dir).unwrap_or_else(|_| root_dir.to_path_buf());
        let pinned_root = host_os::pin_root_dev_ino(&root_str);
        let root_bytes: PathBuf = root_str.clone();
        let root_lstat: PathBuf = root_str.clone();
        self.on_builtin_effect::<ReadFile, Result<String, String>, _>(
            crate::common::effect::READ_FILE_EFFECT_ID,
            move |ReadFile(rel)| {
                match host_os::read_jailed_bytes_pinned(&root_str, pinned_root, &rel, max_bytes) {
                    Ok(buf) => match String::from_utf8(buf) {
                        Ok(contents) => Ok(Ok(contents)),
                        Err(err) => Ok(Err(format!("Invalid UTF-8 in '{}': {}", rel, err))),
                    },
                    Err(msg) => Ok(Err(msg)),
                }
            },
        )
        .on_builtin_effect::<ReadBytes, Result<crate::common::Bytes, String>, _>(
            crate::common::effect::READ_BYTES_EFFECT_ID,
            move |ReadBytes(rel)| {
                match host_os::read_jailed_bytes_pinned(&root_bytes, pinned_root, &rel, max_bytes) {
                    Ok(buf) => Ok(Ok(crate::common::Bytes(buf))),
                    Err(msg) => Ok(Err(msg)),
                }
            },
        )
        .on_builtin_effect::<FsLstat, Result<FsStat, String>, _>(
            crate::common::effect::FS_LSTAT_EFFECT_ID,
            move |FsLstat(rel)| Ok(host_os::lstat_jailed_pinned(&root_lstat, pinned_root, &rel)),
        )
    }

    /// Registers the jailed `Dir-Cap` effect handlers (`Dir-Lookup`, `Dir-Caps`,
    /// `Dir-Read-File`, `Dir-Read-Bytes`, `Dir-Write-Bytes`,
    /// `Dir-Write-Bytes-Sync`, `Dir-Lstat`, `Dir-Stat`, `Dir-List`,
    /// `Dir-Walk-Entries`, `Dir-Mkdir`, `Dir-Mkdir-All`, `Dir-Chmod`, `Dir-Remove`,
    /// `Dir-Remove-All`, `Dir-Remove-Temp`, `Dir-Path-Query`, `Dir-Symlink`,
    /// `Dir-Readlink`, `Dir-Rename`, `Dir-Open-Sub`, `Dir-Downgrade-Ro`,
    /// `Dir-Sha256-Hex`, `Dir-Sha256-Bytes`, and reserved `Dir-Walk` (slot 63) for `.kkb` v2
    /// compatibility; `std.os.dir-walk` delegates to `Dir-Walk-Entries` (slot 68)).
    /// Called automatically by [`Host::with_ro_dir`], [`Host::with_rw_dir`],
    /// [`Host::with_dir_cap_handle`], and [`Host::with_mktemp_dir`].
    pub fn with_dir_cap_handlers(self) -> Self {
        use crate::common::effect as eff_ids;
        let lookup_caps = Arc::clone(&self.dir_caps);
        let list_caps = Arc::clone(&self.dir_caps);
        let hash_budget = Arc::clone(&self.hash_budget);
        let hash_budget_bytes = Arc::clone(&self.hash_budget);
        self.on_builtin_effect::<DirLookup, Result<UserDataHandle, String>, _>(
            eff_ids::DIR_LOOKUP_EFFECT_ID,
            move |DirLookup(name)| {
                if name.is_empty() || name.chars().any(|c| c.is_control()) {
                    return Ok(Err("Invalid directory capability name".to_string()));
                }
                let caps = lookup_caps.lock().unwrap_or_else(|e| e.into_inner());
                Ok(caps
                    .get(&name)
                    .cloned()
                    .ok_or_else(|| format!("Unknown directory capability '{}'", name)))
            },
        )
        .on_builtin_effect::<DirCaps, Vec<String>, _>(
            eff_ids::DIR_CAPS_EFFECT_ID,
            move |DirCaps(())| {
                let caps = list_caps.lock().unwrap_or_else(|e| e.into_inner());
                Ok(caps.keys().cloned().collect())
            },
        )
        .on_builtin_effect::<DirReadFile, Result<String, String>, _>(
            eff_ids::DIR_READ_FILE_EFFECT_ID,
            |DirReadFile { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                match host_os::read_jailed_bytes_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                    cap.max_read_bytes,
                ) {
                    Ok(buf) => match String::from_utf8(buf) {
                        Ok(s) => Ok(Ok(s)),
                        Err(err) => Ok(Err(format!("Invalid UTF-8 in '{}': {}", path, err))),
                    },
                    Err(e) => Ok(Err(e)),
                }
            },
        )
        .on_builtin_effect::<DirReadBytes, Result<crate::common::Bytes, String>, _>(
            eff_ids::DIR_READ_BYTES_EFFECT_ID,
            |DirReadBytes { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                match host_os::read_jailed_bytes_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                    cap.max_read_bytes,
                ) {
                    Ok(buf) => Ok(Ok(crate::common::Bytes(buf))),
                    Err(e) => Ok(Err(e)),
                }
            },
        )
        .on_builtin_effect::<DirWriteBytes, Result<(), String>, _>(
            eff_ids::DIR_WRITE_BYTES_EFFECT_ID,
            |DirWriteBytes {
                 dir,
                 path,
                 data,
                 mode,
             }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                if data.is_secret() {
                    if let Some(m) = mode {
                        if !(0..=0o777).contains(&m) || (m & 0o077) != 0 {
                            return Ok(Err(format!(
                                "Permission denied: secret file write forbids group/world or out-of-range mode bits (got 0o{:o})",
                                m
                            )));
                        }
                    }
                }
                Ok(host_os::write_jailed_bytes(
                    cap,
                    &path,
                    data.as_slice(),
                    mode,
                ))
            },
        )
        .on_builtin_effect::<DirWriteBytesSync, Result<(), String>, _>(
            eff_ids::DIR_WRITE_BYTES_SYNC_EFFECT_ID,
            |DirWriteBytesSync {
                 dir,
                 path,
                 data,
                 mode,
             }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                if data.is_secret() {
                    if let Some(m) = mode {
                        if !(0..=0o777).contains(&m) || (m & 0o077) != 0 {
                            return Ok(Err(format!(
                                "Permission denied: secret file write forbids group/world or out-of-range mode bits (got 0o{:o})",
                                m
                            )));
                        }
                    }
                }
                Ok(host_os::write_jailed_bytes_sync(
                    cap,
                    &path,
                    data.as_slice(),
                    mode,
                    true,
                ))
            },
        )
        .on_builtin_effect::<DirLstat, Result<FsStat, String>, _>(
            eff_ids::DIR_LSTAT_EFFECT_ID,
            |DirLstat { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::lstat_jailed_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                ))
            },
        )
        .on_builtin_effect::<DirList, Result<Vec<String>, String>, _>(
            eff_ids::DIR_LIST_EFFECT_ID,
            |DirList { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::list_jailed_dir_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                ))
            },
        )
        .on_builtin_effect::<DirMkdir, Result<(), String>, _>(
            eff_ids::DIR_MKDIR_EFFECT_ID,
            |DirMkdir { dir, path, mode }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::mkdir_jailed(cap, &path, mode))
            },
        )
        .on_builtin_effect::<DirChmod, Result<(), String>, _>(
            eff_ids::DIR_CHMOD_EFFECT_ID,
            |DirChmod { dir, path, mode }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::chmod_jailed(cap, &path, mode))
            },
        )
        .on_builtin_effect::<DirRemove, Result<(), String>, _>(
            eff_ids::DIR_REMOVE_EFFECT_ID,
            |DirRemove { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::remove_jailed(cap, &path))
            },
        )
        .on_builtin_effect::<DirPathQuery, Result<String, String>, _>(
            eff_ids::DIR_PATH_QUERY_EFFECT_ID,
            |DirPathQuery(dir)| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                match host_os::verify_jailed_root_pinned(&cap.root, cap.root_dev_ino) {
                    Ok(p) => Ok(Ok(p.to_string_lossy().into_owned())),
                    Err(e) => Ok(Err(e)),
                }
            },
        )
        .on_builtin_effect::<DirMkdirAll, Result<(), String>, _>(
            eff_ids::DIR_MKDIR_ALL_EFFECT_ID,
            |DirMkdirAll { dir, path, mode }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::mkdir_all_jailed(cap, &path, mode))
            },
        )
        .on_builtin_effect::<DirRemoveAll, Result<(), String>, _>(
            eff_ids::DIR_REMOVE_ALL_EFFECT_ID,
            |DirRemoveAll { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::remove_all_jailed(cap, &path))
            },
        )
        .on_builtin_effect::<DirSymlink, Result<(), String>, _>(
            eff_ids::DIR_SYMLINK_EFFECT_ID,
            |DirSymlink {
                 dir,
                 target,
                 link_path,
             }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::symlink_jailed(cap, &target, &link_path))
            },
        )
        .on_builtin_effect::<DirReadlink, Result<String, String>, _>(
            eff_ids::DIR_READLINK_EFFECT_ID,
            |DirReadlink { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::readlink_jailed(cap, &path))
            },
        )
        .on_builtin_effect::<DirRename, Result<(), String>, _>(
            eff_ids::DIR_RENAME_EFFECT_ID,
            |DirRename { dir, from, to }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::rename_jailed(cap, &from, &to))
            },
        )
        .on_builtin_effect::<DirOpenSub, Result<UserDataHandle, String>, _>(
            eff_ids::DIR_OPEN_SUB_EFFECT_ID,
            |DirOpenSub { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::open_sub_jailed(cap, &path).map(UserDataHandle::new))
            },
        )
        .on_builtin_effect::<DirDowngradeRo, Result<UserDataHandle, String>, _>(
            eff_ids::DIR_DOWNGRADE_RO_EFFECT_ID,
            |DirDowngradeRo(dir)| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::downgrade_ro_jailed(cap).map(UserDataHandle::new))
            },
        )
        .on_builtin_effect::<DirStat, Result<FsStat, String>, _>(
            eff_ids::DIR_STAT_EFFECT_ID,
            |DirStat { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::stat_jailed_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                ))
            },
        )
        .on_builtin_effect::<DirWalk, Result<Vec<String>, String>, _>(
            eff_ids::DIR_WALK_EFFECT_ID,
            |DirWalk { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::walk_jailed_dir_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                ))
            },
        )
        .on_builtin_effect::<DirWalkEntries, Result<Vec<DirWalkEntry>, String>, _>(
            eff_ids::DIR_WALK_ENTRIES_EFFECT_ID,
            |DirWalkEntries { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::walk_jailed_dir_entries_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                ))
            },
        )
        .on_builtin_effect::<DirSha256Hex, Result<String, String>, _>(
            eff_ids::DIR_SHA256_HEX_EFFECT_ID,
            move |DirSha256Hex { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                let configured_limit = hash_budget
                    .max_bytes
                    .load(std::sync::atomic::Ordering::Acquire);
                let step_cap = hash_budget
                    .active_budget_bytes
                    .load(std::sync::atomic::Ordering::Acquire);
                let limit = configured_limit.min(step_cap);
                Ok(host_os::sha256_hex_jailed_pinned_counted(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                    limit,
                    Some(&hash_budget.last_bytes),
                ))
            },
        )
        .on_builtin_effect::<DirSha256Bytes, Result<crate::common::Bytes, String>, _>(
            eff_ids::DIR_SHA256_BYTES_EFFECT_ID,
            move |DirSha256Bytes { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                let configured_limit = hash_budget_bytes
                    .max_bytes
                    .load(std::sync::atomic::Ordering::Acquire);
                let step_cap = hash_budget_bytes
                    .active_budget_bytes
                    .load(std::sync::atomic::Ordering::Acquire);
                let limit = configured_limit.min(step_cap);
                Ok(host_os::sha256_bytes_jailed_pinned_counted(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                    limit,
                    Some(&hash_budget_bytes.last_bytes),
                )
                .map(|digest| crate::common::Bytes(digest.to_vec())))
            },
        )
        .on_builtin_effect::<DirRemoveTemp, Result<(), String>, _>(
            eff_ids::DIR_REMOVE_TEMP_EFFECT_ID,
            |DirRemoveTemp(dir)| {
                let cap = match host_os::downcast_dir_cap_raw(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::remove_temp_jailed(cap))
            },
        )
    }

    /// Registers a named directory capability handle for typed lookup via
    /// `effect Dir-Lookup` (`std.os.dir-cap`) and enumeration via
    /// `effect Dir-Caps` (`std.os.dir-caps`), without injecting undeclared
    /// ambient globals into lexical scope.
    pub fn with_dir_cap_handle(
        self,
        name: impl Into<String>,
        handle: UserDataHandle,
    ) -> Self {
        let key = name.into();
        if !key.is_empty() && !key.chars().any(|c| c.is_control()) {
            self.dir_caps
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(key, handle);
        }
        self.with_dir_cap_handlers()
    }

    /// Registers a jailed read-only directory capability (`Dir-Cap`) under
    /// `name` for typed acquisition via `std.os.dir-cap` and enables `Dir-*`
    /// effects (all mutating operations fail closed on read-only handles).
    pub fn with_ro_dir(self, name: impl Into<String>, root_dir: impl AsRef<Path>) -> Self {
        self.with_ro_dir_max_bytes(name, root_dir, SANDBOX_MAX_READ_BYTES)
    }

    /// Like [`Host::with_ro_dir`], with an explicit per-file read byte limit.
    pub fn with_ro_dir_max_bytes(
        self,
        name: impl Into<String>,
        root_dir: impl AsRef<Path>,
        max_read_bytes: usize,
    ) -> Self {
        let cap = JailedDirCap::read_only(
            root_dir.as_ref().to_path_buf(),
            host_os::clamp_safe_io_bytes(max_read_bytes),
        );
        self.with_dir_cap_handle(name, UserDataHandle::new(cap))
    }

    /// Registers a jailed read-write directory capability (`Dir-Cap`) under
    /// `name` for typed acquisition via `std.os.dir-cap` and enables `Dir-*`
    /// effects.
    pub fn with_rw_dir(self, name: impl Into<String>, root_dir: impl AsRef<Path>) -> Self {
        self.with_rw_dir_max_bytes(
            name,
            root_dir,
            SANDBOX_MAX_READ_BYTES,
            SANDBOX_MAX_READ_BYTES,
        )
    }

    /// Like [`Host::with_rw_dir`], with explicit per-file read and write byte limits.
    pub fn with_rw_dir_max_bytes(
        self,
        name: impl Into<String>,
        root_dir: impl AsRef<Path>,
        max_read_bytes: usize,
        max_write_bytes: usize,
    ) -> Self {
        let cap = JailedDirCap::read_write(
            root_dir.as_ref().to_path_buf(),
            host_os::clamp_safe_io_bytes(max_read_bytes),
            host_os::clamp_safe_io_bytes(max_write_bytes),
        );
        self.with_dir_cap_handle(name, UserDataHandle::new(cap))
    }


    /// Grants atomic `0o700` temporary directory creation (`Fs-Mktemp-Dir`)
    /// strictly confined under `base_dir`, returning `{ path, dir }` with a
    /// live jailed read-write `Dir-Cap` handle. Capped at 64 created temp dirs
    /// per [`Host`] to prevent disk/inode exhaustion.
    pub fn with_mktemp_dir(self, base_dir: impl AsRef<Path>) -> Self {
        self.with_mktemp_dir_max_bytes(base_dir, SANDBOX_MAX_READ_BYTES)
    }

    /// Like [`Host::with_mktemp_dir`], with an explicit per-file read and write
    /// byte cap applied to every created temporary directory capability handle.
    pub fn with_mktemp_dir_max_bytes(
        self,
        base_dir: impl AsRef<Path>,
        max_bytes: usize,
    ) -> Self {
        self.with_mktemp_dir_path(base_dir.as_ref(), host_os::clamp_safe_io_bytes(max_bytes))
    }

    fn with_mktemp_dir_path(self, base_dir: &Path, max_bytes: usize) -> Self {
        let max_bytes = host_os::clamp_safe_io_bytes(max_bytes);
        use std::sync::atomic::{AtomicUsize, Ordering};
        const MAX_MKTEMP_DIRS_PER_HOST: usize = 64;
        let base = std::fs::canonicalize(base_dir).unwrap_or_else(|_| base_dir.to_path_buf());
        let pinned_base = host_os::pin_root_dev_ino(&base);
        let created = Arc::new(AtomicUsize::new(0));
        let tracked = Arc::clone(&self.live_temp_dirs.0);
        self.on_builtin_effect::<FsMktempDir, Result<MktempDirResult, String>, _>(
            crate::common::effect::FS_MKTEMP_DIR_EFFECT_ID,
            move |FsMktempDir(prefix)| {
                let prev = created.fetch_add(1, Ordering::AcqRel);
                if prev >= MAX_MKTEMP_DIRS_PER_HOST {
                    created.fetch_sub(1, Ordering::AcqRel);
                    return Ok(Err(format!(
                        "Fs-Mktemp-Dir limit ({}) exceeded on this host",
                        MAX_MKTEMP_DIRS_PER_HOST
                    )));
                }
                let res = host_os::create_mktemp_dir_pinned(
                    &base,
                    pinned_base,
                    &prefix,
                    max_bytes,
                    max_bytes,
                    Arc::clone(&created),
                );
                match &res {
                    Ok(mk) => {
                        if let Ok(cap) = host_os::downcast_dir_cap_raw(&mk.dir) {
                            let mut list = tracked.lock().unwrap_or_else(|e| e.into_inner());
                            list.retain(|c| !c.is_revoked());
                            list.push(cap.clone());
                        }
                    }
                    Err(_) => {
                        created.fetch_sub(1, Ordering::AcqRel);
                    }
                }
                Ok(res)
            },
        )
        .with_dir_cap_handlers()
    }

}
