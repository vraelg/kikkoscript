use std::path::{Path, PathBuf};

use crate::{
    compat::*,
    host_os::{self, JailedDirCap},
    kernel::{
        DirChmod, DirList, DirLstat, DirMkdir, DirMkdirAll, DirPathQuery, DirReadBytes,
        DirReadFile, DirReadlink, DirRemove, DirRemoveAll, DirRename, DirSymlink, DirWriteBytes,
        FsLstat, FsMktempDir, FsStat, MktempDirResult, ReadBytes, ReadFile,
    },
};

use super::{Host, SANDBOX_MAX_READ_BYTES};

impl<'a> Host<'a> {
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
        let root_str: PathBuf = root_dir.to_path_buf();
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

    /// Registers the jailed `Dir-Cap` effect handlers (`Dir-Read-File`,
    /// `Dir-Read-Bytes`, `Dir-Write-Bytes`, `Dir-Lstat`, `Dir-List`,
    /// `Dir-Mkdir`, `Dir-Chmod`, `Dir-Remove`). Called automatically by
    /// [`Host::with_ro_dir`], [`Host::with_rw_dir`], and [`Host::with_mktemp_dir`].
    pub fn with_dir_cap_handlers(self) -> Self {
        use crate::common::effect as eff_ids;
        self.on_builtin_effect::<DirReadFile, Result<String, String>, _>(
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
                Ok(host_os::write_jailed_bytes(
                    cap,
                    &path,
                    data.0.as_slice(),
                    mode,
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
    }

    /// Binds a jailed read-only directory capability (`Dir-Cap`) as lexical
    /// global `name` and enables `Dir-*` effects (all mutating operations fail
    /// closed on read-only handles).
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
        let cap = JailedDirCap::read_only(root_dir.as_ref().to_path_buf(), max_read_bytes);
        self.with_user_data(name, cap).with_dir_cap_handlers()
    }

    /// Binds a jailed read-write directory capability (`Dir-Cap`) as lexical
    /// global `name` and enables `Dir-*` effects.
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
            max_read_bytes,
            max_write_bytes,
        );
        self.with_user_data(name, cap).with_dir_cap_handlers()
    }


    /// Grants atomic `0o700` temporary directory creation (`Fs-Mktemp-Dir`)
    /// strictly confined under `base_dir`, returning `{ path, dir }` with a
    /// live jailed read-write `Dir-Cap` handle. Capped at 64 created temp dirs
    /// per [`Host`] to prevent disk/inode exhaustion.
    pub fn with_mktemp_dir(self, base_dir: impl AsRef<Path>) -> Self {
        self.with_mktemp_dir_path(base_dir.as_ref())
    }

    fn with_mktemp_dir_path(self, base_dir: &Path) -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        const MAX_MKTEMP_DIRS_PER_HOST: usize = 64;
        let base = base_dir.to_path_buf();
        let pinned_base = host_os::pin_root_dev_ino(&base);
        let created = Arc::new(AtomicUsize::new(0));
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
                    SANDBOX_MAX_READ_BYTES,
                    SANDBOX_MAX_READ_BYTES,
                );
                if res.is_err() {
                    created.fetch_sub(1, Ordering::AcqRel);
                }
                Ok(res)
            },
        )
        .with_dir_cap_handlers()
    }

}
