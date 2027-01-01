//! Persistent content-addressed incremental compile and typecheck cache
//! stored under `<lock_root>/.umibudo/cache/` or an external cache directory
//! resolved via `--cache-dir`, `KK_CACHE_DIR`, or `XDG_CACHE_HOME`.
//!
//! Layout under the active cache root:
//! - `<cache_root>/check/<module_tree_id>.ii` — cached static typecheck
//!   inferred type, unhandled effect tags, and lint warnings serialized in the
//!   native `.ii` inert data format.
//! - `<cache_root>/kkb/<module_tree_id>.kkb` — cached verified `.kkb` v2
//!   bytecode artifacts (`HostBytecode::to_bytes` / `from_bytes` with SHA-256
//!   integrity and `Lambda::verify_detailed`).
//! - `<cache_root>/test/<verdict_key>.ii` — HMAC-authenticated pure-test PASS
//!   verdicts and static purity metadata keyed on full transitive
//!   implementation content hashes, execution limits, and stdlib/runtime
//!   versions.
//!
//! Security and fail-closed guarantees:
//! - Refuses any symlink component under the validated cache root (including
//!   `.umibudo`, `.umibudo/cache`, `kikkoscript/umibudo-cache/<repo_hash>`,
//!   their subdirectories, and individual cache entries).
//! - Bounded reads (`MAX_CHECK_CACHE_BYTES` / `MAX_BYTECODE_BYTES`) prevent
//!   host OOM on tampered files.
//! - Every cache write is atomic (temp file + rename with `O_NOFOLLOW`) and
//!   every corrupt, truncated, schema-mismatched, or tampered cache file
//!   silently falls back to a fresh compilation without aborting user builds.

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::{OsStr, OsString},
    fs::{self, OpenOptions},
    io::{Read, Write},
    path::{Component, Path, PathBuf},
    sync::OnceLock,
};

use kikkoscript::{
    common::{
        bytecode::{BYTECODE_VERSION, MAX_BYTECODE_BYTES},
        sha256::{ct_eq, Sha256},
    },
    ii::{self, IIValue},
    inspect::{DiagnosticInfo, TextRange},
    Edition, HostBytecode, Module, ModuleId,
};

use crate::manifest::{
    read_regular_nofollow_bounded, strip_trailing_slashes, write_bytes_atomic_excl,
};

pub const UMIBUDO_DIR: &str = ".umibudo";
pub const CACHE_SUBDIR: &str = "cache";
const XDG_APP_DIR: &str = "kikkoscript";
const XDG_CACHE_SUBDIR: &str = "umibudo-cache";
const CHECK_DIR: &str = "check";
const KKB_DIR: &str = "kkb";
const TEST_DIR: &str = "test";

const CACHE_SCHEMA_VERSION: i64 = 3;
const TEST_VERDICT_SCHEMA_VERSION: i64 = 2;
const MAX_CHECK_CACHE_BYTES: usize = 2 * 1024 * 1024;
const MAX_TEST_CACHE_BYTES: usize = 512 * 1024;
const KKB_CACHE_MAGIC: &[u8; 9] = b"KKBCACHE\x01";
const KKB_CACHE_HEADER_LEN: usize = 9 + 32;
const CHECK_MAC_PREFIX: &str = ";; kk-cache-mac-v1:";
const TEST_MAC_PREFIX: &str = ";; kk-test-mac-v1:";
const TEST_PURITY_MAC_PREFIX: &str = ";; kk-test-purity-mac-v1:";

static EPHEMERAL_CACHE_KEY: OnceLock<[u8; 32]> = OnceLock::new();

/// Re-exports shared zero-dependency RFC 2104 multi-slice HMAC-SHA256 from
/// `kikkoscript-common` (with stack-buffer zeroization).
pub(crate) use kikkoscript::common::sha256::hmac_sha256_slices as hmac_sha256;

/// Constant-time comparison of two 32-byte MAC tags backed by
/// [`kikkoscript::common::sha256::ct_eq`].
pub(crate) fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    ct_eq(a, b)
}

pub(crate) fn hex_encode_32(bytes: &[u8; 32]) -> String {
    let mut out = String::with_capacity(64);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(out, "{:02x}", b);
    }
    out
}

pub(crate) fn hex_decode_32(hex: &str) -> Option<[u8; 32]> {
    let b = hex.as_bytes();
    if b.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = hex_nibble(b[i * 2])?;
        let lo = hex_nibble(b[i * 2 + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Some(out)
}

fn hex_nibble(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

fn generate_csprng_key_32() -> [u8; 32] {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
        let dev_urandom = Path::new("/dev/urandom");
        if fs::symlink_metadata(dev_urandom)
            .is_ok_and(|m| !m.file_type().is_symlink() && m.file_type().is_char_device())
        {
            let mut opts = OpenOptions::new();
            opts.read(true).custom_flags(
                kikkoscript::platform_o_nofollow() | kikkoscript::platform_o_nonblock(),
            );
            if let Ok(mut f) = opts.open(dev_urandom) {
                if f.metadata()
                    .is_ok_and(|m| m.file_type().is_char_device())
                {
                    let mut key = [0u8; 32];
                    if f.read_exact(&mut key).is_ok() {
                        return key;
                    }
                }
            }
        }
    }
    use std::{
        collections::hash_map::RandomState,
        hash::{BuildHasher, Hasher},
        time::{SystemTime, UNIX_EPOCH},
    };
    let mut h = Sha256::new();
    h.update(b"kk-cache-fallback-entropy-v1\0");
    h.update(&std::process::id().to_le_bytes());
    if let Ok(d) = SystemTime::now().duration_since(UNIX_EPOCH) {
        h.update(&d.as_nanos().to_le_bytes());
    }
    for i in 0u8..4 {
        let rs = RandomState::new();
        let mut hasher = rs.build_hasher();
        hasher.write_u8(i);
        h.update(&hasher.finish().to_le_bytes());
    }
    h.finalize_bytes()
}

fn ephemeral_cache_key() -> [u8; 32] {
    *EPHEMERAL_CACHE_KEY.get_or_init(generate_csprng_key_32)
}

#[cfg(unix)]
fn current_euid_u32() -> Option<u32> {
    let uids = kikkoscript::host::current_os_all_uids().ok()?;
    u32::try_from(uids[1]).ok()
}

fn xdg_cache_key_path(xdg_cache_home: Option<&OsStr>) -> Option<PathBuf> {
    let raw = xdg_cache_home.filter(|v| !v.is_empty())?;
    let base = validate_xdg_cache_base(Path::new(raw))?;
    let app_dir = base.join(XDG_APP_DIR);
    if verify_optional_real_dir(&app_dir).is_ok() {
        Some(app_dir.join("cache.key"))
    } else {
        None
    }
}

fn home_cache_key_path(home: Option<&OsStr>) -> Option<PathBuf> {
    let raw = home.filter(|v| !v.is_empty())?;
    let base = validate_absolute_env_dir("HOME", Path::new(raw))?;
    let dot_cache = base.join(".cache");
    let app_dir = dot_cache.join(XDG_APP_DIR);
    if verify_optional_real_dir(&dot_cache).is_ok() && verify_optional_real_dir(&app_dir).is_ok() {
        Some(app_dir.join("cache.key"))
    } else {
        None
    }
}

#[cfg(test)]
fn user_private_cache_key_path_with_env(
    xdg_cache_home: Option<&OsStr>,
    home: Option<&OsStr>,
) -> Option<PathBuf> {
    if let Some(raw) = xdg_cache_home.filter(|v| !v.is_empty()) {
        if let Some(base) = validate_xdg_cache_base(Path::new(raw)) {
            let app_dir = base.join(XDG_APP_DIR);
            if verify_optional_real_dir(&app_dir).is_ok() {
                return Some(app_dir.join("cache.key"));
            }
            return None;
        }
    }
    home_cache_key_path(home)
}

fn read_verified_key_file(path: &Path) -> Option<[u8; 32]> {
    if let Some(parent) = path.parent() {
        let pmeta = fs::symlink_metadata(parent).ok()?;
        if pmeta.file_type().is_symlink() || !pmeta.file_type().is_dir() {
            return None;
        }
    }
    #[cfg(not(unix))]
    {
        let smeta = fs::symlink_metadata(path).ok()?;
        if smeta.file_type().is_symlink() || !smeta.file_type().is_file() {
            return None;
        }
    }
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(
            kikkoscript::platform_o_nofollow() | kikkoscript::platform_o_nonblock(),
        );
    }
    let file = opts.open(path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.len() != 32 {
        return None;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let euid = current_euid_u32()?;
        if meta.uid() != euid || (meta.permissions().mode() & 0o077) != 0 {
            return None;
        }
    }
    let mut buf = Vec::with_capacity(32);
    file.take(33).read_to_end(&mut buf).ok()?;
    if buf.len() != 32 {
        return None;
    }
    let mut key = [0u8; 32];
    key.copy_from_slice(&buf);
    Some(key)
}

fn ensure_private_key_dir(dir: &Path) -> Result<(), ()> {
    if let Some(parent) = dir.parent() {
        if !parent.as_os_str().is_empty() {
            match fs::symlink_metadata(parent) {
                Ok(meta) => {
                    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                        return Err(());
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    fs::create_dir_all(parent).map_err(|_| ())?;
                }
                Err(_) => return Err(()),
            }
        }
    }

    #[cfg(unix)]
    let euid = current_euid_u32().ok_or(())?;

    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(());
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::{MetadataExt, PermissionsExt};
                if meta.uid() != euid {
                    return Err(());
                }
                if (meta.permissions().mode() & 0o077) != 0 {
                    fs::set_permissions(dir, fs::Permissions::from_mode(0o700))
                        .map_err(|_| ())?;
                    let after = fs::symlink_metadata(dir).map_err(|_| ())?;
                    if after.file_type().is_symlink()
                        || !after.file_type().is_dir()
                        || after.uid() != euid
                        || (after.permissions().mode() & 0o077) != 0
                    {
                        return Err(());
                    }
                }
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            #[cfg(unix)]
            {
                use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
                let mut builder = fs::DirBuilder::new();
                builder.mode(0o700);
                match builder.create(dir) {
                    Ok(()) => {}
                    Err(ce) if ce.kind() == std::io::ErrorKind::AlreadyExists => {}
                    Err(_) => return Err(()),
                }
                let after = fs::symlink_metadata(dir).map_err(|_| ())?;
                if after.file_type().is_symlink()
                    || !after.file_type().is_dir()
                    || after.uid() != euid
                    || (after.permissions().mode() & 0o077) != 0
                {
                    return Err(());
                }
            }
            #[cfg(not(unix))]
            {
                match fs::create_dir(dir) {
                    Ok(()) => {}
                    Err(ce) if ce.kind() == std::io::ErrorKind::AlreadyExists => {
                        let after = fs::symlink_metadata(dir).map_err(|_| ())?;
                        if after.file_type().is_symlink() || !after.file_type().is_dir() {
                            return Err(());
                        }
                    }
                    Err(_) => return Err(()),
                }
            }
        }
        Err(_) => return Err(()),
    }
    Ok(())
}

fn ensure_owner_non_world_writable_dir(dir: &Path) -> Result<(), ()> {
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(());
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::{MetadataExt, PermissionsExt};
                let euid = current_euid_u32().ok_or(())?;
                if meta.uid() != euid || (meta.permissions().mode() & 0o022) != 0 {
                    return Err(());
                }
            }
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => ensure_private_key_dir(dir),
        Err(_) => Err(()),
    }
}

fn load_or_init_cache_key_at(key_path: &Path, require_0700_dir: bool) -> Option<[u8; 32]> {
    if let Some(existing) = read_verified_key_file(key_path) {
        return Some(existing);
    }
    let parent = key_path.parent()?;
    if require_0700_dir {
        ensure_private_key_dir(parent).ok()?;
    } else {
        ensure_owner_non_world_writable_dir(parent).ok()?;
    }
    let fresh = generate_csprng_key_32();
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
        opts.custom_flags(kikkoscript::platform_o_nofollow());
    }
    match opts.open(key_path) {
        Ok(mut f) => {
            if f.write_all(&fresh).is_ok() && f.sync_all().is_ok() {
                Some(fresh)
            } else {
                let _ = fs::remove_file(key_path);
                None
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => read_verified_key_file(key_path),
        Err(_) => None,
    }
}

fn local_cache_auth_key_with_env_and_fallback(
    xdg_cache_home: Option<&OsStr>,
    home: Option<&OsStr>,
    explicit_cache_base: Option<&Path>,
) -> [u8; 32] {
    if let Some(key_path) = xdg_cache_key_path(xdg_cache_home) {
        if let Some(key) = load_or_init_cache_key_at(&key_path, true) {
            return key;
        }
    }
    if let Some(key_path) = home_cache_key_path(home) {
        if let Some(key) = load_or_init_cache_key_at(&key_path, true) {
            return key;
        }
    }
    if let Some(base) = explicit_cache_base {
        if let Some(key) = load_or_init_cache_key_at(&base.join("cache.key"), false) {
            return key;
        }
        #[cfg(unix)]
        if let Some(euid) = current_euid_u32() {
            let private_sub = base.join(format!(".kikkoscript-key-{}", euid));
            if let Some(key) = load_or_init_cache_key_at(&private_sub.join("cache.key"), true) {
                return key;
            }
        }
    }
    ephemeral_cache_key()
}

fn read_existing_cache_auth_key_with_env_and_fallback(
    xdg_cache_home: Option<&OsStr>,
    home: Option<&OsStr>,
    explicit_cache_base: Option<&Path>,
) -> Option<[u8; 32]> {
    if let Some(key_path) = xdg_cache_key_path(xdg_cache_home) {
        if let Some(key) = read_verified_key_file(&key_path) {
            return Some(key);
        }
    }
    if let Some(key_path) = home_cache_key_path(home) {
        if let Some(key) = read_verified_key_file(&key_path) {
            return Some(key);
        }
    }
    if let Some(base) = explicit_cache_base {
        if let Some(key) = read_verified_key_file(&base.join("cache.key")) {
            return Some(key);
        }
        #[cfg(unix)]
        if let Some(euid) = current_euid_u32() {
            let private_sub = base.join(format!(".kikkoscript-key-{}", euid));
            if let Some(key) = read_verified_key_file(&private_sub.join("cache.key")) {
                return Some(key);
            }
        }
    }
    EPHEMERAL_CACHE_KEY.get().copied()
}

/// Read-only lookup of an existing user-private 32-byte HMAC authentication key
/// stored outside any workspace (`$XDG_CACHE_HOME/kikkoscript/cache.key`,
/// `$HOME/.cache/kikkoscript/cache.key`, or an explicit `--cache-dir` /
/// `KK_CACHE_DIR` fallback base), falling back only to an already-initialized
/// in-process ephemeral key. Never creates directories or writes `cache.key`,
/// so checkout-seal verification stays strictly read-only under `--no-cache`
/// and `--sandbox`.
pub(crate) fn read_existing_cache_auth_key_with_fallback(
    explicit_cache_base: Option<&Path>,
) -> Option<[u8; 32]> {
    let xdg = std::env::var_os("XDG_CACHE_HOME");
    let home = std::env::var_os("HOME");
    read_existing_cache_auth_key_with_env_and_fallback(
        xdg.as_deref(),
        home.as_deref(),
        explicit_cache_base,
    )
}

/// Loads or lazily initializes the user-private 32-byte HMAC authentication key
/// stored outside any workspace at `$XDG_CACHE_HOME/kikkoscript/cache.key`
/// (falling back to `$HOME/.cache/kikkoscript/cache.key`, then an explicit
/// writable `--cache-dir` / `KK_CACHE_DIR` base when `$HOME` is read-only, and
/// finally a per-process ephemeral CSPRNG key if no private directory is
/// available/safe).
pub(crate) fn local_cache_auth_key_with_fallback(explicit_cache_base: Option<&Path>) -> [u8; 32] {
    let xdg = std::env::var_os("XDG_CACHE_HOME");
    let home = std::env::var_os("HOME");
    local_cache_auth_key_with_env_and_fallback(xdg.as_deref(), home.as_deref(), explicit_cache_base)
}

/// Convenience wrapper without an explicit external cache base fallback.
#[cfg(test)]
pub(crate) fn local_cache_auth_key() -> [u8; 32] {
    local_cache_auth_key_with_fallback(None)
}

fn path_contains_nul(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        path.as_os_str().as_bytes().contains(&0)
    }
    #[cfg(not(unix))]
    {
        path.as_os_str().to_string_lossy().as_bytes().contains(&0)
    }
}

fn is_16_lower_hex(s: &OsStr) -> bool {
    let Some(text) = s.to_str() else {
        return false;
    };
    text.len() == 16 && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Computes a deterministic 16-hex SHA-256 namespace derived from the
/// canonical `lock_root` path so sharing one external cache directory across
/// multiple repositories never collides.
pub(crate) fn repo_cache_namespace(lock_root: &Path) -> String {
    let clean = strip_trailing_slashes(lock_root);
    let canonical = fs::canonicalize(&clean).unwrap_or(clean);
    let mut h = Sha256::new();
    h.update(b"umibudo-cache-repo-v1\0");
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        h.update(canonical.as_os_str().as_bytes());
    }
    #[cfg(not(unix))]
    {
        h.update(canonical.to_string_lossy().as_bytes());
    }
    let digest = h.finalize_bytes();
    let mut out = String::with_capacity(16);
    for b in &digest[..8] {
        use std::fmt::Write as _;
        let _ = write!(out, "{:02x}", b);
    }
    out
}

/// Validates a user-supplied cache base directory (`--cache-dir` or
/// `KK_CACHE_DIR`), rejecting empty paths, NUL bytes, `..` traversal, leaf
/// symlinks, non-directory files, and relative intermediate symlinks while
/// tolerating OS ancestor symlinks on absolute paths and allowing non-existent
/// leaf/tail directories to be created lazily on write.
fn validate_cache_base_dir(
    label: &str,
    dir: &Path,
    cwd_override: Option<&Path>,
) -> Result<PathBuf, String> {
    if dir.as_os_str().is_empty() {
        return Err(format!(
            "Invalid directory '' for `{}`: path cannot be empty",
            label
        ));
    }
    if path_contains_nul(dir) {
        return Err(format!(
            "Invalid directory '{}' for `{}`: path contains NUL byte",
            dir.display(),
            label
        ));
    }
    if dir.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(format!(
            "Invalid directory '{}' for `{}`: parent directory traversal (`..`) is forbidden",
            dir.display(),
            label
        ));
    }

    let clean = strip_trailing_slashes(dir);
    if !clean.is_absolute() {
        let cwd = match cwd_override {
            Some(p) => p.to_path_buf(),
            None => std::env::current_dir().map_err(|err| {
                format!(
                    "Invalid directory '{}' for `{}`: unable to resolve current working directory: {}",
                    dir.display(),
                    label,
                    err
                )
            })?,
        };
        let mut cur = fs::canonicalize(&cwd).map_err(|err| {
            format!(
                "Invalid directory '{}' for `{}`: unable to canonicalize current working directory: {}",
                dir.display(),
                label,
                err
            )
        })?;
        let mut hit_missing = false;
        for comp in clean.components() {
            match comp {
                Component::CurDir => {}
                Component::Normal(seg) => {
                    cur.push(seg);
                    if !hit_missing {
                        match fs::symlink_metadata(&cur) {
                            Ok(meta) => {
                                if meta.file_type().is_symlink() {
                                    return Err(format!(
                                        "Invalid directory '{}' for `{}`: symlink component `{}` is forbidden",
                                        dir.display(),
                                        label,
                                        cur.display()
                                    ));
                                }
                                if !meta.is_dir() {
                                    return Err(format!(
                                        "Invalid directory '{}' for `{}`: `{}` is not a directory",
                                        dir.display(),
                                        label,
                                        cur.display()
                                    ));
                                }
                            }
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                                hit_missing = true;
                            }
                            Err(err) => {
                                return Err(format!(
                                    "Invalid directory '{}' for `{}`: {}",
                                    dir.display(),
                                    label,
                                    err
                                ));
                            }
                        }
                    }
                }
                Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                    return Err(format!(
                        "Invalid directory '{}' for `{}`: disallowed path component",
                        dir.display(),
                        label
                    ));
                }
            }
        }
        return Ok(cur);
    }

    match fs::symlink_metadata(&clean) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "Invalid directory '{}' for `{}`: path cannot be a symlink",
                    dir.display(),
                    label
                ));
            }
            if !meta.is_dir() {
                return Err(format!(
                    "Invalid directory '{}' for `{}`: path is not a directory",
                    dir.display(),
                    label
                ));
            }
            let canon = fs::canonicalize(&clean).map_err(|err| {
                format!(
                    "Invalid directory '{}' for `{}`: unable to canonicalize: {}",
                    dir.display(),
                    label,
                    err
                )
            })?;
            let canon_meta = fs::symlink_metadata(&canon).map_err(|err| {
                format!(
                    "Invalid directory '{}' for `{}`: canonical target unavailable: {}",
                    dir.display(),
                    label,
                    err
                )
            })?;
            if canon_meta.file_type().is_symlink() || !canon_meta.is_dir() {
                return Err(format!(
                    "Invalid directory '{}' for `{}`: canonical target is not a directory",
                    dir.display(),
                    label
                ));
            }
            Ok(canon)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let mut anc = clean.clone();
            let mut missing_tail: Vec<OsString> = Vec::new();
            while anc.file_name().is_some() {
                match fs::symlink_metadata(&anc) {
                    Ok(_) => break,
                    Err(ne) if ne.kind() == std::io::ErrorKind::NotFound => {
                        if let Some(name) = anc.file_name() {
                            missing_tail.push(name.to_os_string());
                        }
                        anc.pop();
                    }
                    Err(err) => {
                        return Err(format!(
                            "Invalid directory '{}' for `{}`: {}",
                            dir.display(),
                            label,
                            err
                        ));
                    }
                }
            }
            let anc_meta = fs::metadata(&anc).map_err(|err| {
                format!(
                    "Invalid directory '{}' for `{}`: {}",
                    dir.display(),
                    label,
                    err
                )
            })?;
            if !anc_meta.is_dir() {
                return Err(format!(
                    "Invalid directory '{}' for `{}`: ancestor `{}` is not a directory",
                    dir.display(),
                    label,
                    anc.display()
                ));
            }
            let mut resolved = fs::canonicalize(&anc).map_err(|err| {
                format!(
                    "Invalid directory '{}' for `{}`: unable to canonicalize ancestor: {}",
                    dir.display(),
                    label,
                    err
                )
            })?;
            for seg in missing_tail.into_iter().rev() {
                resolved.push(seg);
            }
            Ok(resolved)
        }
        Err(err) => Err(format!(
            "Invalid directory '{}' for `{}`: {}",
            dir.display(),
            label,
            err
        )),
    }
}

/// Validates an absolute environment directory candidate (`XDG_CACHE_HOME` or
/// `HOME`): must be non-empty, absolute, free of NUL bytes and `..` segments,
/// and not a leaf symlink or non-directory file. Returns `None` so invalid
/// ambient values fail closed or fall through cleanly.
fn validate_absolute_env_dir(label: &str, dir: &Path) -> Option<PathBuf> {
    if dir.as_os_str().is_empty() || !dir.is_absolute() || path_contains_nul(dir) {
        return None;
    }
    if dir.components().any(|c| matches!(c, Component::ParentDir)) {
        return None;
    }
    validate_cache_base_dir(label, dir, None).ok()
}

/// Validates an `XDG_CACHE_HOME` candidate per XDG Base Directory rules:
/// must be non-empty, absolute, free of NUL bytes and `..` segments, and not
/// a leaf symlink or non-directory file. Returns `None` so invalid/relative
/// ambient `XDG_CACHE_HOME` values fall through cleanly to the fallback cache.
fn validate_xdg_cache_base(dir: &Path) -> Option<PathBuf> {
    validate_absolute_env_dir("XDG_CACHE_HOME", dir)
}

/// Validates an explicit `--cache-dir` CLI flag value upfront (even when
/// executing a standalone `.kk` script) so invalid paths fail immediately.
pub(crate) fn validate_cache_dir_flag(dir: &Path) -> Result<PathBuf, String> {
    validate_cache_base_dir("--cache-dir", dir, None)
}

/// Controls how ambient `KK_CACHE_DIR` is resolved when locating the fallback
/// checkout-seal `cache.key` base directory (separate from whether bytecode or
/// check caching is enabled).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum KeyBasePolicy {
    /// Validate explicit `--cache-dir` or ambient `KK_CACHE_DIR` strictly,
    /// failing closed on symlinks, `..` traversal, or non-directories.
    Strict,
    /// Consult a validated ambient `KK_CACHE_DIR` for checkout-seal key lookup
    /// (used under `--no-cache` and `--sandbox` where bytecode caching is
    /// disabled) while cleanly ignoring invalid or symlinked ambient values.
    BestEffortEnv,
}

/// Resolves an optional explicit external cache base directory (`--cache-dir`
/// or ambient `KK_CACHE_DIR` according to `policy`) used as a fallback
/// location for `cache.key` when `$HOME` and `$XDG_CACHE_HOME` are read-only
/// or unavailable.
pub(crate) fn resolve_key_base(
    cli_cache_dir: Option<&Path>,
    policy: KeyBasePolicy,
) -> Result<Option<PathBuf>, String> {
    let kk_cache_dir = std::env::var_os("KK_CACHE_DIR");
    resolve_key_base_with_env(cli_cache_dir, policy, kk_cache_dir.as_deref())
}

fn resolve_key_base_with_env(
    cli_cache_dir: Option<&Path>,
    policy: KeyBasePolicy,
    kk_cache_dir: Option<&OsStr>,
) -> Result<Option<PathBuf>, String> {
    if let Some(dir) = cli_cache_dir {
        return validate_cache_dir_flag(dir).map(Some);
    }
    let Some(raw) = kk_cache_dir.filter(|v| !v.is_empty()) else {
        return Ok(None);
    };
    match policy {
        KeyBasePolicy::Strict => {
            validate_cache_base_dir("KK_CACHE_DIR", Path::new(raw), None).map(Some)
        }
        KeyBasePolicy::BestEffortEnv => {
            Ok(validate_cache_base_dir("KK_CACHE_DIR", Path::new(raw), None).ok())
        }
    }
}

/// Resolves an optional explicit external cache base directory (`--cache-dir`
/// or, when `allow_env` is `true`, validated `KK_CACHE_DIR`) used as a
/// fallback location for `cache.key` when `$HOME` and `$XDG_CACHE_HOME` are
/// read-only or unavailable. Fails closed if an explicit `--cache-dir` or
/// `KK_CACHE_DIR` path is invalid or symlinked.
pub(crate) fn resolve_explicit_key_base(
    cli_cache_dir: Option<&Path>,
    allow_env: bool,
) -> Result<Option<PathBuf>, String> {
    if allow_env {
        resolve_key_base(cli_cache_dir, KeyBasePolicy::Strict)
    } else {
        resolve_key_base_with_env(cli_cache_dir, KeyBasePolicy::Strict, None)
    }
}

#[cfg(test)]
fn resolve_explicit_key_base_with_env(
    cli_cache_dir: Option<&Path>,
    allow_env: bool,
    kk_cache_dir: Option<&OsStr>,
) -> Result<Option<PathBuf>, String> {
    resolve_key_base_with_env(
        cli_cache_dir,
        KeyBasePolicy::Strict,
        if allow_env { kk_cache_dir } else { None },
    )
}

/// Resolved cache directory, its validated base anchor, and optional explicit
/// external base (`--cache-dir` / `KK_CACHE_DIR`) used as a fallback location
/// for `cache.key`.
pub(crate) struct ResolvedCacheDir {
    pub(crate) cache_dir: PathBuf,
    pub(crate) cache_base: PathBuf,
    pub(crate) explicit_key_base: Option<PathBuf>,
}

/// Resolves the persistent cache directory AND optional explicit external base
/// (`--cache-dir` / `KK_CACHE_DIR`) used as a fallback location for `cache.key`
/// when `$HOME` and `$XDG_CACHE_HOME` are read-only or unavailable.
pub(crate) fn resolve_persistent_cache(
    cli_cache_dir: Option<&Path>,
    no_cache: bool,
    lock_root: &Path,
) -> Result<Option<PersistentCache>, String> {
    let kk_cache_dir = std::env::var_os("KK_CACHE_DIR");
    let xdg_cache_home = std::env::var_os("XDG_CACHE_HOME");
    let Some(resolved) = resolve_cache_dir_and_base_with_env(
        cli_cache_dir,
        no_cache,
        lock_root,
        kk_cache_dir.as_deref(),
        xdg_cache_home.as_deref(),
        None,
    )?
    else {
        return Ok(None);
    };
    Ok(Some(PersistentCache::with_cache_dir_and_key_fallback(
        resolved.cache_dir,
        resolved.explicit_key_base.as_deref(),
    )))
}

/// Injectable variant for deterministic unit tests without mutating process
/// environment variables.
#[cfg(test)]
pub(crate) fn resolve_cache_dir_with_env(
    cli_cache_dir: Option<&Path>,
    no_cache: bool,
    lock_root: &Path,
    kk_cache_dir: Option<&OsStr>,
    xdg_cache_home: Option<&OsStr>,
    cwd_override: Option<&Path>,
) -> Result<Option<PathBuf>, String> {
    Ok(resolve_cache_dir_and_base_with_env(
        cli_cache_dir,
        no_cache,
        lock_root,
        kk_cache_dir,
        xdg_cache_home,
        cwd_override,
    )?
    .map(|r| r.cache_dir))
}

/// Resolves the persistent cache directory and its validated base directory
/// for `kk run`, `kk check`, `kk build`, `kk test`, and `kk clean`, returning
/// `Ok(None)` when caching is disabled (`--no-cache`).
///
/// Precedence:
/// 1. `no_cache` -> `Ok(None)` (read/write zero cache files).
/// 2. `cli_cache_dir` (`--cache-dir <DIR>`) -> validated directory namespaced
///    by 16-hex SHA-256 of canonical `lock_root`.
/// 3. Non-empty `KK_CACHE_DIR` -> validated directory namespaced by the same
///    16-hex `lock_root` digest.
/// 4. Valid absolute `XDG_CACHE_HOME` (non-empty, no NUL, no `..`, not a leaf
///    symlink) -> `<XDG_CACHE_HOME>/kikkoscript/umibudo-cache/<repo_hash>`,
///    failing closed if any managed segment under `XDG_CACHE_HOME` is a
///    symlink or non-directory.
/// 5. Fallback -> `<lock_root>/.umibudo/cache`.
pub(crate) fn resolve_cache_dir_and_base_with_env(
    cli_cache_dir: Option<&Path>,
    no_cache: bool,
    lock_root: &Path,
    kk_cache_dir: Option<&OsStr>,
    xdg_cache_home: Option<&OsStr>,
    cwd_override: Option<&Path>,
) -> Result<Option<ResolvedCacheDir>, String> {
    if no_cache {
        if cli_cache_dir.is_some() {
            return Err("Cannot combine `--cache-dir` with `--no-cache`".to_string());
        }
        return Ok(None);
    }

    if let Some(dir) = cli_cache_dir {
        let base = validate_cache_base_dir("--cache-dir", dir, cwd_override)?;
        let namespaced = base.join(repo_cache_namespace(lock_root));
        verify_optional_real_dir(&namespaced)?;
        return Ok(Some(ResolvedCacheDir {
            cache_dir: namespaced,
            cache_base: base.clone(),
            explicit_key_base: Some(base),
        }));
    }

    if let Some(raw) = kk_cache_dir.filter(|v| !v.is_empty()) {
        let base = validate_cache_base_dir("KK_CACHE_DIR", Path::new(raw), cwd_override)?;
        let namespaced = base.join(repo_cache_namespace(lock_root));
        verify_optional_real_dir(&namespaced)?;
        return Ok(Some(ResolvedCacheDir {
            cache_dir: namespaced,
            cache_base: base.clone(),
            explicit_key_base: Some(base),
        }));
    }

    if let Some(raw) = xdg_cache_home.filter(|v| !v.is_empty()) {
        if let Some(xdg_base) = validate_xdg_cache_base(Path::new(raw)) {
            let app_dir = xdg_base.join(XDG_APP_DIR);
            verify_optional_real_dir(&app_dir)?;
            let cache_sub = app_dir.join(XDG_CACHE_SUBDIR);
            verify_optional_real_dir(&cache_sub)?;
            let namespaced = cache_sub.join(repo_cache_namespace(lock_root));
            verify_optional_real_dir(&namespaced)?;
            return Ok(Some(ResolvedCacheDir {
                cache_dir: namespaced,
                cache_base: xdg_base,
                explicit_key_base: None,
            }));
        }
    }

    let clean_root = strip_trailing_slashes(lock_root);
    Ok(Some(ResolvedCacheDir {
        cache_dir: clean_root.join(UMIBUDO_DIR).join(CACHE_SUBDIR),
        cache_base: clean_root,
        explicit_key_base: None,
    }))
}

pub(crate) fn verify_optional_real_dir(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(format!(
                    "Security error: `{}` must be a real directory (not a symlink)",
                    path.display()
                ));
            }
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!(
            "Security error: could not inspect `{}`: {}",
            path.display(),
            e
        )),
    }
}

/// Verifies that the cache directory anchor and every managed segment down to
/// `cache_dir` are real non-symlink directories (or absent).
pub(crate) fn verify_cache_dir_no_symlinks(cache_dir: &Path) -> Result<(), String> {
    let clean = strip_trailing_slashes(cache_dir);
    let (anchor, subpath) = split_cache_anchor(&clean);
    verify_optional_real_dir(&anchor)?;
    let mut cur = anchor;
    for seg in subpath {
        cur.push(seg);
        verify_optional_real_dir(&cur)?;
    }
    Ok(())
}

/// Splits a cache root directory into `(anchor, subpath)` so every segment in
/// `subpath` (from `anchor` down to `cache_dir`) is verified against symlinks
/// on every load and created step-by-step via [`ensure_real_dir`] on store.
fn split_cache_anchor(cache_dir: &Path) -> (PathBuf, Vec<OsString>) {
    let clean = strip_trailing_slashes(cache_dir);
    let mut cur = clean.clone();
    let mut tail_rev: Vec<OsString> = Vec::new();

    // Walk up through any components that do not exist yet.
    while cur.file_name().is_some() {
        match fs::symlink_metadata(&cur) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if let Some(name) = cur.file_name() {
                    tail_rev.push(name.to_os_string());
                }
                cur.pop();
            }
            _ => break,
        }
    }

    // Always include at least the leaf segment when present so leaf symlinks
    // are refused even when `cache_dir` already exists on disk.
    if tail_rev.is_empty() && cur.file_name().is_some() {
        if let Some(name) = cur.file_name() {
            tail_rev.push(name.to_os_string());
        }
        cur.pop();
    }

    // Also keep known multi-segment cache suffixes (`.umibudo/cache` and
    // `kikkoscript/umibudo-cache/<16-hex>`) inside `subpath` so swapping an
    // intermediate cache directory for a symlink after initial creation is
    // still detected on every read and write.
    let min_checked_segments = {
        let mut names: Vec<&OsStr> = Vec::new();
        let mut probe = clean.as_path();
        for _ in 0..3 {
            if let Some(n) = probe.file_name() {
                names.push(n);
                match probe.parent() {
                    Some(p) => probe = p,
                    None => break,
                }
            } else {
                break;
            }
        }
        if names.len() >= 3
            && is_16_lower_hex(names[0])
            && names[1] == OsStr::new(XDG_CACHE_SUBDIR)
            && names[2] == OsStr::new(XDG_APP_DIR)
        {
            3
        } else if names.len() >= 2
            && names[0] == OsStr::new(CACHE_SUBDIR)
            && names[1] == OsStr::new(UMIBUDO_DIR)
        {
            2
        } else {
            1
        }
    };

    while tail_rev.len() < min_checked_segments && cur.file_name().is_some() {
        if let Some(name) = cur.file_name() {
            tail_rev.push(name.to_os_string());
        }
        cur.pop();
    }

    tail_rev.reverse();
    (cur, tail_rev)
}

/// Cached result of statically checking and linting a package module tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckCacheEntry {
    pub rendered_type: String,
    pub unhandled_effects: Vec<String>,
    pub warnings: Vec<(String, DiagnosticInfo)>,
}

/// Cached passing pure-test verdicts together with the exact set of callable
/// `test-*` functions observed during pure module initialization so warm
/// filtered runs skip non-callable `test-*` bindings identically to cold runs.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TestVerdictCacheEntry {
    pub passed: BTreeSet<String>,
    pub callable: BTreeSet<String>,
}

/// Cached static purity classification for a compiled test module tree,
/// indicating whether module initialization is pure and mutation-free
/// (`init_pure`) and which discovered `test-*` functions have pure signatures
/// (at most `Condition` / `Warning`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestPurityCacheEntry {
    pub init_pure: bool,
    pub pure_fns: BTreeSet<String>,
}

/// Persistent on-disk cache rooted at `<lock_root>/.umibudo/cache/` or an
/// explicit external cache directory, cryptographically authenticated with a
/// user-private local HMAC-SHA256 key stored outside the workspace so
/// attacker-shipped cache files cannot poison `kk run`, `kk build`, or `kk check`.
#[derive(Debug, Clone)]
pub struct PersistentCache {
    anchor: PathBuf,
    subpath: Vec<OsString>,
    cache_dir: PathBuf,
    auth_key: [u8; 32],
}

impl PersistentCache {
    #[cfg(test)]
    pub fn new(lock_root: PathBuf) -> Self {
        let anchor = strip_trailing_slashes(&lock_root);
        let cache_dir = anchor.join(UMIBUDO_DIR).join(CACHE_SUBDIR);
        Self {
            anchor,
            subpath: vec![OsString::from(UMIBUDO_DIR), OsString::from(CACHE_SUBDIR)],
            cache_dir,
            auth_key: local_cache_auth_key(),
        }
    }

    /// Creates a persistent cache rooted directly at `cache_dir`, verifying
    /// and creating missing directory segments step-by-step without symlink
    /// traversal.
    #[allow(dead_code)]
    pub fn with_cache_dir(cache_dir: PathBuf) -> Self {
        Self::with_cache_dir_and_key_fallback(cache_dir, None)
    }

    /// Creates a persistent cache rooted directly at `cache_dir` with an
    /// optional explicit external cache base (`--cache-dir` / `KK_CACHE_DIR`)
    /// used to store `cache.key` when `$HOME` and `$XDG_CACHE_HOME` are
    /// read-only or unavailable.
    pub fn with_cache_dir_and_key_fallback(
        cache_dir: PathBuf,
        explicit_key_base: Option<&Path>,
    ) -> Self {
        let clean = strip_trailing_slashes(&cache_dir);
        let (anchor, subpath) = split_cache_anchor(&clean);
        Self {
            anchor,
            subpath,
            cache_dir: clean,
            auth_key: local_cache_auth_key_with_fallback(explicit_key_base),
        }
    }

    /// Returns the active cache root directory path.
    pub fn cache_dir(&self) -> &Path {
        &self.cache_dir
    }

    /// Formats a 32-byte [`ModuleId`] as lowercase 64-character hex.
    pub fn id_hex(id: ModuleId) -> String {
        let mut out = String::with_capacity(64);
        for b in id.0 {
            use std::fmt::Write as _;
            let _ = write!(out, "{:02x}", b);
        }
        out
    }

    /// Computes a deterministic bottom-up content-addressed [`ModuleId`] for
    /// an entire [`Module`] tree, mixing CLI version, bytecode version,
    /// compiler edition, macro policy, and arbitrary caller `extra_fingerprint`
    /// bytes (such as bound host globals or strict-effect mode).
    pub fn compute_module_tree_key(
        module: &Module,
        edition: Edition,
        allow_user_macros: bool,
        extra_fingerprint: &[u8],
    ) -> ModuleId {
        let mut env_hasher = Sha256::new();
        env_hasher.update(b"umibudo-cache-v2\0");
        env_hasher.update(env!("CARGO_PKG_VERSION").as_bytes());
        env_hasher.update(&[0u8]);
        env_hasher.update(&BYTECODE_VERSION.to_le_bytes());
        env_hasher.update(edition.as_str().as_bytes());
        env_hasher.update(&[0u8]);
        env_hasher.update(&kikkoscript::builtin_stdlib_fingerprint());
        env_hasher.update(extra_fingerprint);
        let env_fp = env_hasher.finalize_bytes();

        compute_module_node_id(module, allow_user_macros, &env_fp, false)
    }

    fn verify_cache_dir_not_symlink(&self) -> Result<(), String> {
        verify_optional_real_dir(&self.anchor)?;
        let mut cur = self.anchor.clone();
        for seg in &self.subpath {
            cur.push(seg);
            verify_optional_real_dir(&cur)?;
        }
        Ok(())
    }

    fn subdir_path(&self, kind: &str) -> PathBuf {
        self.cache_dir().join(kind)
    }

    fn ensure_safe_subdir(&self, kind: &str) -> Result<PathBuf, String> {
        self.verify_cache_dir_not_symlink()?;
        let mut cur = self.anchor.clone();
        if self.subpath.is_empty() {
            ensure_real_dir(&cur)?;
        } else {
            for seg in &self.subpath {
                cur.push(seg);
                ensure_real_dir(&cur)?;
            }
        }
        cur.push(kind);
        ensure_real_dir(&cur)?;
        Ok(cur)
    }

    /// Loads a previously cached static check entry if present, HMAC-verified
    /// against this user's private local cache key, and schema-valid.
    /// Returns `None` on cache miss or any authenticity/integrity mismatch.
    pub fn load_check(&self, key: ModuleId) -> Option<CheckCacheEntry> {
        self.verify_cache_dir_not_symlink().ok()?;
        let sub = self.subdir_path(CHECK_DIR);
        let sub_meta = fs::symlink_metadata(&sub).ok()?;
        if sub_meta.file_type().is_symlink() || !sub_meta.file_type().is_dir() {
            return None;
        }
        let key_hex = Self::id_hex(key);
        let file_path = sub.join(format!("{}.ii", key_hex));
        let raw = read_regular_nofollow_bounded(&file_path, MAX_CHECK_CACHE_BYTES + 128).ok()?;
        let text = String::from_utf8(raw).ok()?;
        let (first_line, payload) = text.split_once('\n')?;
        let mac_hex = first_line.strip_prefix(CHECK_MAC_PREFIX)?;
        let stored_mac = hex_decode_32(mac_hex)?;
        let expected_mac = hmac_sha256(
            &self.auth_key,
            &[b"umibudo-check-v1\0", key_hex.as_bytes(), b"\0", payload.as_bytes()],
        );
        if !ct_eq(&stored_mac, &expected_mac) {
            return None;
        }
        let val = ii::parse(payload).ok()?;
        decode_check_entry(&val)
    }

    /// Persists a static check entry atomically in HMAC-authenticated `.ii` format.
    pub fn store_check(&self, key: ModuleId, entry: &CheckCacheEntry) -> Result<(), String> {
        let sub = self.ensure_safe_subdir(CHECK_DIR)?;
        let key_hex = Self::id_hex(key);
        let file_path = sub.join(format!("{}.ii", key_hex));
        let val = encode_check_entry(entry);
        let rendered = ii::stringify_pretty(&val);
        let mac = hmac_sha256(
            &self.auth_key,
            &[b"umibudo-check-v1\0", key_hex.as_bytes(), b"\0", rendered.as_bytes()],
        );
        let mut out = String::with_capacity(CHECK_MAC_PREFIX.len() + 65 + rendered.len());
        out.push_str(CHECK_MAC_PREFIX);
        out.push_str(&hex_encode_32(&mac));
        out.push('\n');
        out.push_str(&rendered);
        write_atomic_no_symlink(&file_path, out.as_bytes())
    }

    /// Loads a locally HMAC-authenticated, verified `.kkb` v2 [`HostBytecode`]
    /// from `<cache_root>/kkb/`. Returns `None` on cache miss, symlink,
    /// missing/invalid HMAC, or SHA-256/verifier failure.
    pub fn load_bytecode(&self, key: ModuleId, untrusted: bool) -> Option<HostBytecode> {
        self.verify_cache_dir_not_symlink().ok()?;
        let sub = self.subdir_path(KKB_DIR);
        let sub_meta = fs::symlink_metadata(&sub).ok()?;
        if sub_meta.file_type().is_symlink() || !sub_meta.file_type().is_dir() {
            return None;
        }
        let key_hex = Self::id_hex(key);
        let file_path = sub.join(format!("{}.kkb", key_hex));
        let raw = read_regular_nofollow_bounded(
            &file_path,
            MAX_BYTECODE_BYTES.saturating_add(KKB_CACHE_HEADER_LEN),
        )
        .ok()?;
        if raw.len() < KKB_CACHE_HEADER_LEN || &raw[..KKB_CACHE_MAGIC.len()] != KKB_CACHE_MAGIC {
            return None;
        }
        let mut stored_mac = [0u8; 32];
        stored_mac.copy_from_slice(&raw[KKB_CACHE_MAGIC.len()..KKB_CACHE_HEADER_LEN]);
        let payload = &raw[KKB_CACHE_HEADER_LEN..];
        let expected_mac = hmac_sha256(
            &self.auth_key,
            &[b"umibudo-kkb-v1\0", key_hex.as_bytes(), b"\0", payload],
        );
        if !ct_eq(&stored_mac, &expected_mac) {
            return None;
        }
        if untrusted {
            HostBytecode::from_bytes_untrusted(payload).ok()
        } else {
            HostBytecode::from_bytes(payload).ok()
        }
    }

    /// Persists HMAC-authenticated `.kkb` v2 bytecode atomically under `<cache_root>/kkb/`.
    pub fn store_bytecode(&self, key: ModuleId, bc: &HostBytecode) -> Result<(), String> {
        let sub = self.ensure_safe_subdir(KKB_DIR)?;
        let key_hex = Self::id_hex(key);
        let file_path = sub.join(format!("{}.kkb", key_hex));
        let bytes = bc.to_bytes().map_err(|e| e.to_string())?;
        let mac = hmac_sha256(
            &self.auth_key,
            &[b"umibudo-kkb-v1\0", key_hex.as_bytes(), b"\0", &bytes],
        );
        let mut out = Vec::with_capacity(KKB_CACHE_HEADER_LEN + bytes.len());
        out.extend_from_slice(KKB_CACHE_MAGIC);
        out.extend_from_slice(&mac);
        out.extend_from_slice(&bytes);
        write_atomic_no_symlink(&file_path, &out)
    }

    /// Computes a deterministic content-addressed key for pure-test verdict
    /// caching strictly over the full transitive implementation content hash
    /// (never `InterfaceHash`), execution limits, edition, runtime/bytecode
    /// versions, built-in stdlib fingerprint, and test harness metadata.
    pub fn compute_test_verdict_key(
        module: &Module,
        edition: Edition,
        harness_fp: &str,
        step_budget: usize,
        max_frames: usize,
        memory_budget: usize,
    ) -> ModuleId {
        let mut h = Sha256::new();
        h.update(b"umibudo-test-v1\0");
        h.update(&kikkoscript::builtin_stdlib_fingerprint());
        h.update(&(step_budget as u64).to_le_bytes());
        h.update(&(max_frames as u64).to_le_bytes());
        h.update(&(memory_budget as u64).to_le_bytes());
        h.update(&(harness_fp.len() as u64).to_le_bytes());
        h.update(harness_fp.as_bytes());
        let extra = h.finalize_bytes();
        Self::compute_module_tree_key(module, edition, true, &extra)
    }

    /// Computes a deterministic key for static test-purity metadata over the
    /// full transitive implementation content hash, edition, built-in stdlib
    /// fingerprint, and test harness metadata.
    pub fn compute_test_purity_key(
        module: &Module,
        edition: Edition,
        harness_fp: &str,
    ) -> ModuleId {
        let mut h = Sha256::new();
        h.update(b"umibudo-test-purity-v1\0");
        h.update(&kikkoscript::builtin_stdlib_fingerprint());
        h.update(&(harness_fp.len() as u64).to_le_bytes());
        h.update(harness_fp.as_bytes());
        let extra = h.finalize_bytes();
        Self::compute_module_tree_key(module, edition, true, &extra)
    }

    /// Loads HMAC-authenticated passing pure-test verdicts under
    /// `<cache_root>/test/<key>.ii`. Returns `None` on cache miss, symlink,
    /// HMAC mismatch, or malformed payload.
    pub fn load_test_verdicts(&self, key: ModuleId) -> Option<TestVerdictCacheEntry> {
        self.verify_cache_dir_not_symlink().ok()?;
        let sub = self.subdir_path(TEST_DIR);
        let sub_meta = fs::symlink_metadata(&sub).ok()?;
        if sub_meta.file_type().is_symlink() || !sub_meta.file_type().is_dir() {
            return None;
        }
        let key_hex = Self::id_hex(key);
        let file_path = sub.join(format!("{}.ii", key_hex));
        let raw = read_regular_nofollow_bounded(&file_path, MAX_TEST_CACHE_BYTES + 128).ok()?;
        let text = String::from_utf8(raw).ok()?;
        let (first_line, payload) = text.split_once('\n')?;
        let mac_hex = first_line.strip_prefix(TEST_MAC_PREFIX)?;
        let stored_mac = hex_decode_32(mac_hex)?;
        let expected_mac = hmac_sha256(
            &self.auth_key,
            &[
                b"umibudo-test-v1\0",
                key_hex.as_bytes(),
                b"\0",
                payload.as_bytes(),
            ],
        );
        if !ct_eq(&stored_mac, &expected_mac) {
            return None;
        }
        let val = ii::parse(payload).ok()?;
        decode_test_verdicts(&val)
    }

    /// Persists HMAC-authenticated passing pure-test verdicts atomically under
    /// `<cache_root>/test/<key>.ii`.
    pub fn store_test_verdicts(
        &self,
        key: ModuleId,
        entry: &TestVerdictCacheEntry,
    ) -> Result<(), String> {
        let sub = self.ensure_safe_subdir(TEST_DIR)?;
        let key_hex = Self::id_hex(key);
        let file_path = sub.join(format!("{}.ii", key_hex));
        let val = encode_test_verdicts(entry);
        let rendered = ii::stringify_pretty(&val);
        let mac = hmac_sha256(
            &self.auth_key,
            &[
                b"umibudo-test-v1\0",
                key_hex.as_bytes(),
                b"\0",
                rendered.as_bytes(),
            ],
        );
        let mut out = String::with_capacity(TEST_MAC_PREFIX.len() + 65 + rendered.len());
        out.push_str(TEST_MAC_PREFIX);
        out.push_str(&hex_encode_32(&mac));
        out.push('\n');
        out.push_str(&rendered);
        if out.len() > MAX_TEST_CACHE_BYTES + 128 {
            return Err(format!(
                "Test verdict cache entry ({} bytes) exceeds maximum size ({} bytes)",
                out.len(),
                MAX_TEST_CACHE_BYTES + 128
            ));
        }
        write_atomic_no_symlink(&file_path, out.as_bytes())
    }

    /// Loads HMAC-authenticated static test-purity metadata under
    /// `<cache_root>/test/purity-<key>.ii`.
    pub fn load_test_purity(&self, key: ModuleId) -> Option<TestPurityCacheEntry> {
        self.verify_cache_dir_not_symlink().ok()?;
        let sub = self.subdir_path(TEST_DIR);
        let sub_meta = fs::symlink_metadata(&sub).ok()?;
        if sub_meta.file_type().is_symlink() || !sub_meta.file_type().is_dir() {
            return None;
        }
        let key_hex = Self::id_hex(key);
        let file_path = sub.join(format!("purity-{}.ii", key_hex));
        let raw = read_regular_nofollow_bounded(&file_path, MAX_TEST_CACHE_BYTES + 128).ok()?;
        let text = String::from_utf8(raw).ok()?;
        let (first_line, payload) = text.split_once('\n')?;
        let mac_hex = first_line.strip_prefix(TEST_PURITY_MAC_PREFIX)?;
        let stored_mac = hex_decode_32(mac_hex)?;
        let expected_mac = hmac_sha256(
            &self.auth_key,
            &[
                b"umibudo-test-purity-v1\0",
                key_hex.as_bytes(),
                b"\0",
                payload.as_bytes(),
            ],
        );
        if !ct_eq(&stored_mac, &expected_mac) {
            return None;
        }
        let val = ii::parse(payload).ok()?;
        decode_test_purity(&val)
    }

    /// Persists HMAC-authenticated static test-purity metadata atomically under
    /// `<cache_root>/test/purity-<key>.ii`.
    pub fn store_test_purity(
        &self,
        key: ModuleId,
        entry: &TestPurityCacheEntry,
    ) -> Result<(), String> {
        let sub = self.ensure_safe_subdir(TEST_DIR)?;
        let key_hex = Self::id_hex(key);
        let file_path = sub.join(format!("purity-{}.ii", key_hex));
        let val = encode_test_purity(entry);
        let rendered = ii::stringify_pretty(&val);
        let mac = hmac_sha256(
            &self.auth_key,
            &[
                b"umibudo-test-purity-v1\0",
                key_hex.as_bytes(),
                b"\0",
                rendered.as_bytes(),
            ],
        );
        let mut out = String::with_capacity(TEST_PURITY_MAC_PREFIX.len() + 65 + rendered.len());
        out.push_str(TEST_PURITY_MAC_PREFIX);
        out.push_str(&hex_encode_32(&mac));
        out.push('\n');
        out.push_str(&rendered);
        if out.len() > MAX_TEST_CACHE_BYTES + 128 {
            return Err(format!(
                "Test purity cache entry ({} bytes) exceeds maximum size ({} bytes)",
                out.len(),
                MAX_TEST_CACHE_BYTES + 128
            ));
        }
        write_atomic_no_symlink(&file_path, out.as_bytes())
    }
}

fn compute_module_node_id(
    module: &Module,
    allow_user_macros: bool,
    env_fp: &[u8],
    as_file_module: bool,
) -> ModuleId {
    let mut dep_ids: Vec<(String, ModuleId)> = module
        .children()
        .iter()
        .map(|child| {
            let name = child.name().unwrap_or_default();
            let cid = compute_module_node_id(child, allow_user_macros, env_fp, true);
            (name, cid)
        })
        .collect();
    dep_ids.sort_by(|a, b| a.0.cmp(&b.0));
    let dep_refs: Vec<(&str, ModuleId)> = dep_ids
        .iter()
        .map(|(n, id)| (n.as_str(), *id))
        .collect();
    let canonical = module.name().unwrap_or_else(|| "<root>".to_string());
    // Include scope isolation flags (`is_isolated_scope` / `is_root_only`) and
    // display path in the node fingerprint so moving a dependency between
    // `[dependencies]` and `[dev-dependencies]` always invalidates cached
    // check/bytecode results and warning file paths stay exact.
    let scope_flags =
        u8::from(module.is_isolated_scope()) | (u8::from(module.is_root_only()) << 1);
    let mut extra = Vec::with_capacity(env_fp.len() + module.source().path_display().len() + 2);
    extra.extend_from_slice(env_fp);
    extra.push(scope_flags);
    extra.push(0);
    extra.extend_from_slice(module.source().path_display().as_bytes());
    ModuleId::compute(
        &canonical,
        module.source().contents.as_bytes(),
        &dep_refs,
        as_file_module,
        allow_user_macros,
        false,
        &extra,
    )
}

fn ensure_real_dir(dir: &Path) -> Result<(), String> {
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(format!(
                    "Security error: `{}` must be a real directory (not a symlink)",
                    dir.display()
                ));
            }
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => match fs::create_dir(dir) {
            Ok(()) => Ok(()),
            Err(ce) if ce.kind() == std::io::ErrorKind::AlreadyExists => {
                let meta = fs::symlink_metadata(dir)
                    .map_err(|err| format!("Could not inspect `{}`: {}", dir.display(), err))?;
                if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                    return Err(format!(
                        "Security error: `{}` must be a real directory (not a symlink)",
                        dir.display()
                    ));
                }
                Ok(())
            }
            Err(err) => Err(format!(
                "Could not create cache directory `{}`: {}",
                dir.display(),
                err
            )),
        },
        Err(e) => Err(format!("Could not inspect `{}`: {}", dir.display(), e)),
    }
}

fn write_atomic_no_symlink(dest: &Path, bytes: &[u8]) -> Result<(), String> {
    write_bytes_atomic_excl(dest, bytes, false)
}

fn kw(name: &str) -> IIValue {
    IIValue::Keyword(name.to_string())
}

fn encode_check_entry(entry: &CheckCacheEntry) -> IIValue {
    let mut root = BTreeMap::new();
    root.insert(kw("schema"), IIValue::Int(CACHE_SCHEMA_VERSION));
    root.insert(kw("type"), IIValue::Str(entry.rendered_type.clone()));
    root.insert(
        kw("effects"),
        IIValue::List(
            entry
                .unhandled_effects
                .iter()
                .map(|e| IIValue::Str(e.clone()))
                .collect(),
        ),
    );
    let warnings_list: Vec<IIValue> = entry
        .warnings
        .iter()
        .map(|(file, w)| {
            let mut wm = BTreeMap::new();
            wm.insert(kw("file"), IIValue::Str(file.clone()));
            wm.insert(kw("message"), IIValue::Str(w.message.clone()));
            wm.insert(
                kw("hint"),
                match &w.hint {
                    Some(h) => IIValue::Some(Box::new(IIValue::Str(h.clone()))),
                    None => IIValue::None,
                },
            );
            wm.insert(kw("start-line"), IIValue::Int(w.range.start_line as i64));
            wm.insert(kw("start-col"), IIValue::Int(w.range.start_col as i64));
            wm.insert(kw("end-line"), IIValue::Int(w.range.end_line as i64));
            wm.insert(kw("end-col"), IIValue::Int(w.range.end_col as i64));
            wm.insert(kw("start-byte"), IIValue::Int(w.range.start_byte as i64));
            wm.insert(kw("end-byte"), IIValue::Int(w.range.end_byte as i64));
            IIValue::Map(wm)
        })
        .collect();
    root.insert(kw("warnings"), IIValue::List(warnings_list));
    IIValue::Map(root)
}

fn decode_check_entry(val: &IIValue) -> Option<CheckCacheEntry> {
    let IIValue::Map(root) = val else {
        return None;
    };
    let IIValue::Int(schema) = root.get(&kw("schema"))? else {
        return None;
    };
    if *schema != CACHE_SCHEMA_VERSION {
        return None;
    }
    let IIValue::Str(rendered_type) = root.get(&kw("type"))? else {
        return None;
    };
    let IIValue::List(eff_vals) = root.get(&kw("effects"))? else {
        return None;
    };
    let mut unhandled_effects = Vec::with_capacity(eff_vals.len());
    for item in eff_vals {
        let IIValue::Str(s) = item else {
            return None;
        };
        unhandled_effects.push(s.clone());
    }
    let IIValue::List(warn_vals) = root.get(&kw("warnings"))? else {
        return None;
    };
    let mut warnings = Vec::with_capacity(warn_vals.len());
    for item in warn_vals {
        let IIValue::Map(wm) = item else {
            return None;
        };
        let IIValue::Str(file) = wm.get(&kw("file"))? else {
            return None;
        };
        let IIValue::Str(message) = wm.get(&kw("message"))? else {
            return None;
        };
        let hint = match wm.get(&kw("hint"))? {
            IIValue::None => None,
            IIValue::Some(inner) => match inner.as_ref() {
                IIValue::Str(h) => Some(h.clone()),
                _ => return None,
            },
            _ => return None,
        };
        let get_usize = |key: &str| -> Option<usize> {
            match wm.get(&kw(key))? {
                IIValue::Int(n) if *n >= 0 => usize::try_from(*n).ok(),
                _ => None,
            }
        };
        let range = TextRange {
            start_line: get_usize("start-line")?,
            start_col: get_usize("start-col")?,
            end_line: get_usize("end-line")?,
            end_col: get_usize("end-col")?,
            start_byte: get_usize("start-byte")?,
            end_byte: get_usize("end-byte")?,
        };
        warnings.push((
            file.clone(),
            DiagnosticInfo {
                message: message.clone(),
                range,
                hint,
                macro_trace: Vec::new(),
            },
        ));
    }

    Some(CheckCacheEntry {
        rendered_type: rendered_type.clone(),
        unhandled_effects,
        warnings,
    })
}

fn encode_test_verdicts(entry: &TestVerdictCacheEntry) -> IIValue {
    let mut root = BTreeMap::new();
    root.insert(kw("schema"), IIValue::Int(TEST_VERDICT_SCHEMA_VERSION));
    root.insert(
        kw("passed"),
        IIValue::List(entry.passed.iter().map(|s| IIValue::Str(s.clone())).collect()),
    );
    root.insert(
        kw("callable"),
        IIValue::List(
            entry
                .callable
                .iter()
                .map(|s| IIValue::Str(s.clone()))
                .collect(),
        ),
    );
    IIValue::Map(root)
}

fn decode_test_verdicts(val: &IIValue) -> Option<TestVerdictCacheEntry> {
    let IIValue::Map(root) = val else {
        return None;
    };
    let IIValue::Int(schema) = root.get(&kw("schema"))? else {
        return None;
    };
    if *schema != TEST_VERDICT_SCHEMA_VERSION {
        return None;
    }
    let IIValue::List(items) = root.get(&kw("passed"))? else {
        return None;
    };
    let mut passed = BTreeSet::new();
    for item in items {
        let IIValue::Str(name) = item else {
            return None;
        };
        passed.insert(name.clone());
    }
    let IIValue::List(callable_items) = root.get(&kw("callable"))? else {
        return None;
    };
    let mut callable = BTreeSet::new();
    for item in callable_items {
        let IIValue::Str(name) = item else {
            return None;
        };
        callable.insert(name.clone());
    }
    Some(TestVerdictCacheEntry { passed, callable })
}

fn encode_test_purity(entry: &TestPurityCacheEntry) -> IIValue {
    let mut root = BTreeMap::new();
    root.insert(kw("schema"), IIValue::Int(TEST_VERDICT_SCHEMA_VERSION));
    root.insert(kw("init-pure"), IIValue::Bool(entry.init_pure));
    root.insert(
        kw("pure-fns"),
        IIValue::List(
            entry
                .pure_fns
                .iter()
                .map(|s| IIValue::Str(s.clone()))
                .collect(),
        ),
    );
    IIValue::Map(root)
}

fn decode_test_purity(val: &IIValue) -> Option<TestPurityCacheEntry> {
    let IIValue::Map(root) = val else {
        return None;
    };
    let IIValue::Int(schema) = root.get(&kw("schema"))? else {
        return None;
    };
    if *schema != TEST_VERDICT_SCHEMA_VERSION {
        return None;
    }
    let IIValue::Bool(init_pure) = root.get(&kw("init-pure"))? else {
        return None;
    };
    let IIValue::List(items) = root.get(&kw("pure-fns"))? else {
        return None;
    };
    let mut pure_fns = BTreeSet::new();
    for item in items {
        let IIValue::Str(name) = item else {
            return None;
        };
        pure_fns.insert(name.clone());
    }
    Some(TestPurityCacheEntry {
        init_pure: *init_pure,
        pure_fns,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use kikkoscript::{Host, ModuleCache, Source};
    use std::sync::atomic::{AtomicUsize, Ordering};

    static TEST_SEQ: AtomicUsize = AtomicUsize::new(0);

    fn temp_root(label: &str) -> PathBuf {
        let id = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "kk_cache_test_{}_{}_{}",
            label,
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn check_and_bytecode_cache_round_trip_and_invalidate() {
        let root = temp_root("roundtrip");
        let cache = PersistentCache::new(root.clone());

        let helper = Module::from_parts(Source::named("@pub { inc }\ninc = x -> x + 1\n", "src/helper.kk"), vec![])
            .with_name("helper");
        let main_mod = Module::from_parts(
            Source::named("use helper.inc\ninc 41\n", "src/main.kk"),
            vec![helper.clone()],
        );

        let key1 = PersistentCache::compute_module_tree_key(&main_mod, Edition::E2026, true, b"check");
        assert!(cache.load_check(key1).is_none());

        let entry = CheckCacheEntry {
            rendered_type: "Int".to_string(),
            unhandled_effects: vec![],
            warnings: vec![(
                "src/main.kk".to_string(),
                DiagnosticInfo {
                    message: "Unused variable `tmp`".to_string(),
                    range: TextRange {
                        start_line: 0,
                        start_col: 0,
                        end_line: 0,
                        end_col: 3,
                        start_byte: 0,
                        end_byte: 3,
                    },
                    hint: Some("prefix with `_`".to_string()),
                    macro_trace: Vec::new(),
                },
            )],
        };
        cache.store_check(key1, &entry).expect("store check");
        assert_eq!(cache.load_check(key1), Some(entry));

        // Modifying a child module changes the content-addressed key immediately.
        let helper_v2 = Module::from_parts(Source::named("@pub { inc }\ninc = x -> x + 2\n", "src/helper.kk"), vec![])
            .with_name("helper");
        let main_v2 = Module::from_parts(
            Source::named("use helper.inc\ninc 41\n", "src/main.kk"),
            vec![helper_v2],
        );
        let key2 = PersistentCache::compute_module_tree_key(&main_v2, Edition::E2026, true, b"check");
        assert_ne!(key1, key2);
        assert!(cache.load_check(key2).is_none());

        // Compile via ModuleCache and persist verified `.kkb` bytecode.
        let mut mod_cache = ModuleCache::new();
        let host = Host::new();
        let bc = host
            .compile_module_bytecode_with_cache(&main_mod, &mut mod_cache)
            .expect("compile with ModuleCache");
        cache.store_bytecode(key1, &bc).expect("store kkb");

        let loaded_bc = cache
            .load_bytecode(key1, false)
            .expect("load verified cached bytecode");
        assert_eq!(
            Host::new().run_bytecode(loaded_bc).unwrap(),
            kikkoscript::Data::Integer(42)
        );

        // Tampering with cached `.kkb` or `.ii` falls back gracefully to `None`.
        let kkb_file = root
            .join(".umibudo/cache/kkb")
            .join(format!("{}.kkb", PersistentCache::id_hex(key1)));
        let mut bad = fs::read(&kkb_file).unwrap();
        let mid = bad.len() / 2;
        bad[mid] ^= 0x55;
        fs::write(&kkb_file, &bad).unwrap();
        assert!(cache.load_bytecode(key1, false).is_none());

        let check_file = root
            .join(".umibudo/cache/check")
            .join(format!("{}.ii", PersistentCache::id_hex(key1)));
        fs::write(&check_file, "{ :broken").unwrap();
        assert!(cache.load_check(key1).is_none());

        let _ = fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
    #[test]
    fn cache_refuses_symlinked_umibudo_cache_dir() {
        use std::os::unix::fs::symlink;
        let root = temp_root("symlink");
        let outside = temp_root("outside");
        fs::create_dir_all(root.join(".umibudo")).unwrap();
        symlink(&outside, root.join(".umibudo/cache")).unwrap();

        let cache = PersistentCache::new(root.clone());
        let key = ModuleId([7u8; 32]);
        let err = cache
            .store_check(
                key,
                &CheckCacheEntry {
                    rendered_type: "Int".to_string(),
                    unhandled_effects: vec![],
                    warnings: vec![],
                },
            )
            .expect_err("symlinked .umibudo/cache must be refused");
        assert!(err.contains("symlink"), "got: {}", err);

        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&outside);
    }

    #[cfg(unix)]
    #[test]
    fn resolve_cache_dir_precedence_namespacing_and_symlink_safety() {
        use std::os::unix::fs::symlink;

        let base = temp_root("resolve_precedence");
        let repo_a = base.join("repo_a");
        let repo_b = base.join("repo_b");
        let cli_dir = base.join("cli_cache");
        let env_dir = base.join("env_cache");
        let xdg_dir = base.join("xdg_cache");
        let real_mount = base.join("real_mount");
        let sub_under_mount = real_mount.join("sub");
        for d in [&repo_a, &repo_b, &cli_dir, &env_dir, &xdg_dir, &sub_under_mount] {
            fs::create_dir_all(d).unwrap();
        }
        let reg_file = base.join("regular_file");
        fs::write(&reg_file, "x").unwrap();
        let sym_leaf = base.join("sym_leaf");
        symlink(&cli_dir, &sym_leaf).unwrap();
        let sym_mount = base.join("sym_mount");
        symlink(&real_mount, &sym_mount).unwrap();

        let hash_a = repo_cache_namespace(&repo_a);
        let hash_b = repo_cache_namespace(&repo_b);
        assert_eq!(hash_a.len(), 16);
        assert_ne!(hash_a, hash_b);

        // 1. `--no-cache` returns `Ok(None)` even when env vars are set, and rejects `--cache-dir`.
        assert_eq!(
            resolve_cache_dir_with_env(
                None,
                true,
                &repo_a,
                Some(env_dir.as_os_str()),
                Some(xdg_dir.as_os_str()),
                None,
            )
            .unwrap(),
            None
        );
        assert!(resolve_cache_dir_with_env(
            Some(&cli_dir),
            true,
            &repo_a,
            None,
            None,
            None,
        )
        .is_err());

        // 2. `--cache-dir` takes precedence over `KK_CACHE_DIR` and `XDG_CACHE_HOME`.
        let canon_cli = fs::canonicalize(&cli_dir).unwrap();
        let from_cli_a = resolve_cache_dir_with_env(
            Some(&cli_dir),
            false,
            &repo_a,
            Some(env_dir.as_os_str()),
            Some(xdg_dir.as_os_str()),
            None,
        )
        .unwrap()
        .unwrap();
        let from_cli_b = resolve_cache_dir_with_env(
            Some(&cli_dir),
            false,
            &repo_b,
            None,
            None,
            None,
        )
        .unwrap()
        .unwrap();
        assert_eq!(from_cli_a, canon_cli.join(&hash_a));
        assert_eq!(from_cli_b, canon_cli.join(&hash_b));
        assert_ne!(from_cli_a, from_cli_b);

        // 3. `KK_CACHE_DIR` beats `XDG_CACHE_HOME`; empty `KK_CACHE_DIR` falls through to `XDG_CACHE_HOME`.
        let canon_env = fs::canonicalize(&env_dir).unwrap();
        let from_kk_env = resolve_cache_dir_with_env(
            None,
            false,
            &repo_a,
            Some(env_dir.as_os_str()),
            Some(xdg_dir.as_os_str()),
            None,
        )
        .unwrap()
        .unwrap();
        assert_eq!(from_kk_env, canon_env.join(&hash_a));

        // 4. Valid absolute `XDG_CACHE_HOME` resolves to `<xdg>/kikkoscript/umibudo-cache/<hash>`.
        let canon_xdg = fs::canonicalize(&xdg_dir).unwrap();
        let from_xdg = resolve_cache_dir_with_env(
            None,
            false,
            &repo_a,
            Some(OsStr::new("")),
            Some(xdg_dir.as_os_str()),
            None,
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            from_xdg,
            canon_xdg
                .join(XDG_APP_DIR)
                .join(XDG_CACHE_SUBDIR)
                .join(&hash_a)
        );

        // Invalid `XDG_CACHE_HOME` (relative, `..`, NUL, or leaf symlink) falls back to `<lock_root>/.umibudo/cache`.
        let fallback_expected = repo_a.join(UMIBUDO_DIR).join(CACHE_SUBDIR);
        for bad_xdg in [
            OsStr::new("relative/xdg"),
            OsStr::new("/tmp/a/../b"),
            OsStr::new("/tmp/a\0b"),
            sym_leaf.as_os_str(),
            reg_file.as_os_str(),
        ] {
            let resolved = resolve_cache_dir_with_env(
                None,
                false,
                &repo_a,
                None,
                Some(bad_xdg),
                None,
            )
            .unwrap()
            .unwrap();
            assert_eq!(resolved, fallback_expected);
        }

        // 5. Fallback when no CLI flag or env vars are set.
        assert_eq!(
            resolve_cache_dir_with_env(None, false, &repo_a, None, None, None)
                .unwrap()
                .unwrap(),
            fallback_expected
        );

        // Validation rules on `--cache-dir` and `KK_CACHE_DIR`:
        // - reject empty, NUL, `..`, leaf symlink (with/without trailing slash), regular file,
        //   and relative intermediate symlinks.
        for bad in [
            PathBuf::from(""),
            PathBuf::from("/tmp/a\0b"),
            cli_dir.join(".."),
            sym_leaf.clone(),
            PathBuf::from(format!("{}/", sym_leaf.display())),
            reg_file.clone(),
        ] {
            assert!(
                resolve_cache_dir_with_env(Some(&bad), false, &repo_a, None, None, None).is_err(),
                "expected error for --cache-dir {}",
                bad.display()
            );
        }
        assert!(resolve_cache_dir_with_env(
            Some(Path::new("sym_mount/sub")),
            false,
            &repo_a,
            None,
            None,
            Some(&base),
        )
        .is_err());
        assert!(resolve_cache_dir_with_env(
            None,
            false,
            &repo_a,
            Some(sym_leaf.as_os_str()),
            None,
            None,
        )
        .is_err());

        // - tolerate OS ancestor symlinks on absolute paths (canonicalized once).
        let canon_sub = fs::canonicalize(&sub_under_mount).unwrap();
        assert_eq!(
            resolve_cache_dir_with_env(
                Some(&sym_mount.join("sub")),
                false,
                &repo_a,
                None,
                None,
                None,
            )
            .unwrap()
            .unwrap(),
            canon_sub.join(&hash_a)
        );

        // - allow non-existent nested cache directory created safely by `PersistentCache::with_cache_dir`.
        let nested_new = base.join("fresh_parent/nested_cache");
        let resolved_new = resolve_cache_dir_with_env(
            Some(&nested_new),
            false,
            &repo_a,
            None,
            None,
            None,
        )
        .unwrap()
        .unwrap();
        let ext_cache = PersistentCache::with_cache_dir(resolved_new.clone());
        assert_eq!(ext_cache.cache_dir(), resolved_new.as_path());
        let mod_root = Module::from_parts(Source::named("40 + 2\n", "src/main.kk"), vec![]);
        let key = PersistentCache::compute_module_tree_key(&mod_root, Edition::E2026, true, b"ext");
        let mut mod_cache = ModuleCache::new();
        let bc = Host::new()
            .compile_module_bytecode_with_cache(&mod_root, &mut mod_cache)
            .unwrap();
        ext_cache.store_bytecode(key, &bc).expect("store in external cache");
        let loaded = ext_cache.load_bytecode(key, false).expect("load from external cache");
        assert_eq!(Host::new().run_bytecode(loaded).unwrap(), kikkoscript::Data::Integer(42));
        assert!(!repo_a.join(UMIBUDO_DIR).exists());

        // - swapping `<xdg>/kikkoscript/umibudo-cache` to a symlink is rejected by `PersistentCache::with_cache_dir`.
        let xdg_tamper = base.join("xdg_tamper");
        fs::create_dir_all(xdg_tamper.join(XDG_APP_DIR)).unwrap();
        symlink(&cli_dir, xdg_tamper.join(XDG_APP_DIR).join(XDG_CACHE_SUBDIR)).unwrap();
        let tamper_dir = xdg_tamper
            .join(XDG_APP_DIR)
            .join(XDG_CACHE_SUBDIR)
            .join(&hash_a);
        let tamper_cache = PersistentCache::with_cache_dir(tamper_dir);
        let err = tamper_cache
            .store_bytecode(key, &bc)
            .expect_err("symlinked umibudo-cache must be rejected");
        assert!(err.contains("symlink"), "got: {}", err);

        // - swapping `self.anchor` to a symlink after `with_cache_dir` resolution is
        //   rejected unconditionally before walking `self.subpath`.
        let swap_base = base.join("swap_base");
        let swap_outside = base.join("swap_outside");
        fs::create_dir_all(&swap_base).unwrap();
        fs::create_dir_all(&swap_outside).unwrap();
        let resolved_swap = resolve_cache_dir_with_env(
            Some(&swap_base),
            false,
            &repo_a,
            None,
            None,
            None,
        )
        .unwrap()
        .unwrap();
        let swap_cache = PersistentCache::with_cache_dir(resolved_swap);
        fs::remove_dir(&swap_base).unwrap();
        symlink(&swap_outside, &swap_base).unwrap();
        let anchor_err = swap_cache
            .store_bytecode(key, &bc)
            .expect_err("swapped symlink anchor must be rejected on store");
        assert!(anchor_err.contains("symlink"), "got: {}", anchor_err);
        assert!(swap_cache.load_bytecode(key, false).is_none());
        assert_eq!(fs::read_dir(&swap_outside).unwrap().count(), 0);

        // - `user_private_cache_key_path_with_env` validates both `XDG_CACHE_HOME` and
        //   `HOME` against relative paths, `..`, NUL, leaf symlinks, and symlink subdirs.
        let real_home = base.join("real_home");
        fs::create_dir_all(&real_home).unwrap();
        let canon_home = fs::canonicalize(&real_home).unwrap();
        let sym_home = base.join("sym_home");
        symlink(&real_home, &sym_home).unwrap();

        assert_eq!(
            user_private_cache_key_path_with_env(Some(xdg_dir.as_os_str()), Some(real_home.as_os_str())),
            Some(canon_xdg.join(XDG_APP_DIR).join("cache.key"))
        );
        assert_eq!(
            user_private_cache_key_path_with_env(None, Some(real_home.as_os_str())),
            Some(canon_home.join(".cache").join(XDG_APP_DIR).join("cache.key"))
        );
        // Invalid XDG falls through to valid HOME; invalid both yields None.
        assert_eq!(
            user_private_cache_key_path_with_env(Some(sym_leaf.as_os_str()), Some(real_home.as_os_str())),
            Some(canon_home.join(".cache").join(XDG_APP_DIR).join("cache.key"))
        );
        for bad_env in [
            OsStr::new(""),
            OsStr::new("relative/dir"),
            OsStr::new("/tmp/a/../b"),
            OsStr::new("/tmp/a\0b"),
            sym_home.as_os_str(),
            reg_file.as_os_str(),
        ] {
            assert_eq!(
                user_private_cache_key_path_with_env(Some(bad_env), Some(bad_env)),
                None,
                "invalid env path {:?} must not produce a cache.key path",
                bad_env
            );
        }
        // Symlinked `<HOME>/.cache` or `<XDG>/kikkoscript` fails closed to None.
        let home_sym_dotcache = base.join("home_sym_dotcache");
        fs::create_dir_all(&home_sym_dotcache).unwrap();
        symlink(&swap_outside, home_sym_dotcache.join(".cache")).unwrap();
        assert_eq!(
            user_private_cache_key_path_with_env(None, Some(home_sym_dotcache.as_os_str())),
            None
        );
        let xdg_sym_app = base.join("xdg_sym_app");
        fs::create_dir_all(&xdg_sym_app).unwrap();
        symlink(&swap_outside, xdg_sym_app.join(XDG_APP_DIR)).unwrap();
        assert_eq!(
            user_private_cache_key_path_with_env(
                Some(xdg_sym_app.as_os_str()),
                Some(real_home.as_os_str())
            ),
            None
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn module_cache_records_exported_grammar_names() {
        let calc = Module::from_parts(
            Source::named(
                "@pub { Calc }\ngrammar Calc do\n    flags #{:a}\n    token num { \\d+ }\nend\n",
                "src/calc.kk",
            ),
            vec![],
        )
        .with_name("calc");
        let main_mod = Module::from_parts(
            Source::named(
                "use calc\nactions Eval for calc.Calc do\n    num = ctx -> ctx.text\nend\nEval.parse.num \"1\"\n",
                "src/main.kk",
            ),
            vec![calc],
        );

        let mut mod_cache = ModuleCache::new();
        kikkoscript::compile_module_with_prelude_cache(&main_mod, &mut mod_cache)
            .expect("compile calc module into ModuleCache");

        let calc_iface = mod_cache
            .values()
            .map(|c| &c.interface)
            .find(|iface| iface.canonical_name == "calc")
            .expect("calc interface must be cached");
        assert_eq!(calc_iface.exported_grammar_names(), vec!["Calc"]);
    }

    #[cfg(unix)]
    #[test]
    fn resolve_cache_dir_rejects_symlink_at_any_xdg_cache_segment() {
        use std::os::unix::fs::symlink;

        let base = std::env::temp_dir().join(format!(
            "kk_cache_xdg_seg_symlink_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let repo = base.join("repo");
        let victim = base.join("victim");
        fs::create_dir_all(&repo).unwrap();
        fs::create_dir_all(&victim).unwrap();
        let repo_hash = repo_cache_namespace(&repo);

        // 1. Symlink at `<xdg>/kikkoscript`.
        let xdg_1 = base.join("xdg_1");
        fs::create_dir_all(&xdg_1).unwrap();
        symlink(&victim, xdg_1.join(XDG_APP_DIR)).unwrap();
        let err_1 = resolve_cache_dir_with_env(
            None,
            false,
            &repo,
            None,
            Some(xdg_1.as_os_str()),
            None,
        )
        .expect_err("symlinked <xdg>/kikkoscript must fail closed");
        assert!(err_1.contains("Security error"), "got: {}", err_1);

        // 2. Symlink at `<xdg>/kikkoscript/umibudo-cache`.
        let xdg_2 = base.join("xdg_2");
        fs::create_dir_all(xdg_2.join(XDG_APP_DIR)).unwrap();
        symlink(&victim, xdg_2.join(XDG_APP_DIR).join(XDG_CACHE_SUBDIR)).unwrap();
        let err_2 = resolve_cache_dir_with_env(
            None,
            false,
            &repo,
            None,
            Some(xdg_2.as_os_str()),
            None,
        )
        .expect_err("symlinked <xdg>/kikkoscript/umibudo-cache must fail closed");
        assert!(err_2.contains("Security error"), "got: {}", err_2);

        // 3. Symlink at `<xdg>/kikkoscript/umibudo-cache/<repo_hash>`.
        let xdg_3 = base.join("xdg_3");
        let xdg_3_sub = xdg_3.join(XDG_APP_DIR).join(XDG_CACHE_SUBDIR);
        fs::create_dir_all(&xdg_3_sub).unwrap();
        symlink(&victim, xdg_3_sub.join(&repo_hash)).unwrap();
        let err_3 = resolve_cache_dir_with_env(
            None,
            false,
            &repo,
            None,
            Some(xdg_3.as_os_str()),
            None,
        )
        .expect_err("symlinked <xdg>/kikkoscript/umibudo-cache/<hash> must fail closed");
        assert!(err_3.contains("Security error"), "got: {}", err_3);

        // 4. Regular file at `<xdg>/kikkoscript`.
        let xdg_4 = base.join("xdg_4");
        fs::create_dir_all(&xdg_4).unwrap();
        fs::write(xdg_4.join(XDG_APP_DIR), "not-a-dir").unwrap();
        let err_4 = resolve_cache_dir_with_env(
            None,
            false,
            &repo,
            None,
            Some(xdg_4.as_os_str()),
            None,
        )
        .expect_err("non-directory <xdg>/kikkoscript must fail closed");
        assert!(err_4.contains("Security error"), "got: {}", err_4);

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn resolve_explicit_key_base_fails_closed_and_honors_allow_env() {
        use std::os::unix::fs::symlink;

        let base = temp_root("explicit_key_base");
        let real_dir = base.join("real");
        let sym_dir = base.join("sym");
        fs::create_dir_all(&real_dir).unwrap();
        symlink(&real_dir, &sym_dir).unwrap();

        // Valid explicit `--cache-dir` succeeds.
        let ok_cli = resolve_explicit_key_base_with_env(Some(&real_dir), false, None)
            .expect("valid --cache-dir must succeed");
        assert_eq!(ok_cli, Some(fs::canonicalize(&real_dir).unwrap()));

        // Symlinked `--cache-dir` fails closed.
        let bad_cli = resolve_explicit_key_base_with_env(Some(&sym_dir), true, None)
            .expect_err("symlinked --cache-dir must fail closed");
        assert!(bad_cli.contains("symlink"), "got: {}", bad_cli);

        // Symlinked `KK_CACHE_DIR` fails closed when `allow_env` is true.
        let bad_env = resolve_explicit_key_base_with_env(None, true, Some(sym_dir.as_os_str()))
            .expect_err("symlinked KK_CACHE_DIR must fail closed");
        assert!(bad_env.contains("KK_CACHE_DIR") && bad_env.contains("symlink"), "got: {}", bad_env);

        // `..` traversal in `KK_CACHE_DIR` fails closed when `allow_env` is true.
        let trav_env =
            resolve_explicit_key_base_with_env(None, true, Some(OsStr::new("../escape")))
                .expect_err("parent traversal in KK_CACHE_DIR must fail closed");
        assert!(trav_env.contains(".."), "got: {}", trav_env);

        // Ambient `KK_CACHE_DIR` is ignored when `allow_env` is false (e.g. `--sandbox`).
        let ignored_env =
            resolve_explicit_key_base_with_env(None, false, Some(sym_dir.as_os_str()))
                .expect("disallowed env cache dir must be ignored cleanly");
        assert_eq!(ignored_env, None);

        // Empty `KK_CACHE_DIR` returns `Ok(None)`.
        let empty_env = resolve_explicit_key_base_with_env(None, true, Some(OsStr::new("")))
            .expect("empty KK_CACHE_DIR should return Ok(None)");
        assert_eq!(empty_env, None);

        // `KeyBasePolicy::BestEffortEnv` resolves a valid `KK_CACHE_DIR` while
        // safely ignoring symlinks or traversal instead of erroring.
        let ok_best = resolve_key_base_with_env(
            None,
            KeyBasePolicy::BestEffortEnv,
            Some(real_dir.as_os_str()),
        )
        .expect("valid KK_CACHE_DIR must succeed under BestEffortEnv");
        assert_eq!(ok_best, Some(fs::canonicalize(&real_dir).unwrap()));

        let ignored_sym = resolve_key_base_with_env(
            None,
            KeyBasePolicy::BestEffortEnv,
            Some(sym_dir.as_os_str()),
        )
        .expect("symlinked KK_CACHE_DIR must be ignored under BestEffortEnv");
        assert_eq!(ignored_sym, None);

        // Read-only key lookup reads an existing `cache.key` from fallback without
        // creating any files when none exists.
        let empty_base = base.join("empty-ro-lookup");
        fs::create_dir_all(&empty_base).unwrap();
        let none_or_ephem = read_existing_cache_auth_key_with_env_and_fallback(
            None,
            None,
            Some(&empty_base),
        );
        assert_eq!(
            fs::read_dir(&empty_base).unwrap().count(),
            0,
            "read-only key lookup must never create cache.key"
        );
        if let Some(k) = none_or_ephem {
            assert_eq!(Some(k), EPHEMERAL_CACHE_KEY.get().copied());
        }

        let seeded_key = local_cache_auth_key_with_env_and_fallback(None, None, Some(&real_dir));
        let loaded_ro = read_existing_cache_auth_key_with_env_and_fallback(
            None,
            None,
            Some(&real_dir),
        );
        assert_eq!(loaded_ro, Some(seeded_key));

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn test_cache_store_guards_oversized_entries() {
        let base = temp_root("oversized_test_cache");
        let cache = PersistentCache::new(base.clone());
        let key = ModuleId([7u8; 32]);

        let mut huge_passed = BTreeSet::new();
        for i in 0..8_000 {
            huge_passed.insert(format!(
                "mod/sub::test-name-padding-for-size-limit-{:05}-xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
                i
            ));
        }
        let huge_verdicts = TestVerdictCacheEntry {
            passed: huge_passed.clone(),
            callable: BTreeSet::new(),
        };
        let err_v = cache
            .store_test_verdicts(key, &huge_verdicts)
            .expect_err("oversized verdict cache entry must fail before write");
        assert!(
            err_v.contains("exceeds maximum size"),
            "unexpected verdict size error: {}",
            err_v
        );
        assert!(
            cache.load_test_verdicts(key).is_none(),
            "rejected oversized verdict entry must not leave a file on disk"
        );

        let huge_purity = TestPurityCacheEntry {
            init_pure: true,
            pure_fns: huge_passed,
        };
        let err_p = cache
            .store_test_purity(key, &huge_purity)
            .expect_err("oversized purity cache entry must fail before write");
        assert!(
            err_p.contains("exceeds maximum size"),
            "unexpected purity size error: {}",
            err_p
        );
        assert!(
            cache.load_test_purity(key).is_none(),
            "rejected oversized purity entry must not leave a file on disk"
        );

        let _ = fs::remove_dir_all(&base);
    }
}
