use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, OpenOptions},
    io::{Read, Write},
    path::{Component, Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use crate::{MANIFEST, SOURCE};

static MANIFEST_TMP_SEQ: AtomicU64 = AtomicU64::new(1);
const MAX_MANIFEST_BYTES: usize = 1024 * 1024;
const MAX_MANIFEST_ANCESTOR_STEPS: usize = 256;

/// Lexically normalizes `.` and `..` path components without touching the
/// filesystem, so paths such as `sub/../other.kk` or `file://` LSP URIs with
/// `..` resolve ancestors from their true logical directory.
fn normalize_lexical_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                let can_pop = out
                    .components()
                    .next_back()
                    .is_some_and(|c| matches!(c, Component::Normal(_)));
                if can_pop {
                    out.pop();
                } else if !out.has_root() {
                    out.push(comp.as_os_str());
                }
            }
            Component::Normal(seg) => out.push(seg),
        }
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}

/// Strips trailing path separators so POSIX `lstat()` (`fs::symlink_metadata`)
/// inspects a symlink itself instead of dereferencing it via a trailing `/`.
pub fn strip_trailing_slashes(path: &Path) -> PathBuf {
    if path.as_os_str().is_empty() {
        return PathBuf::new();
    }
    let mut out = PathBuf::new();
    for comp in path.components() {
        out.push(comp);
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}

/// Opens `path` without following leaf symlinks (`O_NOFOLLOW | O_NONBLOCK` on
/// Unix), verifies the opened descriptor is a regular file via `fstat`, and
/// reads at most `max_bytes` bytes (preventing symlink/FIFO TOCTOU and OOM).
pub fn read_regular_nofollow_bounded(path: &Path, max_bytes: usize) -> Result<Vec<u8>, String> {
    let clean = strip_trailing_slashes(path);
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(
            kikkoscript::platform_o_nofollow() | kikkoscript::platform_o_nonblock(),
        );
    }
    #[cfg(not(unix))]
    {
        let meta = fs::symlink_metadata(&clean)
            .map_err(|e| format!("Could not inspect `{}`: {}", clean.display(), e))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: symlink `{}` is forbidden",
                clean.display()
            ));
        }
        if !meta.file_type().is_file() {
            return Err(format!(
                "Refusing to read `{}` because it is not a regular file",
                clean.display()
            ));
        }
    }
    let file = opts.open(&clean).map_err(|e| {
        if fs::symlink_metadata(&clean).is_ok_and(|m| m.file_type().is_symlink()) {
            format!(
                "Security error: symlink `{}` is forbidden",
                clean.display()
            )
        } else {
            format!("Could not open `{}`: {}", clean.display(), e)
        }
    })?;
    let meta = file
        .metadata()
        .map_err(|e| format!("Could not inspect `{}`: {}", clean.display(), e))?;
    if !meta.is_file() {
        return Err(format!(
            "Refusing to read `{}` because it is a symlink or non-regular file",
            clean.display()
        ));
    }
    if meta.len() > max_bytes as u64 {
        return Err(format!(
            "File `{}` exceeds maximum size limit ({} > {} bytes)",
            clean.display(),
            meta.len(),
            max_bytes
        ));
    }
    let mut buf = Vec::with_capacity((meta.len() as usize).min(max_bytes).min(64 * 1024));
    file.take((max_bytes as u64).saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| format!("Could not read `{}`: {}", clean.display(), e))?;
    if buf.len() > max_bytes {
        return Err(format!(
            "File `{}` exceeded maximum size limit ({} bytes)",
            clean.display(),
            max_bytes
        ));
    }
    Ok(buf)
}

/// Maximum size of a single `.kk`, `.ii`, or `.md` source file read by CLI commands (16 MiB).
pub const MAX_SOURCE_FILE_BYTES: usize = 16 * 1024 * 1024;

/// UTF-8 wrapper around [`read_regular_nofollow_bounded`].
pub fn read_regular_utf8_nofollow_bounded(path: &Path, max_bytes: usize) -> Result<String, String> {
    let raw = read_regular_nofollow_bounded(path, max_bytes)?;
    String::from_utf8(raw).map_err(|_| format!("File `{}` is not valid UTF-8", path.display()))
}

/// Reads a regular UTF-8 KikkoScript source file without following symlinks
/// or blocking on FIFOs and wraps it in a named [`kikkoscript::common::Source`].
pub fn read_source_nofollow_bounded(
    path: &Path,
) -> Result<std::sync::Arc<kikkoscript::common::Source>, String> {
    let contents = read_regular_utf8_nofollow_bounded(path, MAX_SOURCE_FILE_BYTES)?;
    Ok(kikkoscript::common::Source::named(
        &contents,
        &path.display().to_string(),
    ))
}

/// Classifies a CLI target path via `symlink_metadata`, refusing symlinks and
/// non-regular/non-directory special files (FIFOs, sockets, devices) before
/// single-file vs package-directory dispatch.
///
/// Returns `Ok(true)` for a regular file and `Ok(false)` for a directory.
pub fn classify_cli_target_path(path: &Path) -> Result<bool, String> {
    let clean = strip_trailing_slashes(path);
    let meta = fs::symlink_metadata(&clean)
        .map_err(|_| format!("Path '{}' does not exist", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "Security error: refusing symlink target '{}'",
            path.display()
        ));
    }
    if meta.is_file() {
        Ok(true)
    } else if meta.is_dir() {
        Ok(false)
    } else {
        Err(format!(
            "Security error: refusing non-regular, non-directory path '{}'",
            path.display()
        ))
    }
}

/// Atomically writes `bytes` to `dest` via an `O_CREAT | O_EXCL` (`create_new`)
/// sibling temporary file + `rename`, refusing symlinks on `dest` and its parent.
pub fn write_bytes_atomic_excl(
    dest: &Path,
    bytes: &[u8],
    executable: bool,
) -> Result<(), String> {
    let clean_dest = strip_trailing_slashes(dest);
    if let Ok(meta) = fs::symlink_metadata(&clean_dest) {
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: refusing to overwrite symlink `{}`",
                clean_dest.display()
            ));
        }
    }
    let parent = clean_dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let clean_parent = strip_trailing_slashes(parent);
    if let Ok(pmeta) = fs::symlink_metadata(&clean_parent) {
        if pmeta.file_type().is_symlink() {
            return Err(format!(
                "Security error: refusing to write into symlinked directory `{}`",
                clean_parent.display()
            ));
        }
    }
    let base_name = clean_dest
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("Invalid output path `{}`", clean_dest.display()))?;

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0);
    let pid = std::process::id();

    let mut chosen_tmp: Option<PathBuf> = None;
    let mut file_opt = None;
    for attempt in 0..32u32 {
        let seq = MANIFEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = clean_parent.join(format!(
            ".{}.tmp-{}-{:x}-{}-{}",
            base_name, pid, nanos, seq, attempt
        ));
        match OpenOptions::new().write(true).create_new(true).open(&tmp) {
            Ok(f) => {
                chosen_tmp = Some(tmp);
                file_opt = Some(f);
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "Could not create temporary file `{}`: {}",
                    tmp.display(),
                    e
                ));
            }
        }
    }
    let (tmp, mut file) = match (chosen_tmp, file_opt) {
        (Some(t), Some(f)) => (t, f),
        _ => {
            return Err(format!(
                "Could not allocate unique temporary file next to `{}`",
                clean_dest.display()
            ))
        }
    };

    let write_res = (|| -> std::io::Result<()> {
        file.write_all(bytes)?;
        file.sync_all()?;
        #[cfg(unix)]
        if executable {
            use std::os::unix::fs::PermissionsExt;
            file.set_permissions(fs::Permissions::from_mode(0o755))?;
        }
        #[cfg(not(unix))]
        let _ = executable;
        Ok(())
    })();

    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(format!(
            "Could not write temporary file `{}`: {}",
            tmp.display(),
            err
        ));
    }

    if let Err(err) = fs::rename(&tmp, &clean_dest) {
        let _ = fs::remove_file(&tmp);
        return Err(format!(
            "Could not commit `{}`: {}",
            clean_dest.display(),
            err
        ));
    }
    Ok(())
}

/// Verifies that no component traversed by `rel_path` relative to a trusted
/// `anchor` directory is a symlink, without rejecting trusted OS or user
/// ancestor symlinks above `anchor` (such as macOS `/var -> private/var` or
/// Linux `/home -> /var/home`).
pub fn verify_relative_path_no_symlinks(anchor: &Path, rel_path: &Path) -> Result<PathBuf, String> {
    let clean_rel = strip_trailing_slashes(rel_path);
    if clean_rel.is_absolute() {
        let meta = fs::symlink_metadata(&clean_rel)
            .map_err(|e| format!("Could not inspect `{}`: {}", clean_rel.display(), e))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: symlink `{}` is forbidden",
                clean_rel.display()
            ));
        }
        return Ok(clean_rel);
    }

    let canon_anchor = fs::canonicalize(anchor).map_err(|e| {
        format!(
            "Could not canonicalize base directory `{}`: {}",
            anchor.display(),
            e
        )
    })?;
    let mut cur = canon_anchor;
    for comp in clean_rel.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !cur.pop() {
                    return Err(format!(
                        "Invalid relative path `{}`: escapes filesystem root",
                        rel_path.display()
                    ));
                }
            }
            Component::Normal(seg) => {
                cur.push(seg);
                let meta = fs::symlink_metadata(&cur)
                    .map_err(|e| format!("Could not inspect `{}`: {}", cur.display(), e))?;
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "Security error: symlink component `{}` is forbidden",
                        cur.display()
                    ));
                }
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "Invalid relative path `{}`: unexpected root component",
                    rel_path.display()
                ));
            }
        }
    }
    Ok(cur)
}

/// A single `[dependencies]` or `[dev-dependencies]` entry declared in `Umibudo.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DependencySpec {
    /// Local path dependency relative to the package directory:
    /// `math-lib = { path = "../math-lib" }`
    /// `net-lib = { path = "../net-lib", allow-effects = ["Tcp-Open"] }`
    /// `dsl-lib = { path = "../dsl-lib", allow-macros = true }`
    Path {
        path: String,
        allow_effects: Vec<String>,
        allow_macros: bool,
    },
    /// Commit-pinned Git repository dependency (exact 40-hex commit SHA
    /// required for Nix-flake reproducibility):
    /// `util = { git = "https://example.org/util.git", rev = "0123..." }`
    Git {
        git: String,
        rev: String,
        allow_effects: Vec<String>,
        allow_macros: bool,
    },
    /// Unsupported bare registry/version specification (rejected by `validate`).
    Unsupported(String),
}

impl DependencySpec {
    /// Returns the explicit effect allowlist granted to this dependency
    /// (empty slice means strictly pure).
    pub fn allow_effects(&self) -> &[String] {
        match self {
            DependencySpec::Path { allow_effects, .. }
            | DependencySpec::Git { allow_effects, .. } => allow_effects.as_slice(),
            DependencySpec::Unsupported(_) => &[],
        }
    }

    /// Returns the explicit effect allowlist granted to this dependency as a
    /// deterministic sorted set.
    pub fn allow_effects_set(&self) -> BTreeSet<String> {
        self.allow_effects().iter().cloned().collect()
    }

    /// Returns `true` when this dependency is explicitly permitted to export
    /// compile-time hygienic macros (`allow-macros = true`).
    pub fn allow_macros(&self) -> bool {
        match self {
            DependencySpec::Path { allow_macros, .. }
            | DependencySpec::Git { allow_macros, .. } => *allow_macros,
            DependencySpec::Unsupported(_) => false,
        }
    }
}

/// Optional `[workspace]` table in `Umibudo.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct WorkspaceConfig {
    pub members: Vec<String>,
}

/// One `[[bin]]` binary target entry in `Umibudo.toml`, optionally overriding
/// package `[build]` capability defaults for this binary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinTarget {
    pub name: String,
    pub path: String,
    pub build: Option<BuildProfileConfig>,
}

/// Optional `[host]` metadata pairing a `.kk` companion shim package with its
/// backing Rust crate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostMetadata {
    pub crate_name: String,
    pub version: Option<String>,
    pub feature: Option<String>,
    pub shim: Option<String>,
}

/// Optional `[effects]` metadata declaring algebraic effects required or
/// provided by this package.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EffectsMetadata {
    pub requires: Vec<String>,
    pub provides: Vec<String>,
}

/// Optional `[build]` or per-`[[bin]]` least-privilege capability profile
/// defaults for `kk build`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BuildProfileConfig {
    pub profile: Option<String>,
    pub forbid_root: Option<bool>,
    pub allow_exec: Option<Vec<String>>,
    pub allow_exec_interactive: Option<Vec<String>>,
    pub allow_exec_env: Option<Vec<String>>,
    pub allow_exec_env_override: Option<Vec<String>>,
    pub allow_env: Option<Vec<String>>,
    pub allow_tcp: Option<Vec<String>>,
    pub allow_clock: Option<bool>,
    pub allow_mktemp: Option<bool>,
    pub allow_term: Option<bool>,
    pub allow_ro_dir: Option<bool>,
    pub allow_rw_dir: Option<bool>,
    pub allow_shell: Option<bool>,
    pub allow_par: Option<bool>,
    pub max_par_threads: Option<usize>,
    pub max_io_bytes: Option<usize>,
    pub step_budget: Option<usize>,
    pub memory_budget: Option<usize>,
    pub max_frames: Option<usize>,
    pub exec_timeout_ms: Option<u64>,
}

impl BuildProfileConfig {
    pub fn is_empty(&self) -> bool {
        self.profile.is_none()
            && self.forbid_root.is_none()
            && self.allow_exec.is_none()
            && self.allow_exec_interactive.is_none()
            && self.allow_exec_env.is_none()
            && self.allow_exec_env_override.is_none()
            && self.allow_env.is_none()
            && self.allow_tcp.is_none()
            && self.allow_clock.is_none()
            && self.allow_mktemp.is_none()
            && self.allow_term.is_none()
            && self.allow_ro_dir.is_none()
            && self.allow_rw_dir.is_none()
            && self.allow_shell.is_none()
            && self.allow_par.is_none()
            && self.max_par_threads.is_none()
            && self.max_io_bytes.is_none()
            && self.step_budget.is_none()
            && self.memory_budget.is_none()
            && self.max_frames.is_none()
            && self.exec_timeout_ms.is_none()
    }

    pub fn write_toml_fields(&self, out: &mut String) {
        if let Some(ref profile) = self.profile {
            out.push_str(&format!("profile = {}\n", toml_quote(profile)));
        }
        if let Some(v) = self.forbid_root {
            out.push_str(&format!("forbid-root = {}\n", v));
        }
        if let Some(ref list) = self.allow_exec {
            let items: Vec<String> = list.iter().map(|s| toml_quote(s)).collect();
            out.push_str(&format!("allow-exec = [{}]\n", items.join(", ")));
        }
        if let Some(ref list) = self.allow_exec_interactive {
            let items: Vec<String> = list.iter().map(|s| toml_quote(s)).collect();
            out.push_str(&format!("allow-exec-interactive = [{}]\n", items.join(", ")));
        }
        if let Some(ref list) = self.allow_exec_env {
            let items: Vec<String> = list.iter().map(|s| toml_quote(s)).collect();
            out.push_str(&format!("allow-exec-env = [{}]\n", items.join(", ")));
        }
        if let Some(ref list) = self.allow_exec_env_override {
            let items: Vec<String> = list.iter().map(|s| toml_quote(s)).collect();
            out.push_str(&format!(
                "allow-exec-env-override = [{}]\n",
                items.join(", ")
            ));
        }
        if let Some(ref list) = self.allow_env {
            let items: Vec<String> = list.iter().map(|s| toml_quote(s)).collect();
            out.push_str(&format!("allow-env = [{}]\n", items.join(", ")));
        }
        if let Some(ref list) = self.allow_tcp {
            let items: Vec<String> = list.iter().map(|s| toml_quote(s)).collect();
            out.push_str(&format!("allow-tcp = [{}]\n", items.join(", ")));
        }
        if let Some(v) = self.allow_clock {
            out.push_str(&format!("allow-clock = {}\n", v));
        }
        if let Some(v) = self.allow_mktemp {
            out.push_str(&format!("allow-mktemp = {}\n", v));
        }
        if let Some(v) = self.allow_term {
            out.push_str(&format!("allow-term = {}\n", v));
        }
        if let Some(v) = self.allow_ro_dir {
            out.push_str(&format!("allow-ro-dir = {}\n", v));
        }
        if let Some(v) = self.allow_rw_dir {
            out.push_str(&format!("allow-rw-dir = {}\n", v));
        }
        if let Some(v) = self.allow_shell {
            out.push_str(&format!("allow-shell = {}\n", v));
        }
        if let Some(v) = self.allow_par {
            out.push_str(&format!("allow-par = {}\n", v));
        }
        if let Some(v) = self.max_par_threads {
            out.push_str(&format!("max-par-threads = {}\n", v));
        }
        if let Some(v) = self.max_io_bytes {
            out.push_str(&format!("max-io-bytes = {}\n", v));
        }
        if let Some(v) = self.step_budget {
            out.push_str(&format!("step-budget = {}\n", v));
        }
        if let Some(v) = self.memory_budget {
            out.push_str(&format!("memory-budget = {}\n", v));
        }
        if let Some(v) = self.max_frames {
            out.push_str(&format!("max-frames = {}\n", v));
        }
        if let Some(v) = self.exec_timeout_ms {
            out.push_str(&format!("exec-timeout-ms = {}\n", v));
        }
    }

    /// Parses a single build capability key/value pair into `self`, returning
    /// `Ok(true)` if recognized and `Ok(false)` otherwise.
    fn parse_key(&mut self, key: &str, val: &str, line_no: usize) -> Result<bool, String> {
        match key {
            "profile" => self.profile = Some(parse_toml_string(val, line_no)?),
            "forbid-root" => self.forbid_root = Some(parse_toml_bool(val, line_no)?),
            "allow-exec" => self.allow_exec = Some(parse_toml_string_array(val, line_no)?),
            "allow-exec-interactive" => {
                self.allow_exec_interactive = Some(parse_toml_string_array(val, line_no)?)
            }
            "allow-exec-env" => {
                self.allow_exec_env = Some(parse_toml_string_array(val, line_no)?)
            }
            "allow-exec-env-override" => {
                self.allow_exec_env_override = Some(parse_toml_string_array(val, line_no)?)
            }
            "allow-env" => self.allow_env = Some(parse_toml_string_array(val, line_no)?),
            "allow-tcp" => self.allow_tcp = Some(parse_toml_string_array(val, line_no)?),
            "allow-clock" => self.allow_clock = Some(parse_toml_bool(val, line_no)?),
            "allow-mktemp" => self.allow_mktemp = Some(parse_toml_bool(val, line_no)?),
            "allow-term" => self.allow_term = Some(parse_toml_bool(val, line_no)?),
            "allow-ro-dir" => self.allow_ro_dir = Some(parse_toml_bool(val, line_no)?),
            "allow-rw-dir" => self.allow_rw_dir = Some(parse_toml_bool(val, line_no)?),
            "allow-shell" => self.allow_shell = Some(parse_toml_bool(val, line_no)?),
            "allow-par" => self.allow_par = Some(parse_toml_bool(val, line_no)?),
            "max-par-threads" => self.max_par_threads = Some(parse_toml_usize(val, line_no)?),
            "max-io-bytes" => self.max_io_bytes = Some(parse_toml_usize(val, line_no)?),
            "step-budget" => self.step_budget = Some(parse_toml_usize(val, line_no)?),
            "memory-budget" => self.memory_budget = Some(parse_toml_usize(val, line_no)?),
            "max-frames" => self.max_frames = Some(parse_toml_usize(val, line_no)?),
            "exec-timeout-ms" => self.exec_timeout_ms = Some(parse_toml_u64(val, line_no)?),
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub fn validate(&self, section: &str) -> Result<(), String> {
        if let Some(ref prof) = self.profile {
            if !matches!(prof.as_str(), "pure" | "sandbox" | "cli" | "script") {
                return Err(format!(
                    "Invalid `{}.profile` `{}` (expected `pure`, `sandbox`, `cli`, or `script`)",
                    section, prof
                ));
            }
        }
        for prog in self.allow_exec.iter().flatten() {
            crate::cli::validate_cli_exec_program(prog).map_err(|err| {
                format!("Invalid `{}.allow-exec` entry `{}`: {}", section, prog, err)
            })?;
        }
        for prog in self.allow_exec_interactive.iter().flatten() {
            crate::cli::validate_cli_exec_program(prog).map_err(|err| {
                format!(
                    "Invalid `{}.allow-exec-interactive` entry `{}`: {}",
                    section, prog, err
                )
            })?;
        }
        for key in self.allow_exec_env.iter().flatten() {
            crate::cli::validate_exec_env_key(key).map_err(|err| {
                format!("Invalid `{}.allow-exec-env` entry `{}`: {}", section, key, err)
            })?;
        }
        for key in self.allow_exec_env_override.iter().flatten() {
            crate::cli::validate_exec_env_key(key).map_err(|err| {
                format!(
                    "Invalid `{}.allow-exec-env-override` entry `{}`: {}",
                    section, key, err
                )
            })?;
        }
        for key in self.allow_env.iter().flatten() {
            if key.trim().is_empty() || key.contains(['=', '\0', '\n', '\r']) {
                return Err(format!("Invalid `{}.allow-env` entry `{}`", section, key));
            }
        }
        for ep in self.allow_tcp.iter().flatten() {
            validate_host_port_entry(ep)?;
        }
        if let Some(threads) = self.max_par_threads {
            if threads == 0 || i64::try_from(threads).is_err() {
                return Err(format!(
                    "`{}.max-par-threads` must be between 1 and {}",
                    section,
                    i64::MAX
                ));
            }
        }
        if let Some(bytes) = self.max_io_bytes {
            if bytes == 0 || bytes > crate::cli::MAX_CLI_IO_BYTES {
                return Err(format!(
                    "`{}.max-io-bytes` must be between 1 and {}",
                    section,
                    crate::cli::MAX_CLI_IO_BYTES
                ));
            }
        }
        if let Some(steps) = self.step_budget {
            if steps == 0 || i64::try_from(steps).is_err() {
                return Err(format!(
                    "`{}.step-budget` must be between 1 and {}",
                    section,
                    i64::MAX
                ));
            }
        }
        if let Some(mem) = self.memory_budget {
            if mem == 0 || i64::try_from(mem).is_err() {
                return Err(format!(
                    "`{}.memory-budget` must be between 1 and {}",
                    section,
                    i64::MAX
                ));
            }
        }
        if let Some(frames) = self.max_frames {
            if frames == 0 || i64::try_from(frames).is_err() {
                return Err(format!(
                    "`{}.max-frames` must be between 1 and {}",
                    section,
                    i64::MAX
                ));
            }
        }
        if let Some(ms) = self.exec_timeout_ms {
            if ms == 0 || i64::try_from(ms).is_err() {
                return Err(format!(
                    "`{}.exec-timeout-ms` must be between 1 and {}",
                    section,
                    i64::MAX
                ));
            }
        }
        Ok(())
    }

    /// Merges per-`[[bin]]` overrides (`self`) on top of package `[build]`
    /// defaults (`base`). When `self` selects `pure` / `sandbox`, privileged OS
    /// capabilities from `base` are never inherited; only safety restrictions
    /// and resource ceilings carry over.
    pub fn merge_over(&self, base: &BuildProfileConfig) -> BuildProfileConfig {
        let bin_is_pure = matches!(self.profile.as_deref(), Some("pure" | "sandbox"));
        if bin_is_pure {
            return BuildProfileConfig {
                profile: self.profile.clone(),
                forbid_root: self.forbid_root.or(base.forbid_root),
                allow_exec: self.allow_exec.clone(),
                allow_exec_interactive: self.allow_exec_interactive.clone(),
                allow_exec_env: self.allow_exec_env.clone(),
                allow_exec_env_override: self.allow_exec_env_override.clone(),
                allow_env: self.allow_env.clone(),
                allow_tcp: self.allow_tcp.clone(),
                allow_clock: self.allow_clock,
                allow_mktemp: self.allow_mktemp,
                allow_term: self.allow_term,
                allow_ro_dir: self.allow_ro_dir,
                allow_rw_dir: self.allow_rw_dir,
                allow_shell: self.allow_shell,
                allow_par: self.allow_par,
                max_par_threads: self.max_par_threads,
                max_io_bytes: self.max_io_bytes.or(base.max_io_bytes),
                step_budget: self.step_budget.or(base.step_budget),
                memory_budget: self.memory_budget.or(base.memory_budget),
                max_frames: self.max_frames.or(base.max_frames),
                exec_timeout_ms: self.exec_timeout_ms,
            };
        }
        BuildProfileConfig {
            profile: self.profile.clone().or_else(|| base.profile.clone()),
            forbid_root: self.forbid_root.or(base.forbid_root),
            allow_exec: self
                .allow_exec
                .clone()
                .or_else(|| base.allow_exec.clone()),
            allow_exec_interactive: self
                .allow_exec_interactive
                .clone()
                .or_else(|| base.allow_exec_interactive.clone()),
            allow_exec_env: self
                .allow_exec_env
                .clone()
                .or_else(|| base.allow_exec_env.clone()),
            allow_exec_env_override: self
                .allow_exec_env_override
                .clone()
                .or_else(|| base.allow_exec_env_override.clone()),
            allow_env: self.allow_env.clone().or_else(|| base.allow_env.clone()),
            allow_tcp: self.allow_tcp.clone().or_else(|| base.allow_tcp.clone()),
            allow_clock: self.allow_clock.or(base.allow_clock),
            allow_mktemp: self.allow_mktemp.or(base.allow_mktemp),
            allow_term: self.allow_term.or(base.allow_term),
            allow_ro_dir: self.allow_ro_dir.or(base.allow_ro_dir),
            allow_rw_dir: self.allow_rw_dir.or(base.allow_rw_dir),
            allow_shell: self.allow_shell.or(base.allow_shell),
            allow_par: self.allow_par.or(base.allow_par),
            max_par_threads: self.max_par_threads.or(base.max_par_threads),
            max_io_bytes: self.max_io_bytes.or(base.max_io_bytes),
            step_budget: self.step_budget.or(base.step_budget),
            memory_budget: self.memory_budget.or(base.memory_budget),
            max_frames: self.max_frames.or(base.max_frames),
            exec_timeout_ms: self.exec_timeout_ms.or(base.exec_timeout_ms),
        }
    }
}

/// Optional `[fmt]` formatter configuration in `Umibudo.toml`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FmtConfig {
    pub multi_recite_name: bool,
}

/// Parsed `Umibudo.toml` package or workspace manifest using a zero-dependency
/// TOML-subset parser (no `serde` or `toml` crate needed).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub package: Option<Package>,
    pub workspace: Option<WorkspaceConfig>,
    pub bins: Vec<BinTarget>,
    pub dependencies: BTreeMap<String, DependencySpec>,
    pub dev_dependencies: BTreeMap<String, DependencySpec>,
    pub host: Option<HostMetadata>,
    pub effects: Option<EffectsMetadata>,
    pub build: Option<BuildProfileConfig>,
    pub fmt: Option<FmtConfig>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    pub name: String,
    pub version: String,
    pub edition: Option<String>,
    pub default_run: Option<String>,
    pub authors: Vec<String>,
    pub readme: Option<String>,
    pub license: Option<String>,
    pub repository: Option<String>,
    pub documentation: Option<String>,
}

/// Kind of executable or library target inside a package.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetKind {
    Bin,
    Example,
    Lib,
}

/// A discovered and path-validated target within a package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedTarget {
    pub name: String,
    pub path: PathBuf,
    pub kind: TargetKind,
}

/// One resolved member package in a workspace (or a standalone package).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkspaceMember {
    pub name: String,
    pub root: PathBuf,
    pub manifest: Manifest,
}

/// Discovered Umibudo package or multi-member workspace context.
#[derive(Debug, Clone)]
pub struct WorkspaceContext {
    /// Root directory owning the shared `Umibudo.lock`, `.umibudo/deps/`, and
    /// `.umibudo/cache/`.
    pub lock_root: PathBuf,
    /// Directory containing the manifest discovered directly from the user's path.
    pub current_root: PathBuf,
    /// Parsed manifest at `current_root`.
    pub current_manifest: Manifest,
    /// Whether `lock_root` hosts a `[workspace]` manifest.
    pub is_workspace: bool,
    /// All member packages in deterministic sorted order.
    pub members: Vec<WorkspaceMember>,
}

impl Manifest {
    pub fn new(name: String) -> Manifest {
        Manifest {
            package: Some(Package {
                name,
                version: "0.1.0".to_string(),
                edition: Some(kikkoscript::Edition::default().as_str().to_string()),
                default_run: None,
                authors: vec![],
                readme: None,
                license: None,
                repository: None,
                documentation: None,
            }),
            workspace: None,
            bins: Vec::new(),
            dependencies: BTreeMap::new(),
            dev_dependencies: BTreeMap::new(),
            host: None,
            effects: None,
            build: None,
            fmt: None,
        }
    }

    /// Returns the [`kikkoscript::FormatOptions`] configured by `[fmt]`, or
    /// default options when `[fmt]` is omitted.
    pub fn format_options(&self) -> kikkoscript::FormatOptions {
        match &self.fmt {
            Some(fmt) => kikkoscript::FormatOptions {
                multi_recite_name: fmt.multi_recite_name,
            },
            None => kikkoscript::FormatOptions::default(),
        }
    }

    /// Discovers the nearest enclosing `Umibudo.toml` for `path` (falling back
    /// to an enclosing `[workspace]` manifest's `[fmt]` table when a workspace
    /// member package omits `[fmt]`) and returns its [`kikkoscript::FormatOptions`].
    ///
    /// Normalizes lexical `.` / `..` segments before walking bounded ancestors,
    /// verifies workspace membership so unrelated parent workspaces never
    /// hijack independent nested packages, and surfaces parse, validation, or
    /// symlink errors from any present nearest manifest or claiming workspace.
    pub fn resolve_format_options_for_path(
        path: &Path,
    ) -> Result<kikkoscript::FormatOptions, String> {
        let raw_abs = if path.is_absolute() {
            path.to_path_buf()
        } else {
            std::env::current_dir()
                .map_err(|e| format!("Unable to resolve current directory: {}", e))?
                .join(path)
        };
        let abs_start = normalize_lexical_path(&raw_abs);
        let search_dir = if fs::symlink_metadata(&abs_start)
            .is_ok_and(|m| !m.file_type().is_symlink() && m.file_type().is_dir())
        {
            abs_start.as_path()
        } else {
            abs_start.parent().unwrap_or(abs_start.as_path())
        };

        let mut dir_opt = Some(search_dir);
        for _ in 0..MAX_MANIFEST_ANCESTOR_STEPS {
            let Some(dir) = dir_opt else {
                break;
            };
            let candidate = dir.join(MANIFEST);
            if fs::symlink_metadata(&candidate).is_ok() {
                let manifest = Manifest::load_from_dir(dir)?;
                if manifest.fmt.is_some() {
                    return Ok(manifest.format_options());
                }
                if manifest.workspace.is_some() {
                    return Ok(kikkoscript::FormatOptions::default());
                }
                if let Some((_, ws_manifest, _)) = find_enclosing_workspace(dir)? {
                    return Ok(ws_manifest.format_options());
                }
                return Ok(kikkoscript::FormatOptions::default());
            }
            dir_opt = dir.parent();
        }
        Ok(kikkoscript::FormatOptions::default())
    }

    /// Returns the `[package]` table or a clear error for virtual workspaces.
    pub fn pkg(&self) -> Result<&Package, String> {
        self.package.as_ref().ok_or_else(|| {
            "Manifest is a virtual `[workspace]` with no `[package]` table (use `-p <pkg>` to select a workspace member)"
                .to_string()
        })
    }

    /// Returns `true` if this manifest is a virtual workspace (has `[workspace]`
    /// and no `[package]`).
    pub fn is_virtual_workspace(&self) -> bool {
        self.package.is_none() && self.workspace.is_some()
    }

    /// Serializes this manifest cleanly into `Umibudo.toml` format.
    pub fn to_toml_string(&self) -> String {
        let mut out = String::new();
        let mut need_sep = false;

        if let Some(ref ws) = self.workspace {
            out.push_str("[workspace]\n");
            let items: Vec<String> = ws.members.iter().map(|m| toml_quote(m)).collect();
            out.push_str(&format!("members = [{}]\n", items.join(", ")));
            need_sep = true;
        }

        if let Some(ref pkg) = self.package {
            if need_sep {
                out.push('\n');
            }
            out.push_str("[package]\n");
            out.push_str(&format!("name = {}\n", toml_quote(&pkg.name)));
            out.push_str(&format!("version = {}\n", toml_quote(&pkg.version)));
            if let Some(ref edition) = pkg.edition {
                out.push_str(&format!("edition = {}\n", toml_quote(edition)));
            }
            if let Some(ref default_run) = pkg.default_run {
                out.push_str(&format!("default-run = {}\n", toml_quote(default_run)));
            }
            if !pkg.authors.is_empty() {
                let items: Vec<String> = pkg.authors.iter().map(|a| toml_quote(a)).collect();
                out.push_str(&format!("authors = [{}]\n", items.join(", ")));
            }
            if let Some(ref readme) = pkg.readme {
                out.push_str(&format!("readme = {}\n", toml_quote(readme)));
            }
            if let Some(ref license) = pkg.license {
                out.push_str(&format!("license = {}\n", toml_quote(license)));
            }
            if let Some(ref repo) = pkg.repository {
                out.push_str(&format!("repository = {}\n", toml_quote(repo)));
            }
            if let Some(ref docs) = pkg.documentation {
                out.push_str(&format!("documentation = {}\n", toml_quote(docs)));
            }
            need_sep = true;
        }

        for bin in &self.bins {
            if need_sep {
                out.push('\n');
            }
            out.push_str("[[bin]]\n");
            out.push_str(&format!("name = {}\n", toml_quote(&bin.name)));
            out.push_str(&format!("path = {}\n", toml_quote(&bin.path)));
            if let Some(ref bld) = bin.build {
                if !bld.is_empty() {
                    bld.write_toml_fields(&mut out);
                }
            }
            need_sep = true;
        }

        if let Some(ref host) = self.host {
            if need_sep {
                out.push('\n');
            }
            out.push_str("[host]\n");
            out.push_str(&format!("crate = {}\n", toml_quote(&host.crate_name)));
            if let Some(ref ver) = host.version {
                out.push_str(&format!("version = {}\n", toml_quote(ver)));
            }
            if let Some(ref feat) = host.feature {
                out.push_str(&format!("feature = {}\n", toml_quote(feat)));
            }
            if let Some(ref shim) = host.shim {
                out.push_str(&format!("shim = {}\n", toml_quote(shim)));
            }
            need_sep = true;
        }

        if let Some(ref eff) = self.effects {
            if !eff.requires.is_empty() || !eff.provides.is_empty() {
                if need_sep {
                    out.push('\n');
                }
                out.push_str("[effects]\n");
                if !eff.requires.is_empty() {
                    let items: Vec<String> = eff.requires.iter().map(|e| toml_quote(e)).collect();
                    out.push_str(&format!("requires = [{}]\n", items.join(", ")));
                }
                if !eff.provides.is_empty() {
                    let items: Vec<String> = eff.provides.iter().map(|e| toml_quote(e)).collect();
                    out.push_str(&format!("provides = [{}]\n", items.join(", ")));
                }
                need_sep = true;
            }
        }

        if let Some(ref bld) = self.build {
            if !bld.is_empty() {
                if need_sep {
                    out.push('\n');
                }
                out.push_str("[build]\n");
                bld.write_toml_fields(&mut out);
                need_sep = true;
            }
        }

        if let Some(ref fmt) = self.fmt {
            if need_sep {
                out.push('\n');
            }
            out.push_str("[fmt]\n");
            out.push_str(&format!("multi-recite-name = {}\n", fmt.multi_recite_name));
            need_sep = true;
        }

        if !self.dependencies.is_empty() {
            if need_sep {
                out.push('\n');
            }
            out.push_str("[dependencies]\n");
            render_dep_table(&mut out, &self.dependencies);
            need_sep = true;
        }

        if !self.dev_dependencies.is_empty() {
            if need_sep {
                out.push('\n');
            }
            out.push_str("[dev-dependencies]\n");
            render_dep_table(&mut out, &self.dev_dependencies);
        }
        out
    }

    /// Atomically writes this manifest to `manifest_path`, refusing to follow
    /// symlinks.
    pub fn write_atomic(&self, manifest_path: &Path) -> Result<(), String> {
        write_bytes_atomic_excl(manifest_path, self.to_toml_string().as_bytes(), false)
    }

    /// Reads and validates the `Umibudo.toml` directly inside `dir` (no upward
    /// walk), atomically refusing symlinks, FIFOs, and oversized files.
    pub fn load_from_dir(dir: &Path) -> Result<Manifest, String> {
        let path = dir.join(MANIFEST);
        let source = read_regular_utf8_nofollow_bounded(&path, MAX_MANIFEST_BYTES).map_err(
            |err| {
                if fs::symlink_metadata(&path).is_err() {
                    format!("The manifest file could not be found in '{}'", dir.display())
                } else {
                    err
                }
            },
        )?;
        let manifest = Manifest::parse(&source)?;
        manifest.validate()?;
        Ok(manifest)
    }

    /// Searches upward from `path` for the nearest `Umibudo.toml` (package or
    /// virtual workspace).
    pub fn find_nearest(mut path: &Path) -> Result<(Manifest, &Path), String> {
        loop {
            let candidate = path.join(MANIFEST);
            if fs::symlink_metadata(&candidate).is_ok() {
                let manifest = Manifest::load_from_dir(path)?;
                return Ok((manifest, path));
            }
            path = path
                .parent()
                .ok_or("The manifest file could not be found")?;
        }
    }

    /// Searches upward from `path` for a package `Umibudo.toml` (failing with
    /// an actionable message if the nearest manifest is a virtual workspace).
    pub fn package(path: &Path) -> Result<(Manifest, &Path), String> {
        let (manifest, root) = Manifest::find_nearest(path)?;
        if manifest.is_virtual_workspace() {
            return Err(format!(
                "`{}` is a virtual `[workspace]` manifest with no `[package]`; pass `-p <pkg>` or run inside a workspace member directory",
                root.join(MANIFEST).display()
            ));
        }
        Ok((manifest, root))
    }

    /// Validates required fields, workspace members, `[[bin]]` targets,
    /// `[dependencies]`, `[dev-dependencies]`, `[host]`, `[effects]`, and
    /// `[build]` metadata.
    pub fn validate(&self) -> Result<(), String> {
        if self.package.is_none() && self.workspace.is_none() {
            return Err(
                "Could not parse manifest file: expected `[package]` and/or `[workspace]` section"
                    .to_string(),
            );
        }

        if let Some(ref ws) = self.workspace {
            if ws.members.is_empty() {
                return Err("`[workspace].members` cannot be empty".to_string());
            }
            let mut seen = BTreeSet::new();
            for member in &ws.members {
                validate_workspace_member_pattern(member)?;
                if !seen.insert(member.as_str()) {
                    return Err(format!(
                        "Duplicate `[workspace]` member pattern `{}`",
                        member
                    ));
                }
            }
        }

        if let Some(ref pkg) = self.package {
            if !is_valid_dep_name(&pkg.name) {
                return Err(format!(
                    "Invalid package `name` `{}` in manifest: expected a lowercase kebab-case identifier",
                    pkg.name
                ));
            }
            if pkg.version.trim().is_empty()
                || pkg.version.bytes().any(|b| b < 0x20 || b == 0x7f)
            {
                return Err(
                    "Package `version` in manifest cannot be empty or contain control characters"
                        .to_string(),
                );
            }
            if let Some(ref edition) = pkg.edition {
                kikkoscript::Edition::parse(edition).map_err(|e| e.to_string())?;
            }
            if let Some(ref dr) = pkg.default_run {
                if !is_valid_dep_name(dr) {
                    return Err(format!(
                        "Invalid `[package].default-run` `{}`: expected a lowercase kebab-case identifier",
                        dr
                    ));
                }
            }
        } else if !self.bins.is_empty()
            || !self.dependencies.is_empty()
            || !self.dev_dependencies.is_empty()
            || self.host.is_some()
            || self.effects.is_some()
            || self.build.is_some()
        {
            return Err(
                "Virtual `[workspace]` manifest (without `[package]`) cannot declare `[[bin]]`, `[dependencies]`, `[dev-dependencies]`, `[host]`, `[effects]`, or `[build]`"
                    .to_string(),
            );
        }

        let pkg_label = self
            .package
            .as_ref()
            .map(|p| p.name.as_str())
            .unwrap_or("<workspace>");

        let mut seen_bins = BTreeSet::new();
        for bin in &self.bins {
            if !is_valid_dep_name(&bin.name) {
                return Err(format!(
                    "Invalid `[[bin]]` name `{}` in `{}`: expected a lowercase kebab-case identifier",
                    bin.name, pkg_label
                ));
            }
            if !seen_bins.insert(bin.name.as_str()) {
                return Err(format!(
                    "Duplicate `[[bin]]` target name `{}` in `{}`",
                    bin.name, pkg_label
                ));
            }
            validate_relative_package_path("[[bin]].path", &bin.path, true)?;
            if let Some(ref bld) = bin.build {
                bld.validate(&format!("[[bin]] `{}`", bin.name))?;
            }
        }

        if let Some(ref host) = self.host {
            if !is_valid_rust_crate_name(&host.crate_name) {
                return Err(format!(
                    "Invalid `[host].crate` `{}` in `{}`",
                    host.crate_name, pkg_label
                ));
            }
            if let Some(ref ver) = host.version {
                if ver.trim().is_empty() || ver.bytes().any(|b| b < 0x20 || b == 0x7f) {
                    return Err("`[host].version` cannot be empty or contain control characters".to_string());
                }
            }
            if let Some(ref feat) = host.feature {
                if !is_valid_rust_crate_name(feat) {
                    return Err(format!("Invalid `[host].feature` `{}`", feat));
                }
            }
            if let Some(ref shim) = host.shim {
                validate_relative_package_path("[host].shim", shim, true)?;
            }
        }

        if let Some(ref eff) = self.effects {
            for e in eff.requires.iter().chain(eff.provides.iter()) {
                if !is_valid_effect_name(e) {
                    return Err(format!(
                        "Invalid effect name `{}` in `[effects]` (expected uppercase Title-Kebab e.g. `Vault-Fetch`)",
                        e
                    ));
                }
            }
        }

        if let Some(ref bld) = self.build {
            bld.validate("[build]")?;
        }

        validate_dep_map(pkg_label, "[dependencies]", &self.dependencies)?;
        validate_dep_map(pkg_label, "[dev-dependencies]", &self.dev_dependencies)?;
        for dep_name in self.dependencies.keys() {
            if self.dev_dependencies.contains_key(dep_name) {
                return Err(format!(
                    "Dependency `{}` in `{}` cannot appear in both `[dependencies]` and `[dev-dependencies]`",
                    dep_name, pkg_label
                ));
            }
        }
        Ok(())
    }

    /// Zero-dependency TOML-subset parser for `Umibudo.toml`.
    pub fn parse(source: &str) -> Result<Manifest, String> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Section {
            Root,
            Workspace,
            Package,
            Bin,
            Dependencies,
            DevDependencies,
            Host,
            Effects,
            Build,
            BinBuild,
            Fmt,
        }

        let mut section = Section::Root;
        let mut saw_package = false;
        let mut saw_workspace = false;
        let mut ws_members: Option<Vec<String>> = None;

        let mut name: Option<String> = None;
        let mut version: Option<String> = None;
        let mut edition: Option<String> = None;
        let mut default_run: Option<String> = None;
        let mut authors: Vec<String> = Vec::new();
        let mut readme: Option<String> = None;
        let mut license: Option<String> = None;
        let mut repository: Option<String> = None;
        let mut documentation: Option<String> = None;
        let mut seen_pkg_keys: BTreeSet<String> = BTreeSet::new();

        let mut bins: Vec<BinTarget> = Vec::new();
        let mut cur_bin_name: Option<String> = None;
        let mut cur_bin_path: Option<String> = None;
        let mut cur_bin_build = BuildProfileConfig::default();
        let mut saw_bin_build = false;
        let mut seen_bin_keys: BTreeSet<String> = BTreeSet::new();

        let mut dependencies: BTreeMap<String, DependencySpec> = BTreeMap::new();
        let mut dev_dependencies: BTreeMap<String, DependencySpec> = BTreeMap::new();
        let mut saw_deps = false;
        let mut saw_dev_deps = false;

        let mut saw_host = false;
        let mut host_crate: Option<String> = None;
        let mut host_version: Option<String> = None;
        let mut host_feature: Option<String> = None;
        let mut host_shim: Option<String> = None;
        let mut seen_host_keys: BTreeSet<String> = BTreeSet::new();

        let mut saw_effects = false;
        let mut eff_requires: Vec<String> = Vec::new();
        let mut eff_provides: Vec<String> = Vec::new();
        let mut seen_eff_keys: BTreeSet<String> = BTreeSet::new();

        let mut saw_build = false;
        let mut build_cfg = BuildProfileConfig::default();
        let mut seen_build_keys: BTreeSet<String> = BTreeSet::new();

        let mut saw_fmt = false;
        let mut fmt_cfg = FmtConfig::default();
        let mut seen_fmt_keys: BTreeSet<String> = BTreeSet::new();

        let flush_bin = |in_bin: bool,
                         bins: &mut Vec<BinTarget>,
                         cur_name: &mut Option<String>,
                         cur_path: &mut Option<String>,
                         cur_build: &mut BuildProfileConfig,
                         saw_build_cfg: &mut bool,
                         seen: &mut BTreeSet<String>|
         -> Result<(), String> {
            if !in_bin {
                return Ok(());
            }
            seen.clear();
            let bname = cur_name
                .take()
                .ok_or_else(|| "Could not parse manifest file: `[[bin]]` missing required `name`".to_string())?;
            let bpath = cur_path
                .take()
                .ok_or_else(|| format!("Could not parse manifest file: `[[bin]]` `{}` missing required `path`", bname))?;
            let bld = if *saw_build_cfg {
                *saw_build_cfg = false;
                Some(std::mem::take(cur_build))
            } else {
                None
            };
            bins.push(BinTarget {
                name: bname,
                path: bpath,
                build: bld,
            });
            Ok(())
        };

        let raw_lines: Vec<&str> = source.lines().collect();
        let mut idx = 0usize;
        while idx < raw_lines.len() {
            let line_no = idx + 1;
            let raw_line = raw_lines[idx];
            idx += 1;
            let line = strip_toml_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            if line.starts_with("[[") {
                if !line.ends_with("]]") {
                    return Err(format!(
                        "Could not parse manifest file: unclosed array-table header on line {}",
                        line_no
                    ));
                }
                flush_bin(
                    matches!(section, Section::Bin | Section::BinBuild),
                    &mut bins,
                    &mut cur_bin_name,
                    &mut cur_bin_path,
                    &mut cur_bin_build,
                    &mut saw_bin_build,
                    &mut seen_bin_keys,
                )?;
                let header = line[2..line.len() - 2].trim();
                section = match header {
                    "bin" => Section::Bin,
                    other => {
                        return Err(format!(
                            "Could not parse manifest file: unknown array-table `[[{}]]` on line {}",
                            other, line_no
                        ));
                    }
                };
                continue;
            }
            if line.starts_with('[') {
                if !line.ends_with(']') {
                    return Err(format!(
                        "Could not parse manifest file: unclosed section header on line {}",
                        line_no
                    ));
                }
                let header = line[1..line.len() - 1].trim();
                if header == "bin.build" {
                    if section != Section::Bin {
                        return Err(format!(
                            "Could not parse manifest file: `[bin.build]` must immediately follow `[[bin]]` on line {}",
                            line_no
                        ));
                    }
                    section = Section::BinBuild;
                    continue;
                }
                flush_bin(
                    matches!(section, Section::Bin | Section::BinBuild),
                    &mut bins,
                    &mut cur_bin_name,
                    &mut cur_bin_path,
                    &mut cur_bin_build,
                    &mut saw_bin_build,
                    &mut seen_bin_keys,
                )?;
                section = match header {
                    "workspace" => {
                        if saw_workspace {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[workspace]` section on line {}",
                                line_no
                            ));
                        }
                        saw_workspace = true;
                        Section::Workspace
                    }
                    "package" => {
                        if saw_package {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[package]` section on line {}",
                                line_no
                            ));
                        }
                        saw_package = true;
                        Section::Package
                    }
                    "dependencies" => {
                        if saw_deps {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[dependencies]` section on line {}",
                                line_no
                            ));
                        }
                        saw_deps = true;
                        Section::Dependencies
                    }
                    "dev-dependencies" => {
                        if saw_dev_deps {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[dev-dependencies]` section on line {}",
                                line_no
                            ));
                        }
                        saw_dev_deps = true;
                        Section::DevDependencies
                    }
                    "host" => {
                        if saw_host {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[host]` section on line {}",
                                line_no
                            ));
                        }
                        saw_host = true;
                        Section::Host
                    }
                    "effects" => {
                        if saw_effects {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[effects]` section on line {}",
                                line_no
                            ));
                        }
                        saw_effects = true;
                        Section::Effects
                    }
                    "build" => {
                        if saw_build {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[build]` section on line {}",
                                line_no
                            ));
                        }
                        saw_build = true;
                        Section::Build
                    }
                    "fmt" => {
                        if saw_fmt {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[fmt]` section on line {}",
                                line_no
                            ));
                        }
                        saw_fmt = true;
                        Section::Fmt
                    }
                    other => {
                        return Err(format!(
                            "Could not parse manifest file: unknown section `[{}]` on line {}",
                            other, line_no
                        ))
                    }
                };
                continue;
            }

            let Some((raw_key, raw_val)) = line.split_once('=') else {
                return Err(format!(
                    "Could not parse manifest file: expected `key = value` on line {}",
                    line_no
                ));
            };
            let key = raw_key.trim();
            let mut val_owned = raw_val.trim().to_string();
            if val_owned.starts_with('[') || val_owned.starts_with('{') {
                let mut delim_state = TomlDelimiterState::default();
                delim_state.feed(&val_owned);
                while idx < raw_lines.len() && !delim_state.is_balanced() {
                    let cont = strip_toml_comment(raw_lines[idx]).trim();
                    idx += 1;
                    if !cont.is_empty() {
                        val_owned.push(' ');
                        val_owned.push_str(cont);
                        delim_state.feed(" ");
                        delim_state.feed(cont);
                    }
                }
            }
            let val = val_owned.trim();
            if key.is_empty() {
                return Err(format!(
                    "Could not parse manifest file: empty key on line {}",
                    line_no
                ));
            }

            match section {
                Section::Root => {
                    return Err(format!(
                        "Could not parse manifest file: key `{}` must appear inside a table section (line {})",
                        key, line_no
                    ));
                }
                Section::Workspace => match key {
                    "members" => {
                        if ws_members.is_some() {
                            return Err(format!(
                                "Could not parse manifest file: duplicate `[workspace].members` on line {}",
                                line_no
                            ));
                        }
                        ws_members = Some(parse_toml_string_array(val, line_no)?);
                    }
                    other => {
                        return Err(format!(
                            "Could not parse manifest file: unknown `[workspace]` key `{}` on line {}",
                            other, line_no
                        ));
                    }
                },
                Section::Package => {
                    if !seen_pkg_keys.insert(key.to_string()) {
                        return Err(format!(
                            "Could not parse manifest file: duplicate `[package]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                    match key {
                        "name" => name = Some(parse_toml_string(val, line_no)?),
                        "version" => version = Some(parse_toml_string(val, line_no)?),
                        "edition" => edition = Some(parse_toml_string(val, line_no)?),
                        "default-run" => default_run = Some(parse_toml_string(val, line_no)?),
                        "authors" => authors = parse_toml_string_array(val, line_no)?,
                        "readme" => readme = Some(parse_toml_string(val, line_no)?),
                        "license" => license = Some(parse_toml_string(val, line_no)?),
                        "repository" => repository = Some(parse_toml_string(val, line_no)?),
                        "documentation" => documentation = Some(parse_toml_string(val, line_no)?),
                        other => {
                            return Err(format!(
                                "Could not parse manifest file: unknown `[package]` key `{}` on line {}",
                                other, line_no
                            ))
                        }
                    }
                }
                Section::Bin => {
                    if !seen_bin_keys.insert(key.to_string()) {
                        return Err(format!(
                            "Could not parse manifest file: duplicate `[[bin]]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                    match key {
                        "name" => cur_bin_name = Some(parse_toml_string(val, line_no)?),
                        "path" => cur_bin_path = Some(parse_toml_string(val, line_no)?),
                        other => {
                            if cur_bin_build.parse_key(other, val, line_no)? {
                                saw_bin_build = true;
                            } else {
                                return Err(format!(
                                    "Could not parse manifest file: unknown `[[bin]]` key `{}` on line {}",
                                    other, line_no
                                ));
                            }
                        }
                    }
                }
                Section::Dependencies => {
                    let spec = parse_dependency_spec(key, val, line_no)?;
                    if dependencies.insert(key.to_string(), spec).is_some() {
                        return Err(format!(
                            "Could not parse manifest file: duplicate dependency `{}` on line {}",
                            key, line_no
                        ));
                    }
                }
                Section::DevDependencies => {
                    let spec = parse_dependency_spec(key, val, line_no)?;
                    if dev_dependencies.insert(key.to_string(), spec).is_some() {
                        return Err(format!(
                            "Could not parse manifest file: duplicate dev-dependency `{}` on line {}",
                            key, line_no
                        ));
                    }
                }
                Section::Host => {
                    if !seen_host_keys.insert(key.to_string()) {
                        return Err(format!(
                            "Could not parse manifest file: duplicate `[host]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                    match key {
                        "crate" => host_crate = Some(parse_toml_string(val, line_no)?),
                        "version" => host_version = Some(parse_toml_string(val, line_no)?),
                        "feature" => host_feature = Some(parse_toml_string(val, line_no)?),
                        "shim" => host_shim = Some(parse_toml_string(val, line_no)?),
                        other => {
                            return Err(format!(
                                "Could not parse manifest file: unknown `[host]` key `{}` on line {}",
                                other, line_no
                            ));
                        }
                    }
                }
                Section::Effects => {
                    if !seen_eff_keys.insert(key.to_string()) {
                        return Err(format!(
                            "Could not parse manifest file: duplicate `[effects]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                    match key {
                        "requires" => eff_requires = parse_toml_string_array(val, line_no)?,
                        "provides" => eff_provides = parse_toml_string_array(val, line_no)?,
                        other => {
                            return Err(format!(
                                "Could not parse manifest file: unknown `[effects]` key `{}` on line {}",
                                other, line_no
                            ));
                        }
                    }
                }
                Section::Build => {
                    if !seen_build_keys.insert(key.to_string()) {
                        return Err(format!(
                            "Could not parse manifest file: duplicate `[build]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                    if !build_cfg.parse_key(key, val, line_no)? {
                        return Err(format!(
                            "Could not parse manifest file: unknown `[build]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                }
                Section::BinBuild => {
                    if !seen_bin_keys.insert(key.to_string()) {
                        return Err(format!(
                            "Could not parse manifest file: duplicate `[bin.build]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                    if cur_bin_build.parse_key(key, val, line_no)? {
                        saw_bin_build = true;
                    } else {
                        return Err(format!(
                            "Could not parse manifest file: unknown `[bin.build]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                }
                Section::Fmt => {
                    if !seen_fmt_keys.insert(key.to_string()) {
                        return Err(format!(
                            "Could not parse manifest file: duplicate `[fmt]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                    match key {
                        "multi-recite-name" => {
                            fmt_cfg.multi_recite_name = parse_toml_bool(val, line_no)?;
                        }
                        other => {
                            return Err(format!(
                                "Could not parse manifest file: unknown `[fmt]` key `{}` on line {}",
                                other, line_no
                            ));
                        }
                    }
                }
            }
        }

        flush_bin(
            matches!(section, Section::Bin | Section::BinBuild),
            &mut bins,
            &mut cur_bin_name,
            &mut cur_bin_path,
            &mut cur_bin_build,
            &mut saw_bin_build,
            &mut seen_bin_keys,
        )?;

        let package = if saw_package {
            let name = name.ok_or_else(|| {
                "Could not parse manifest file: missing required `[package].name`".to_string()
            })?;
            let version = version.ok_or_else(|| {
                "Could not parse manifest file: missing required `[package].version`".to_string()
            })?;
            Some(Package {
                name,
                version,
                edition,
                default_run,
                authors,
                readme,
                license,
                repository,
                documentation,
            })
        } else {
            None
        };

        let workspace = if saw_workspace {
            let members = ws_members.ok_or_else(|| {
                "Could not parse manifest file: `[workspace]` missing required `members`".to_string()
            })?;
            Some(WorkspaceConfig { members })
        } else {
            None
        };

        if package.is_none() && workspace.is_none() {
            return Err(
                "Could not parse manifest file: missing required `[package]` or `[workspace]` section"
                    .to_string(),
            );
        }

        let host = if saw_host {
            let crate_name = host_crate.ok_or_else(|| {
                "Could not parse manifest file: `[host]` missing required `crate`".to_string()
            })?;
            Some(HostMetadata {
                crate_name,
                version: host_version,
                feature: host_feature,
                shim: host_shim,
            })
        } else {
            None
        };

        let effects = if saw_effects {
            Some(EffectsMetadata {
                requires: eff_requires,
                provides: eff_provides,
            })
        } else {
            None
        };

        let build = if saw_build { Some(build_cfg) } else { None };
        let fmt = if saw_fmt { Some(fmt_cfg) } else { None };

        Ok(Manifest {
            package,
            workspace,
            bins,
            dependencies,
            dev_dependencies,
            host,
            effects,
            build,
            fmt,
        })
    }
}

impl WorkspaceContext {
    /// Discovers the enclosing package and (if present) workspace starting at
    /// `start_path`.
    pub fn discover(start_path: &Path) -> Result<WorkspaceContext, String> {
        let raw_abs = if start_path.is_absolute() {
            start_path.to_path_buf()
        } else {
            std::env::current_dir()
                .map_err(|e| format!("Unable to resolve current directory: {}", e))?
                .join(start_path)
        };
        let abs_start = normalize_lexical_path(&raw_abs);
        let search_dir = if abs_start.is_file() {
            abs_start.parent().unwrap_or(&abs_start)
        } else {
            &abs_start
        };

        let (current_manifest, current_root_ref) = Manifest::find_nearest(search_dir)?;
        let current_root = current_root_ref.to_path_buf();

        // Check if `current_manifest` itself declares `[workspace]`.
        if let Some(ref ws_cfg) = current_manifest.workspace {
            let members = expand_workspace_members(&current_root, &current_manifest, ws_cfg)?;
            return Ok(WorkspaceContext {
                lock_root: current_root.clone(),
                current_root,
                current_manifest,
                is_workspace: true,
                members,
            });
        }

        // Otherwise, walk ancestors to see if an enclosing `[workspace]` lists
        // `current_root` as a member.
        if let Some((lock_root, _, members)) = find_enclosing_workspace(&current_root)? {
            return Ok(WorkspaceContext {
                lock_root,
                current_root,
                current_manifest,
                is_workspace: true,
                members,
            });
        }

        // Standalone single package.
        let pkg = current_manifest.pkg()?;
        let member = WorkspaceMember {
            name: pkg.name.clone(),
            root: current_root.clone(),
            manifest: current_manifest.clone(),
        };
        Ok(WorkspaceContext {
            lock_root: current_root.clone(),
            current_root,
            current_manifest,
            is_workspace: false,
            members: vec![member],
        })
    }

    /// Selects one or more packages to operate on (used by `kk check`,
    /// `kk test`, `kk tree`, `kk update`).
    pub fn select_packages(&self, pkg_filter: Option<&str>) -> Result<Vec<WorkspaceMember>, String> {
        if let Some(target_name) = pkg_filter {
            let found = self
                .members
                .iter()
                .find(|m| m.name == target_name)
                .cloned()
                .ok_or_else(|| {
                    let avail: Vec<&str> = self.members.iter().map(|m| m.name.as_str()).collect();
                    format!(
                        "Package `{}` not found in workspace (available: {})",
                        target_name,
                        avail.join(", ")
                    )
                })?;
            return Ok(vec![found]);
        }
        if self.current_manifest.is_virtual_workspace() {
            return Ok(self.members.clone());
        }
        // When invoked inside a specific package (even within a workspace),
        // default to that package unless it is the workspace root itself with
        // multiple members.
        let canon_cur =
            fs::canonicalize(&self.current_root).unwrap_or_else(|_| self.current_root.clone());
        let canon_lock =
            fs::canonicalize(&self.lock_root).unwrap_or_else(|_| self.lock_root.clone());
        if self.is_workspace && canon_cur == canon_lock {
            return Ok(self.members.clone());
        }
        let pkg = self.current_manifest.pkg()?;
        Ok(vec![WorkspaceMember {
            name: pkg.name.clone(),
            root: self.current_root.clone(),
            manifest: self.current_manifest.clone(),
        }])
    }

    /// Selects exactly one package (used by `kk run`, `kk build`, `kk doc`,
    /// `kk add`).
    pub fn select_single_package(
        &self,
        pkg_filter: Option<&str>,
        action: &str,
    ) -> Result<WorkspaceMember, String> {
        if let Some(target_name) = pkg_filter {
            return self
                .members
                .iter()
                .find(|m| m.name == target_name)
                .cloned()
                .ok_or_else(|| {
                    let avail: Vec<&str> = self.members.iter().map(|m| m.name.as_str()).collect();
                    format!(
                        "Package `{}` not found in workspace (available: {})",
                        target_name,
                        avail.join(", ")
                    )
                });
        }
        if let Some(ref pkg) = self.current_manifest.package {
            return Ok(WorkspaceMember {
                name: pkg.name.clone(),
                root: self.current_root.clone(),
                manifest: self.current_manifest.clone(),
            });
        }
        if self.members.len() == 1 {
            return Ok(self.members[0].clone());
        }
        let avail: Vec<&str> = self.members.iter().map(|m| m.name.as_str()).collect();
        Err(format!(
            "Virtual workspace requires `-p <pkg>` for `{}` (available packages: {})",
            action,
            avail.join(", ")
        ))
    }
}

/// Checks whether a raw (possibly otherwise malformed) `Umibudo.toml` under
/// `ws_dir` declares a `[workspace].members` pattern claiming `rel`, so errors
/// in an enclosing workspace manifest that owns a package are surfaced instead
/// of silently ignored.
fn raw_manifest_workspace_claims_rel(ws_dir: &Path, rel: &Path) -> bool {
    let Ok(raw) = read_regular_utf8_nofollow_bounded(&ws_dir.join(MANIFEST), MAX_MANIFEST_BYTES)
    else {
        return false;
    };
    let lines: Vec<&str> = raw.lines().collect();
    let mut in_workspace = false;
    let mut idx = 0usize;
    while idx < lines.len() {
        let line_no = idx + 1;
        let line = strip_toml_comment(lines[idx]).trim();
        idx += 1;
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            in_workspace =
                !line.starts_with("[[") && line[1..line.len() - 1].trim() == "workspace";
            continue;
        }
        if !in_workspace {
            continue;
        }
        let Some((raw_key, raw_val)) = line.split_once('=') else {
            continue;
        };
        if raw_key.trim() != "members" {
            continue;
        }
        let mut val_owned = raw_val.trim().to_string();
        if val_owned.starts_with('[') {
            let mut delim_state = TomlDelimiterState::default();
            delim_state.feed(&val_owned);
            while idx < lines.len() && !delim_state.is_balanced() {
                let cont = strip_toml_comment(lines[idx]).trim();
                idx += 1;
                if !cont.is_empty() {
                    val_owned.push(' ');
                    val_owned.push_str(cont);
                    delim_state.feed(" ");
                    delim_state.feed(cont);
                }
            }
        }
        if let Ok(members) = parse_toml_string_array(val_owned.trim(), line_no) {
            return workspace_patterns_claim_rel(&members, rel);
        }
        return false;
    }
    false
}

/// Walks bounded ancestors of `current_root` looking for an enclosing
/// `[workspace]` manifest that genuinely claims `current_root` as a member.
fn find_enclosing_workspace(
    current_root: &Path,
) -> Result<Option<(PathBuf, Manifest, Vec<WorkspaceMember>)>, String> {
    let canon_current =
        fs::canonicalize(current_root).unwrap_or_else(|_| current_root.to_path_buf());
    let mut ancestor = current_root.parent();
    for _ in 0..MAX_MANIFEST_ANCESTOR_STEPS {
        let Some(dir) = ancestor else {
            break;
        };
        if fs::symlink_metadata(dir.join(MANIFEST)).is_ok() {
            let rel_opt = current_root.strip_prefix(dir).ok();
            match Manifest::load_from_dir(dir) {
                Ok(anc_manifest) => {
                    if let Some(ref ws_cfg) = anc_manifest.workspace {
                        let claims_current = rel_opt
                            .is_some_and(|rel| workspace_patterns_claim_rel(&ws_cfg.members, rel));
                        let members = match expand_workspace_members(dir, &anc_manifest, ws_cfg) {
                            Ok(m) => m,
                            Err(err) if claims_current => return Err(err),
                            Err(_) => {
                                ancestor = dir.parent();
                                continue;
                            }
                        };
                        let contains_current = members.iter().any(|m| {
                            fs::canonicalize(&m.root)
                                .unwrap_or_else(|_| m.root.clone())
                                == canon_current
                        });
                        if contains_current {
                            return Ok(Some((dir.to_path_buf(), anc_manifest, members)));
                        }
                    }
                }
                Err(err) => {
                    if rel_opt.is_some_and(|rel| raw_manifest_workspace_claims_rel(dir, rel)) {
                        return Err(err);
                    }
                }
            }
        }
        ancestor = dir.parent();
    }
    Ok(None)
}

fn expand_workspace_members(
    ws_root: &Path,
    ws_manifest: &Manifest,
    ws_cfg: &WorkspaceConfig,
) -> Result<Vec<WorkspaceMember>, String> {
    let mut member_dirs: Vec<PathBuf> = Vec::new();
    let mut seen_canon: BTreeSet<PathBuf> = BTreeSet::new();
    let canon_ws = fs::canonicalize(ws_root).map_err(|e| {
        format!(
            "Could not canonicalize workspace root `{}`: {}",
            ws_root.display(),
            e
        )
    })?;

    // If the workspace root itself also has `[package]`, include it first.
    if ws_manifest.package.is_some() {
        seen_canon.insert(canon_ws.clone());
        member_dirs.push(ws_root.to_path_buf());
    }

    for pattern in &ws_cfg.members {
        validate_workspace_member_pattern(pattern)?;
        if let Some(prefix) = pattern.strip_suffix("/*") {
            let parent = if prefix.is_empty() {
                ws_root.to_path_buf()
            } else {
                ws_root.join(prefix)
            };
            let meta = fs::symlink_metadata(&parent).map_err(|e| {
                format!(
                    "Workspace member glob `{}` base `{}` could not be read: {}",
                    pattern,
                    parent.display(),
                    e
                )
            })?;
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(format!(
                    "Security error: workspace member glob base `{}` cannot be a symlink or non-directory",
                    parent.display()
                ));
            }
            verify_no_symlink_components_under(ws_root, &parent)?;
            let mut entries: Vec<PathBuf> = fs::read_dir(&parent)
                .map_err(|e| format!("Could not read `{}`: {}", parent.display(), e))?
                .flatten()
                .map(|e| e.path())
                .collect();
            entries.sort();
            for entry in entries {
                let Ok(em) = fs::symlink_metadata(&entry) else {
                    continue;
                };
                if em.file_type().is_symlink() || !em.file_type().is_dir() {
                    continue;
                }
                if fs::symlink_metadata(entry.join(MANIFEST))
                    .map(|m| !m.file_type().is_symlink() && m.file_type().is_file())
                    .unwrap_or(false)
                {
                    let canon = fs::canonicalize(&entry).map_err(|e| {
                        format!(
                            "Could not canonicalize workspace member `{}`: {}",
                            entry.display(),
                            e
                        )
                    })?;
                    if !canon.starts_with(&canon_ws) {
                        return Err(format!(
                            "Security error: workspace member `{}` escapes workspace root",
                            entry.display()
                        ));
                    }
                    if seen_canon.insert(canon) {
                        member_dirs.push(entry);
                    }
                }
            }
        } else {
            let member_dir = ws_root.join(pattern);
            let meta = fs::symlink_metadata(&member_dir).map_err(|_| {
                format!(
                    "Workspace member `{}` not found at `{}`",
                    pattern,
                    member_dir.display()
                )
            })?;
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(format!(
                    "Security error: workspace member `{}` at `{}` must be a real directory (not a symlink)",
                    pattern,
                    member_dir.display()
                ));
            }
            verify_no_symlink_components_under(ws_root, &member_dir)?;
            let canon = fs::canonicalize(&member_dir).map_err(|e| {
                format!(
                    "Could not canonicalize workspace member `{}`: {}",
                    member_dir.display(),
                    e
                )
            })?;
            if !canon.starts_with(&canon_ws) {
                return Err(format!(
                    "Security error: workspace member `{}` escapes workspace root",
                    pattern
                ));
            }
            if seen_canon.insert(canon) {
                member_dirs.push(member_dir);
            }
        }
    }

    let mut members: Vec<WorkspaceMember> = Vec::new();
    let mut seen_names: BTreeSet<String> = BTreeSet::new();
    for dir in member_dirs {
        let m = Manifest::load_from_dir(&dir)?;
        if m.workspace.is_some()
            && fs::canonicalize(&dir).ok().as_ref() != Some(&canon_ws)
        {
            return Err(format!(
                "Nested `[workspace]` manifest at `{}` is not permitted inside workspace `{}`",
                dir.display(),
                ws_root.display()
            ));
        }
        let pkg = m.pkg().map_err(|_| {
            format!(
                "Workspace member at `{}` must declare a `[package]` section",
                dir.display()
            )
        })?;
        if !seen_names.insert(pkg.name.clone()) {
            return Err(format!(
                "Duplicate package name `{}` in workspace `{}`",
                pkg.name,
                ws_root.display()
            ));
        }
        members.push(WorkspaceMember {
            name: pkg.name.clone(),
            root: dir,
            manifest: m,
        });
    }
    if members.is_empty() {
        return Err(format!(
            "`[workspace].members` in `{}` matched zero member packages",
            ws_root.join(MANIFEST).display()
        ));
    }
    members.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(members)
}

fn workspace_patterns_claim_rel(patterns: &[String], rel: &Path) -> bool {
    let rel_str = rel.to_string_lossy().replace('\\', "/");
    let rel_norm = rel_str.trim_start_matches("./").trim_end_matches('/');
    for pat in patterns {
        let pat_norm = pat.trim_start_matches("./");
        if let Some(prefix) = pat_norm.strip_suffix("/*") {
            if prefix.is_empty() {
                if !rel_norm.is_empty() && !rel_norm.contains('/') {
                    return true;
                }
            } else if let Some(rest) = rel_norm.strip_prefix(prefix).and_then(|s| s.strip_prefix('/')) {
                if !rest.is_empty() && !rest.contains('/') {
                    return true;
                }
            }
        } else if pat_norm.trim_end_matches('/') == rel_norm {
            return true;
        }
    }
    false
}

/// Discovers all binary targets for a package:
/// 1. Explicit `[[bin]]` entries in `Umibudo.toml`
/// 2. Default `src/main.kk` (named after `[package].name` unless claimed by `[[bin]]`)
/// 3. Auto-discovered `src/bin/<name>.kk` and `src/bin/<name>/main.kk`
pub fn discover_bins(pkg_root: &Path, manifest: &Manifest) -> Result<Vec<ResolvedTarget>, String> {
    let pkg = manifest.pkg()?;
    let canon_root = fs::canonicalize(pkg_root).map_err(|e| {
        format!(
            "Could not canonicalize package root `{}`: {}",
            pkg_root.display(),
            e
        )
    })?;
    let mut targets: BTreeMap<String, ResolvedTarget> = BTreeMap::new();
    let mut claimed_canon_paths: BTreeSet<PathBuf> = BTreeSet::new();

    for bin in &manifest.bins {
        validate_relative_package_path("[[bin]].path", &bin.path, true)?;
        let full = pkg_root.join(&bin.path);
        let meta = fs::symlink_metadata(&full).map_err(|_| {
            format!(
                "Binary target `{}` declared in `[[bin]]` not found at `{}`",
                bin.name,
                full.display()
            )
        })?;
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return Err(format!(
                "Security error: `[[bin]]` target `{}` at `{}` must be a regular non-symlink file",
                bin.name,
                full.display()
            ));
        }
        verify_no_symlink_components_under(pkg_root, &full)?;
        let canon_full = fs::canonicalize(&full).map_err(|e| {
            format!(
                "Could not canonicalize `[[bin]]` target `{}` at `{}`: {}",
                bin.name,
                full.display(),
                e
            )
        })?;
        if !canon_full.starts_with(&canon_root) {
            return Err(format!(
                "Security error: `[[bin]]` target `{}` escapes package root",
                bin.name
            ));
        }
        claimed_canon_paths.insert(canon_full);
        targets.insert(
            bin.name.clone(),
            ResolvedTarget {
                name: bin.name.clone(),
                path: full,
                kind: TargetKind::Bin,
            },
        );
    }

    let src_dir = pkg_root.join(SOURCE);
    if let Ok(sm) = fs::symlink_metadata(&src_dir) {
        if sm.file_type().is_symlink() {
            return Err(format!(
                "Security error: `{}` cannot be a symlink",
                src_dir.display()
            ));
        }
    }

    let main_kk = src_dir.join("main.kk");
    if let Ok(meta) = fs::symlink_metadata(&main_kk) {
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: `{}` cannot be a symlink",
                main_kk.display()
            ));
        }
        if meta.file_type().is_file() {
            let canon_main = fs::canonicalize(&main_kk).unwrap_or_else(|_| main_kk.clone());
            if !claimed_canon_paths.contains(&canon_main) && !targets.contains_key(&pkg.name) {
                targets.insert(
                    pkg.name.clone(),
                    ResolvedTarget {
                        name: pkg.name.clone(),
                        path: main_kk,
                        kind: TargetKind::Bin,
                    },
                );
            }
        }
    }

    let bin_dir = pkg_root.join(SOURCE).join("bin");
    if let Ok(bm) = fs::symlink_metadata(&bin_dir) {
        if bm.file_type().is_symlink() {
            return Err(format!(
                "Security error: `{}` cannot be a symlink",
                bin_dir.display()
            ));
        }
        if bm.file_type().is_dir() {
            collect_dir_targets(&bin_dir, TargetKind::Bin, &claimed_canon_paths, &mut targets)?;
        }
    }

    Ok(targets.into_values().collect())
}

/// Discovers all runnable example targets in `examples/<name>.kk` and
/// `examples/<name>/main.kk`.
pub fn discover_examples(pkg_root: &Path) -> Result<Vec<ResolvedTarget>, String> {
    let mut targets: BTreeMap<String, ResolvedTarget> = BTreeMap::new();
    let ex_dir = pkg_root.join("examples");
    let em = match fs::symlink_metadata(&ex_dir) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("Could not inspect `{}`: {}", ex_dir.display(), e)),
    };
    if em.file_type().is_symlink() {
        return Err(format!(
            "Security error: `{}` cannot be a symlink",
            ex_dir.display()
        ));
    }
    if em.file_type().is_dir() {
        let empty = BTreeSet::new();
        collect_dir_targets(&ex_dir, TargetKind::Example, &empty, &mut targets)?;
    }
    Ok(targets.into_values().collect())
}

fn collect_dir_targets(
    dir: &Path,
    kind: TargetKind,
    claimed_paths: &BTreeSet<PathBuf>,
    targets: &mut BTreeMap<String, ResolvedTarget>,
) -> Result<(), String> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("Could not read `{}`: {}", dir.display(), e))?
        .flatten()
        .map(|e| e.path())
        .collect();
    entries.sort();

    let mut auto_seen: BTreeMap<String, PathBuf> = BTreeMap::new();
    for entry in entries {
        let Ok(meta) = fs::symlink_metadata(&entry) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: symlink `{}` is forbidden inside `{}`",
                entry.display(),
                dir.display()
            ));
        }
        if meta.file_type().is_file()
            && entry.extension().and_then(|e| e.to_str()) == Some("kk")
        {
            let canon_entry = fs::canonicalize(&entry).unwrap_or_else(|_| entry.clone());
            if claimed_paths.contains(&canon_entry) {
                continue;
            }
            let Some(stem) = entry.file_stem().and_then(|s| s.to_str()).map(str::to_string) else {
                continue;
            };
            if !is_valid_dep_name(&stem) {
                continue;
            }
            if let Some(prev) = auto_seen.insert(stem.clone(), entry.clone()) {
                return Err(format!(
                    "Duplicate target `{}`: both `{}` and `{}` exist",
                    stem,
                    prev.display(),
                    entry.display()
                ));
            }
            targets.entry(stem.clone()).or_insert_with(|| ResolvedTarget {
                name: stem,
                path: entry,
                kind,
            });
        } else if meta.file_type().is_dir() {
            let main_kk = entry.join("main.kk");
            let mm = match fs::symlink_metadata(&main_kk) {
                Ok(m) => m,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(format!("Could not inspect `{}`: {}", main_kk.display(), e)),
            };
            if mm.file_type().is_symlink() || !mm.file_type().is_file() {
                return Err(format!(
                    "Security error: `{}` must be a regular non-symlink file",
                    main_kk.display()
                ));
            }
            let canon_main = fs::canonicalize(&main_kk).unwrap_or_else(|_| main_kk.clone());
            if claimed_paths.contains(&canon_main) {
                continue;
            }
            let Some(name) = entry.file_name().and_then(|s| s.to_str()) else {
                continue;
            };
            if !is_valid_dep_name(name) {
                continue;
            }
            if let Some(prev) = auto_seen.insert(name.to_string(), main_kk.clone()) {
                return Err(format!(
                    "Duplicate target `{}`: both `{}` and `{}` exist",
                    name,
                    prev.display(),
                    main_kk.display()
                ));
            }
            targets
                .entry(name.to_string())
                .or_insert_with(|| ResolvedTarget {
                    name: name.to_string(),
                    path: main_kk,
                    kind,
                });
        }
    }
    Ok(())
}

/// Selects the runnable binary or example target for `kk run` / `kk build`.
pub fn select_run_target(
    pkg_root: &Path,
    manifest: &Manifest,
    bin_name: Option<&str>,
    example_name: Option<&str>,
) -> Result<ResolvedTarget, String> {
    if bin_name.is_some() && example_name.is_some() {
        return Err("Cannot specify both `--bin` and `--example`".to_string());
    }
    let pkg = manifest.pkg()?;

    if let Some(ex) = example_name {
        let examples = discover_examples(pkg_root)?;
        return examples
            .into_iter()
            .find(|t| t.name == ex)
            .ok_or_else(|| {
                let avail: Vec<String> = discover_examples(pkg_root)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|t| t.name)
                    .collect();
                if avail.is_empty() {
                    format!("Example `{}` not found (no `examples/*.kk` files exist)", ex)
                } else {
                    format!(
                        "Example `{}` not found (available examples: {})",
                        ex,
                        avail.join(", ")
                    )
                }
            });
    }

    let bins = discover_bins(pkg_root, manifest)?;
    if let Some(requested) = bin_name {
        return bins
            .into_iter()
            .find(|t| t.name == requested)
            .ok_or_else(|| {
                let avail: Vec<String> = discover_bins(pkg_root, manifest)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|t| t.name)
                    .collect();
                if avail.is_empty() {
                    format!("Binary target `{}` not found in package `{}`", requested, pkg.name)
                } else {
                    format!(
                        "Binary target `{}` not found in package `{}` (available binaries: {})",
                        requested,
                        pkg.name,
                        avail.join(", ")
                    )
                }
            });
    }

    if let Some(ref dr) = pkg.default_run {
        if let Some(found) = bins.iter().find(|t| t.name == *dr).cloned() {
            return Ok(found);
        }
        return Err(format!(
            "`[package].default-run = \"{}\"` does not match any binary target in `{}`",
            dr, pkg.name
        ));
    }
    if bins.len() == 1 {
        return Ok(bins.into_iter().next().unwrap());
    }
    if let Some(main_target) = bins.iter().find(|t| t.name == pkg.name).cloned() {
        return Ok(main_target);
    }
    if bins.is_empty() {
        // Fall back to `src/lib.kk` for library-only packages (preserving existing `kk run` behavior).
        let lib_kk = pkg_root.join(SOURCE).join("lib.kk");
        if let Ok(lm) = fs::symlink_metadata(&lib_kk) {
            if lm.file_type().is_symlink() {
                return Err(format!(
                    "Security error: `{}` cannot be a symlink",
                    lib_kk.display()
                ));
            }
            if lm.file_type().is_file() {
                return Ok(ResolvedTarget {
                    name: pkg.name.clone(),
                    path: lib_kk,
                    kind: TargetKind::Lib,
                });
            }
        }
        return Err(format!(
            "Package `{}` has no binary target (`src/main.kk`, `src/bin/<name>.kk`, or `[[bin]]`)",
            pkg.name
        ));
    }
    let names: Vec<&str> = bins.iter().map(|b| b.name.as_str()).collect();
    Err(format!(
        "Package `{}` has multiple binary targets; select one with `--bin <name>` or set `[package].default-run` (available: {})",
        pkg.name,
        names.join(", ")
    ))
}

fn format_dep_caps_suffix(allow_effects: &[String], allow_macros: bool) -> String {
    let mut suffix = String::new();
    if !allow_effects.is_empty() {
        let mut sorted = allow_effects.to_vec();
        sorted.sort();
        let items: Vec<String> = sorted.iter().map(|e| toml_quote(e)).collect();
        suffix.push_str(&format!(", allow-effects = [{}]", items.join(", ")));
    }
    if allow_macros {
        suffix.push_str(", allow-macros = true");
    }
    suffix
}

fn render_dep_table(out: &mut String, deps: &BTreeMap<String, DependencySpec>) {
    for (k, spec) in deps {
        match spec {
            DependencySpec::Path {
                path,
                allow_effects,
                allow_macros,
            } => {
                out.push_str(&format!(
                    "{} = {{ path = {}{} }}\n",
                    k,
                    toml_quote(path),
                    format_dep_caps_suffix(allow_effects, *allow_macros)
                ));
            }
            DependencySpec::Git {
                git,
                rev,
                allow_effects,
                allow_macros,
            } => {
                out.push_str(&format!(
                    "{} = {{ git = {}, rev = {}{} }}\n",
                    k,
                    toml_quote(git),
                    toml_quote(rev),
                    format_dep_caps_suffix(allow_effects, *allow_macros)
                ));
            }
            DependencySpec::Unsupported(raw) => {
                out.push_str(&format!("{} = {}\n", k, toml_quote(raw)));
            }
        }
    }
}

fn validate_dep_map(
    pkg_name: &str,
    section: &str,
    deps: &BTreeMap<String, DependencySpec>,
) -> Result<(), String> {
    for (dep_name, spec) in deps {
        if !is_valid_dep_name(dep_name) {
            return Err(format!(
                "Invalid dependency name `{}` in `{}` {}: expected a lowercase kebab-case identifier",
                dep_name, pkg_name, section
            ));
        }
        match spec {
            DependencySpec::Path {
                path,
                allow_effects,
                ..
            } => {
                if path.trim().is_empty() || path.bytes().any(|b| b < 0x20 || b == 0x7f) {
                    return Err(format!(
                        "Dependency `{}` has an empty or control-character `path` in manifest",
                        dep_name
                    ));
                }
                validate_allow_effects(pkg_name, dep_name, allow_effects)?;
            }
            DependencySpec::Git {
                git,
                rev,
                allow_effects,
                ..
            } => {
                validate_git_url(git, true).map_err(|reason| {
                    format!(
                        "Dependency `{}` has an invalid `git` URL `{}`: {}",
                        dep_name, git, reason
                    )
                })?;
                if !is_valid_git_rev(rev) {
                    return Err(format!(
                        "Dependency `{}` must pin an exact 40-character hexadecimal git commit SHA in `rev` (got `{}`)",
                        dep_name, rev
                    ));
                }
                validate_allow_effects(pkg_name, dep_name, allow_effects)?;
            }
            DependencySpec::Unsupported(raw) => {
                return Err(format!(
                    "Dependency `{}` uses unsupported registry spec `{}`; Umibudo supports `{{ path = \"...\" }}` or commit-pinned `{{ git = \"...\", rev = \"<40-hex-sha>\" }}`",
                    dep_name, raw
                ));
            }
        }
    }
    Ok(())
}

fn validate_allow_effects(
    pkg_name: &str,
    dep_name: &str,
    allow_effects: &[String],
) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for eff in allow_effects {
        if !is_valid_effect_name(eff) {
            return Err(format!(
                "Invalid effect name `{}` in `allow-effects` for dependency `{}` of `{}` (expected uppercase Title-Kebab e.g. `Clock-Now`)",
                eff, dep_name, pkg_name
            ));
        }
        if !seen.insert(eff.as_str()) {
            return Err(format!(
                "Duplicate effect name `{}` in `allow-effects` for dependency `{}` of `{}`",
                eff, dep_name, pkg_name
            ));
        }
    }
    Ok(())
}

fn validate_workspace_member_pattern(pattern: &str) -> Result<(), String> {
    if pattern.trim().is_empty() || pattern.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err("Workspace member path cannot be empty or contain control characters".to_string());
    }
    if pattern.starts_with('/') || pattern.starts_with('\\') {
        return Err(format!(
            "Workspace member `{}` cannot be an absolute path",
            pattern
        ));
    }
    let check_part = pattern.strip_suffix("/*").unwrap_or(pattern);
    if check_part.is_empty() {
        return Err(format!(
            "Invalid workspace member pattern `{}` (use `./*` or `<dir>/*`)",
            pattern
        ));
    }
    if check_part.contains('*') || check_part.contains('?') || check_part.contains('[') {
        return Err(format!(
            "Unsupported glob `{}` in `[workspace].members` (only exact relative paths or trailing `/*` are supported)",
            pattern
        ));
    }
    let p = Path::new(check_part);
    if p.is_absolute() {
        return Err(format!(
            "Workspace member `{}` cannot be an absolute path",
            pattern
        ));
    }
    for comp in p.components() {
        if matches!(comp, Component::ParentDir | Component::RootDir | Component::Prefix(_)) {
            return Err(format!(
                "Workspace member `{}` cannot escape the workspace root with `..`",
                pattern
            ));
        }
    }
    Ok(())
}

fn validate_relative_package_path(field: &str, raw: &str, require_kk: bool) -> Result<(), String> {
    if raw.trim().is_empty() || raw.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err(format!(
            "`{}` cannot be empty or contain control characters",
            field
        ));
    }
    let p = Path::new(raw);
    if p.is_absolute() {
        return Err(format!("`{}` (`{}`) must be a relative path inside the package", field, raw));
    }
    for comp in p.components() {
        if matches!(comp, Component::ParentDir | Component::RootDir | Component::Prefix(_)) {
            return Err(format!(
                "`{}` (`{}`) cannot contain `..` or root prefixes",
                field, raw
            ));
        }
    }
    if require_kk && p.extension().and_then(|e| e.to_str()) != Some("kk") {
        return Err(format!("`{}` (`{}`) must end with `.kk`", field, raw));
    }
    Ok(())
}

fn is_valid_rust_crate_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
}

pub fn is_valid_effect_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_ascii_uppercase() {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
}

pub fn verify_no_symlink_components_under(base: &Path, target: &Path) -> Result<(), String> {
    let rel = target.strip_prefix(base).map_err(|_| {
        format!(
            "Security error: path `{}` escapes root `{}`",
            target.display(),
            base.display()
        )
    })?;
    let mut cur = base.to_path_buf();
    for comp in rel.components() {
        cur.push(comp);
        if matches!(comp, Component::CurDir) {
            continue;
        }
        let meta = fs::symlink_metadata(&cur)
            .map_err(|e| format!("Could not inspect `{}`: {}", cur.display(), e))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: symlink component `{}` is forbidden inside `{}`",
                cur.display(),
                base.display()
            ));
        }
    }
    Ok(())
}

#[derive(Default)]
struct TomlDelimiterState {
    bracket_depth: i32,
    brace_depth: i32,
    in_double: bool,
    in_single: bool,
    escaped: bool,
}

impl TomlDelimiterState {
    fn feed(&mut self, s: &str) {
        for ch in s.chars() {
            if self.in_double {
                if self.escaped {
                    self.escaped = false;
                } else if ch == '\\' {
                    self.escaped = true;
                } else if ch == '"' {
                    self.in_double = false;
                }
            } else if self.in_single {
                if ch == '\'' {
                    self.in_single = false;
                }
            } else {
                match ch {
                    '"' => self.in_double = true,
                    '\'' => self.in_single = true,
                    '[' => self.bracket_depth += 1,
                    ']' => self.bracket_depth -= 1,
                    '{' => self.brace_depth += 1,
                    '}' => self.brace_depth -= 1,
                    _ => {}
                }
            }
        }
    }

    fn is_balanced(&self) -> bool {
        !self.in_double && !self.in_single && self.bracket_depth <= 0 && self.brace_depth <= 0
    }
}

pub fn validate_host_port_entry(raw: &str) -> Result<(String, u16), String> {
    let trimmed = raw.trim();
    let Some((host_raw, port_str)) = trimmed.rsplit_once(':') else {
        return Err(format!(
            "Invalid TCP allowlist entry `{}` (expected `HOST:PORT`)",
            raw
        ));
    };
    let host = host_raw
        .trim()
        .trim_start_matches('[')
        .trim_end_matches(']')
        .trim();
    if host.is_empty() || host.bytes().any(|b| b <= 0x20 || b == 0x7f) {
        return Err(format!("Invalid host in TCP allowlist entry `{}`", raw));
    }
    let port: u16 = port_str
        .trim()
        .parse()
        .ok()
        .filter(|&p| p >= 1)
        .ok_or_else(|| format!("Invalid port in TCP allowlist entry `{}` (must be 1..=65535)", raw))?;
    Ok((host.to_string(), port))
}

fn toml_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn strip_toml_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (i, &b) in bytes.iter().enumerate() {
        if in_double {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_double = false;
            }
        } else if in_single {
            if b == b'\'' {
                in_single = false;
            }
        } else if b == b'"' {
            in_double = true;
        } else if b == b'\'' {
            in_single = true;
        } else if b == b'#' {
            return &line[..i];
        }
    }
    line
}

fn parse_toml_bool(val: &str, line_no: usize) -> Result<bool, String> {
    match val {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(format!(
            "Could not parse manifest file: expected `true` or `false` on line {}",
            line_no
        )),
    }
}

fn parse_toml_usize(val: &str, line_no: usize) -> Result<usize, String> {
    let clean: String = val.chars().filter(|&c| c != '_').collect();
    let parsed = clean.parse::<usize>().map_err(|_| {
        format!(
            "Could not parse manifest file: expected positive integer on line {}",
            line_no
        )
    })?;
    if parsed == 0 {
        return Err(format!(
            "Could not parse manifest file: expected positive integer (> 0) on line {}",
            line_no
        ));
    }
    Ok(parsed)
}

fn parse_toml_u64(val: &str, line_no: usize) -> Result<u64, String> {
    let clean: String = val.chars().filter(|&c| c != '_').collect();
    let parsed = clean.parse::<u64>().map_err(|_| {
        format!(
            "Could not parse manifest file: expected positive integer on line {}",
            line_no
        )
    })?;
    if parsed == 0 || i64::try_from(parsed).is_err() {
        return Err(format!(
            "Could not parse manifest file: expected positive integer (1..={}) on line {}",
            i64::MAX,
            line_no
        ));
    }
    Ok(parsed)
}

fn parse_toml_string(val: &str, line_no: usize) -> Result<String, String> {
    if val.starts_with('\'') && val.ends_with('\'') && val.len() >= 2 {
        let inner = &val[1..val.len() - 1];
        if inner.contains('\'') {
            return Err(format!(
                "Could not parse manifest file: unescaped single quote on line {}",
                line_no
            ));
        }
        return Ok(inner.to_string());
    }
    if !(val.starts_with('"') && val.ends_with('"') && val.len() >= 2) {
        return Err(format!(
            "Could not parse manifest file: expected quoted string on line {}",
            line_no
        ));
    }
    let inner = &val[1..val.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '"' {
            return Err(format!(
                "Could not parse manifest file: unescaped quote inside string on line {}",
                line_no
            ));
        } else if ch == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    return Err(format!(
                        "Could not parse manifest file: unsupported escape `\\{}` on line {}",
                        other, line_no
                    ))
                }
                None => {
                    return Err(format!(
                        "Could not parse manifest file: trailing backslash on line {}",
                        line_no
                    ))
                }
            }
        } else {
            out.push(ch);
        }
    }
    Ok(out)
}

fn parse_toml_string_array(val: &str, line_no: usize) -> Result<Vec<String>, String> {
    if !(val.starts_with('[') && val.ends_with(']')) {
        return Err(format!(
            "Could not parse manifest file: expected array `[...]` on line {}",
            line_no
        ));
    }
    let inner = val[1..val.len() - 1].trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut items = Vec::new();
    let mut cur = String::new();
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for ch in inner.chars() {
        if in_double {
            cur.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            cur.push(ch);
            if ch == '\'' {
                in_single = false;
            }
        } else if ch == '"' {
            in_double = true;
            cur.push(ch);
        } else if ch == '\'' {
            in_single = true;
            cur.push(ch);
        } else if ch == ',' {
            let trimmed = cur.trim();
            if trimmed.is_empty() {
                return Err(format!(
                    "Could not parse manifest file: empty array element on line {}",
                    line_no
                ));
            }
            items.push(parse_toml_string(trimmed, line_no)?);
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    if in_double || in_single {
        return Err(format!(
            "Could not parse manifest file: unterminated string in array on line {}",
            line_no
        ));
    }
    let trimmed = cur.trim();
    if !trimmed.is_empty() {
        items.push(parse_toml_string(trimmed, line_no)?);
    }
    Ok(items)
}

pub fn is_valid_dep_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_lowercase() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '_')
}

pub fn is_valid_git_rev(rev: &str) -> bool {
    rev.len() == 40 && rev.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Validates a Git dependency URL against Umibudo's protocol allowlist.
///
/// Permits `https://`, `ssh://`, SCP-style `git@<host>:<path>`, and (only when
/// `allow_file_scheme` is `true`, i.e. top-level local manifests) `file://`.
/// Explicitly rejects `ext::`, `fd::`, cleartext `http://` / `git://`, leading
/// `-` flags, whitespace, NUL, and ASCII control characters.
///
/// Returns `Ok(true)` iff the URL uses the `file://` scheme.
pub fn validate_git_url(url: &str, allow_file_scheme: bool) -> Result<bool, String> {
    if url.is_empty() {
        return Err("URL cannot be empty".to_string());
    }
    if url.starts_with('-') {
        return Err("URL cannot start with `-`".to_string());
    }
    if url
        .bytes()
        .any(|b| b <= 0x20 || b == 0x7f || b == b'\0')
    {
        return Err("URL contains whitespace or control characters".to_string());
    }
    let lower = url.to_ascii_lowercase();
    if lower.starts_with("ext::") || lower.starts_with("fd::") || url.contains("::") {
        return Err(
            "dangerous git remote helper protocol (`ext::`/`fd::`/`::`) is forbidden".to_string(),
        );
    }
    if lower.starts_with("http://") || lower.starts_with("git://") {
        return Err(
            "unencrypted git protocol (`http://`/`git://`) is forbidden; use `https://` or `ssh://`"
                .to_string(),
        );
    }
    if lower.starts_with("https://") {
        let rest = &url["https://".len()..];
        let authority = rest.split('/').next().unwrap_or("");
        if authority.is_empty() || authority.starts_with('-') {
            return Err("missing or invalid host in `https://` URL".to_string());
        }
        return Ok(false);
    }
    if lower.starts_with("ssh://") {
        let rest = &url["ssh://".len()..];
        let Some((authority, repo_path)) = rest.split_once('/') else {
            return Err("missing path in `ssh://` URL".to_string());
        };
        if authority.is_empty() || repo_path.is_empty() {
            return Err("missing authority or path in `ssh://` URL".to_string());
        }
        let (user_opt, host_port) = match authority.rsplit_once('@') {
            Some((u, hp)) => (Some(u), hp),
            None => (None, authority),
        };
        if let Some(u) = user_opt {
            if u.is_empty() || u.starts_with('-') {
                return Err("invalid userinfo in `ssh://` URL".to_string());
            }
        }
        let host = match host_port.rsplit_once(':') {
            Some((h, port_str)) if !host_port.ends_with(']') => {
                if port_str.parse::<u16>().ok().filter(|&p| p >= 1).is_none() {
                    return Err("invalid port in `ssh://` URL".to_string());
                }
                h
            }
            _ => host_port,
        };
        let host_trimmed = host.trim_start_matches('[').trim_end_matches(']');
        if host_trimmed.is_empty() || host_trimmed.starts_with('-') {
            return Err("invalid host in `ssh://` URL".to_string());
        }
        return Ok(false);
    }
    if lower.starts_with("file://") {
        if !allow_file_scheme {
            return Err(
                "`file://` git URLs are forbidden inside remote Git dependencies".to_string(),
            );
        }
        if url.len() <= "file://".len() {
            return Err("missing path in `file://` URL".to_string());
        }
        return Ok(true);
    }
    if let Some(rest) = url.strip_prefix("git@") {
        if let Some((host, path)) = rest.split_once(':') {
            let host_ok = !host.is_empty()
                && !host.starts_with('-')
                && !host.contains('/')
                && host
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-');
            let path_ok = !path.is_empty() && !path.starts_with('-') && !path.starts_with(':');
            if host_ok && path_ok {
                return Ok(false);
            }
        }
    }
    Err("unsupported git URL scheme (expected `https://`, `ssh://`, `git@host:path`, or top-level `file://`)".to_string())
}

fn parse_dependency_spec(name: &str, val: &str, line_no: usize) -> Result<DependencySpec, String> {
    if val.starts_with('"') || val.starts_with('\'') {
        let raw = parse_toml_string(val, line_no)?;
        return Ok(DependencySpec::Unsupported(raw));
    }
    if !(val.starts_with('{') && val.ends_with('}')) {
        return Ok(DependencySpec::Unsupported(val.to_string()));
    }
    let inner = val[1..val.len() - 1].trim();
    let mut fields: BTreeMap<String, String> = BTreeMap::new();
    let mut allow_effects: Option<Vec<String>> = None;
    let mut allow_macros: Option<bool> = None;
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();
    let mut cur = String::new();
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut parts: Vec<String> = Vec::new();
    for ch in inner.chars() {
        if in_double {
            cur.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            cur.push(ch);
            if ch == '\'' {
                in_single = false;
            }
        } else if ch == '"' {
            in_double = true;
            cur.push(ch);
        } else if ch == '\'' {
            in_single = true;
            cur.push(ch);
        } else if ch == '[' {
            bracket_depth += 1;
            cur.push(ch);
        } else if ch == ']' {
            bracket_depth = bracket_depth.saturating_sub(1);
            cur.push(ch);
        } else if ch == '{' {
            brace_depth += 1;
            cur.push(ch);
        } else if ch == '}' {
            brace_depth = brace_depth.saturating_sub(1);
            cur.push(ch);
        } else if ch == ',' && bracket_depth == 0 && brace_depth == 0 {
            let trimmed = cur.trim();
            if !trimmed.is_empty() {
                parts.push(trimmed.to_string());
            }
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    if in_double || in_single || bracket_depth != 0 || brace_depth != 0 {
        return Err(format!(
            "Could not parse dependency `{}` on line {}: unclosed string, array, or inline table",
            name, line_no
        ));
    }
    let trimmed = cur.trim();
    if !trimmed.is_empty() {
        parts.push(trimmed.to_string());
    }

    for part in parts {
        let Some((k, v)) = part.split_once('=') else {
            return Err(format!(
                "Could not parse dependency `{}` on line {}: expected `key = value` inside inline table",
                name, line_no
            ));
        };
        let key = k.trim();
        if !seen_keys.insert(key.to_string()) {
            return Err(format!(
                "Duplicate key `{}` in dependency `{}` on line {}",
                key, name, line_no
            ));
        }
        if matches!(key, "branch" | "tag") {
            return Err(format!(
                "Dependency `{}` on line {} uses floating git ref `{}`; Umibudo requires an exact 40-character commit SHA `rev` for reproducibility",
                name, line_no, key
            ));
        }
        match key {
            "path" | "git" | "rev" => {
                let sval = parse_toml_string(v.trim(), line_no)?;
                fields.insert(key.to_string(), sval);
            }
            "allow-effects" => {
                allow_effects = Some(parse_toml_string_array(v.trim(), line_no)?);
            }
            "allow-macros" => {
                allow_macros = Some(parse_toml_bool(v.trim(), line_no)?);
            }
            other => {
                return Err(format!(
                    "Unknown dependency key `{}` in `{}` on line {}",
                    other, name, line_no
                ));
            }
        }
    }

    let path = fields.remove("path");
    let git = fields.remove("git");
    let rev = fields.remove("rev");
    let allow_effects = allow_effects.unwrap_or_default();
    let allow_macros = allow_macros.unwrap_or(false);

    match (path, git, rev) {
        (Some(p), None, None) => Ok(DependencySpec::Path {
            path: p,
            allow_effects,
            allow_macros,
        }),
        (None, Some(g), Some(r)) => Ok(DependencySpec::Git {
            git: g,
            rev: r,
            allow_effects,
            allow_macros,
        }),
        (None, Some(_), None) => Err(format!(
            "Git dependency `{}` on line {} is missing required 40-character commit SHA `rev`",
            name, line_no
        )),
        (Some(_), Some(_), _) => Err(format!(
            "Dependency `{}` on line {} cannot specify both `path` and `git`",
            name, line_no
        )),
        _ => Err(format!(
            "Dependency `{}` on line {} must specify either `path` or `git` + `rev`",
            name, line_no
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BinTarget, BuildProfileConfig, DependencySpec, EffectsMetadata, FmtConfig, HostMetadata,
        Manifest, WorkspaceConfig,
    };

    #[test]
    fn round_trip_zero_dep_manifest_parser() {
        let mut m = Manifest::new("hello-kk".to_string());
        m.package.as_mut().unwrap().authors = vec!["Gavriel Aela <aela@tuta.com>".to_string()];
        m.package.as_mut().unwrap().license = Some("MIT".to_string());
        m.package.as_mut().unwrap().default_run = Some("cli-tool".to_string());
        m.bins.push(BinTarget {
            name: "cli-tool".to_string(),
            path: "src/bin/cli-tool.kk".to_string(),
            build: Some(BuildProfileConfig {
                profile: Some("pure".to_string()),
                max_frames: Some(512),
                ..BuildProfileConfig::default()
            }),
        });
        m.host = Some(HostMetadata {
            crate_name: "kikko-vault".to_string(),
            version: Some("0.2".to_string()),
            feature: Some("kikkoscript".to_string()),
            shim: Some("src/lib.kk".to_string()),
        });
        m.effects = Some(EffectsMetadata {
            requires: vec!["Vault-Fetch".to_string()],
            provides: vec!["Secret-Read".to_string()],
        });
        m.build = Some(BuildProfileConfig {
            profile: Some("cli".to_string()),
            forbid_root: Some(true),
            allow_exec: Some(vec!["git".to_string()]),
            allow_exec_interactive: Some(vec!["less".to_string()]),
            allow_exec_env: Some(vec!["PATH".to_string(), "LC_ALL".to_string()]),
            allow_exec_env_override: Some(vec!["CARGO_TARGET_DIR".to_string()]),
            allow_env: Some(vec!["HOME".to_string()]),
            allow_tcp: Some(vec!["127.0.0.1:443".to_string()]),
            allow_clock: Some(true),
            allow_mktemp: Some(false),
            allow_term: Some(true),
            allow_ro_dir: Some(true),
            allow_rw_dir: Some(true),
            allow_shell: Some(false),
            allow_par: Some(true),
            max_par_threads: Some(4),
            max_io_bytes: Some(8 * 1024 * 1024),
            step_budget: Some(500_000),
            memory_budget: Some(16 * 1024 * 1024),
            max_frames: Some(512),
            exec_timeout_ms: Some(30_000),
        });
        m.dependencies.insert(
            "local-math".to_string(),
            DependencySpec::Path {
                path: "../local-math".to_string(),
                allow_effects: Vec::new(),
                allow_macros: false,
            },
        );
        m.dependencies.insert(
            "pinned-util".to_string(),
            DependencySpec::Git {
                git: "https://example.org/util.git".to_string(),
                rev: "0123456789abcdef0123456789abcdef01234567".to_string(),
                allow_effects: vec!["Clock-Now".to_string(), "Write".to_string()],
                allow_macros: true,
            },
        );
        m.dev_dependencies.insert(
            "test-helpers".to_string(),
            DependencySpec::Path {
                path: "../test-helpers".to_string(),
                allow_effects: Vec::new(),
                allow_macros: false,
            },
        );
        let rendered = m.to_toml_string();
        assert!(
            rendered.contains("local-math = { path = \"../local-math\" }\n"),
            "empty allow-effects and allow-macros = false must be omitted to stay byte-identical:\n{}",
            rendered
        );
        assert!(
            rendered.contains("allow-effects = [\"Clock-Now\", \"Write\"], allow-macros = true"),
            "non-empty allow-effects and allow-macros = true must render deterministically:\n{}",
            rendered
        );
        let parsed = Manifest::parse(&rendered).expect("manifest should round-trip");
        assert_eq!(parsed, m);
        parsed.validate().expect("valid manifest");
    }

    #[test]
    fn parses_multiline_and_validates_dep_allow_effects() {
        let src = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
net = {
    path = "../net",
    allow-effects = [
        "Tcp-Open",
        "Write",
    ]
}
"#;
        let m = Manifest::parse(src).expect("multiline dependency inline table must parse");
        m.validate().expect("valid allow-effects must validate");
        assert_eq!(
            m.dependencies.get("net").unwrap().allow_effects(),
            &["Tcp-Open".to_string(), "Write".to_string()]
        );

        let bad_name = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
net = { path = "../net", allow-effects = ["lowercase-bad"] }
"#;
        let err = Manifest::parse(bad_name)
            .unwrap()
            .validate()
            .expect_err("lowercase effect name must fail validation");
        assert!(err.contains("Invalid effect name"), "got: {}", err);

        let dup = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
net = { path = "../net", allow-effects = ["Write", "Write"] }
"#;
        let dup_err = Manifest::parse(dup)
            .unwrap()
            .validate()
            .expect_err("duplicate effect name must fail validation");
        assert!(dup_err.contains("Duplicate effect name"), "got: {}", dup_err);

        let with_macros = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
dsl = { path = "../dsl", allow-macros = true }
pure = { path = "../pure", allow-macros = false }
"#;
        let parsed_m = Manifest::parse(with_macros).expect("allow-macros booleans must parse");
        assert!(parsed_m.dependencies.get("dsl").unwrap().allow_macros());
        assert!(!parsed_m.dependencies.get("pure").unwrap().allow_macros());

        let bad_macros = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
dsl = { path = "../dsl", allow-macros = "yes" }
"#;
        assert!(
            Manifest::parse(bad_macros).is_err(),
            "non-boolean allow-macros must be rejected"
        );
    }

    #[test]
    fn parses_virtual_workspace_manifest() {
        let src = "[workspace]\nmembers = [\"crates/a\", \"crates/b\"]\n";
        let m = Manifest::parse(src).expect("virtual workspace must parse");
        assert!(m.is_virtual_workspace());
        assert_eq!(
            m.workspace,
            Some(WorkspaceConfig {
                members: vec!["crates/a".to_string(), "crates/b".to_string()],
            })
        );
        m.validate().expect("valid virtual workspace");
        assert_eq!(Manifest::parse(&m.to_toml_string()).unwrap(), m);
    }

    #[test]
    fn rejects_unsupported_external_dependencies() {
        let src = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
foo = "1.0"
"#;
        let parsed = Manifest::parse(src).expect("should parse");
        let err = parsed.validate().unwrap_err();
        assert!(err.contains("foo"), "unexpected error: {err}");
    }

    #[test]
    fn rejects_floating_or_unpinned_git_dependencies() {
        let missing_rev = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
util = { git = "https://example.org/util.git" }
"#;
        assert!(Manifest::parse(missing_rev).is_err());

        let branch_ref = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
util = { git = "https://example.org/util.git", branch = "main" }
"#;
        let err = Manifest::parse(branch_ref).unwrap_err();
        assert!(err.contains("floating git ref"), "unexpected error: {err}");

        let short_rev = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
util = { git = "https://example.org/util.git", rev = "deadbeef" }
"#;
        let parsed = Manifest::parse(short_rev).unwrap();
        let err = parsed.validate().unwrap_err();
        assert!(err.contains("40-character"), "unexpected error: {err}");
    }

    #[test]
    fn rejects_unescaped_interior_quotes_in_manifest_strings() {
        let bad_double = "[package]\nname = \"a\"b\"\nversion = \"0.1.0\"\n";
        assert!(Manifest::parse(bad_double).is_err());

        let bad_single = "[package]\nname = 'a'b'\nversion = '0.1.0'\n";
        assert!(Manifest::parse(bad_single).is_err());
    }

    #[test]
    fn validates_optional_package_edition() {
        let ok = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2026\"\n";
        let m = Manifest::parse(ok).unwrap();
        assert_eq!(m.package.as_ref().unwrap().edition.as_deref(), Some("2026"));
        m.validate().expect("edition 2026 must validate");

        let bad = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2099\"\n";
        let m_bad = Manifest::parse(bad).unwrap();
        assert!(m_bad.validate().is_err());
    }

    #[test]
    fn validates_build_interactive_exec_env_and_max_io_bytes_bounds() {
        // `parse_toml_usize` rejects `0` for budget/io keys.
        for key in ["max-io-bytes", "step-budget", "memory-budget"] {
            let src = format!(
                "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n\n[build]\n{} = 0\n",
                key
            );
            assert!(
                Manifest::parse(&src).is_err(),
                "[build].{} = 0 must fail parse",
                key
            );
        }

        // `max-io-bytes` above `MAX_CLI_IO_BYTES` fails `validate()`.
        let over = format!(
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n\n[build]\nmax-io-bytes = {}\n",
            crate::cli::MAX_CLI_IO_BYTES + 1
        );
        let m_over = Manifest::parse(&over).unwrap();
        assert!(m_over.validate().is_err());

        // `max-io-bytes = 0` constructed programmatically fails `validate()`.
        let mut m_zero = Manifest::new("demo".to_string());
        m_zero.build = Some(BuildProfileConfig {
            max_io_bytes: Some(0),
            ..BuildProfileConfig::default()
        });
        assert!(m_zero.validate().is_err());

        // Invalid `allow-exec-interactive` entries (including relative paths) fail `validate()`.
        for bad_prog in ["", "   ", "less\n", "less\r", "less\0", "./tool", "bin/helper"] {
            let mut m = Manifest::new("demo".to_string());
            m.build = Some(BuildProfileConfig {
                allow_exec_interactive: Some(vec![bad_prog.to_string()]),
                ..BuildProfileConfig::default()
            });
            assert!(
                m.validate().is_err(),
                "allow-exec-interactive {:?} must fail validate",
                bad_prog
            );
        }

        // Tier 1 forbidden or malformed `allow-exec-env` entries fail `validate()`.
        for bad_key in [
            "",
            "FOO=BAR",
            "FOO BAR",
            "LD_PRELOAD",
            "PROMPT_COMMAND",
            "RESOLV_HOST_CONF",
            "GIT_SSH_COMMAND",
            "CARGO_BUILD_RUSTC_WRAPPER",
            "GLIBC_TUNABLES",
            "KK_CACHE_DIR",
            "BASH_ENV",
        ] {
            let mut m = Manifest::new("demo".to_string());
            m.build = Some(BuildProfileConfig {
                allow_exec_env: Some(vec![bad_key.to_string()]),
                ..BuildProfileConfig::default()
            });
            assert!(
                m.validate().is_err(),
                "allow-exec-env {:?} must fail validate",
                bad_key
            );
            let mut m_ov = Manifest::new("demo".to_string());
            m_ov.build = Some(BuildProfileConfig {
                allow_exec_env_override: Some(vec![bad_key.to_string()]),
                ..BuildProfileConfig::default()
            });
            assert!(
                m_ov.validate().is_err(),
                "allow-exec-env-override {:?} must fail validate",
                bad_key
            );
        }

        // Valid `[build]` configuration (including Tier 2 operational env keys) passes `validate()`.
        let mut ok_m = Manifest::new("demo".to_string());
        ok_m.build = Some(BuildProfileConfig {
            allow_exec_interactive: Some(vec!["less".to_string()]),
            allow_exec_env: Some(vec![
                "PATH".to_string(),
                "HOME".to_string(),
                "LC_ALL".to_string(),
                "TERM".to_string(),
                "CARGO_TARGET_DIR".to_string(),
                "NIX_CONFIG".to_string(),
                "KIKKO_ONLY".to_string(),
            ]),
            max_io_bytes: Some(crate::cli::MAX_CLI_IO_BYTES),
            allow_par: Some(true),
            max_par_threads: Some(4),
            max_frames: Some(512),
            exec_timeout_ms: Some(15_000),
            ..BuildProfileConfig::default()
        });
        ok_m.validate().expect("valid [build] config must validate");
    }

    #[test]
    fn bin_explicit_empty_allow_lists_override_package_build_defaults() {
        let src = r#"
[package]
name = "multi"
version = "0.1.0"

[build]
profile = "cli"
allow-exec = ["echo"]
allow-env = ["HOME"]

[[bin]]
name = "cleared"
path = "src/bin/cleared.kk"
allow-exec = []

[[bin]]
name = "inherited"
path = "src/bin/inherited.kk"
allow-clock = false
"#;
        let parsed = Manifest::parse(src).expect("manifest must parse");
        parsed.validate().expect("manifest must validate");

        let base = parsed.build.as_ref().expect("[build] must be present");
        let cleared_bin = parsed
            .bins
            .iter()
            .find(|b| b.name == "cleared")
            .and_then(|b| b.build.as_ref())
            .expect("cleared bin build config must be present");
        assert_eq!(cleared_bin.allow_exec, Some(Vec::new()));
        assert!(!cleared_bin.is_empty());

        let merged_cleared = cleared_bin.merge_over(base);
        assert_eq!(merged_cleared.allow_exec, Some(Vec::new()));
        assert_eq!(merged_cleared.allow_env, Some(vec!["HOME".to_string()]));

        let inherited_bin = parsed
            .bins
            .iter()
            .find(|b| b.name == "inherited")
            .and_then(|b| b.build.as_ref())
            .expect("inherited bin build config must be present");
        let merged_inherited = inherited_bin.merge_over(base);
        assert_eq!(merged_inherited.allow_exec, Some(vec!["echo".to_string()]));
        assert_eq!(merged_inherited.allow_clock, Some(false));

        // Explicit `allow-exec = []` survives `to_toml_string()` -> `Manifest::parse()`.
        let rendered = parsed.to_toml_string();
        assert!(rendered.contains("allow-exec = []"), "rendered:\n{}", rendered);
        let reparsed = Manifest::parse(&rendered).expect("reparsed manifest must succeed");
        assert_eq!(reparsed, parsed);
    }

    #[test]
    fn strip_trailing_slashes_preserves_empty_path() {
        use std::path::{Path, PathBuf};
        assert_eq!(super::strip_trailing_slashes(Path::new("")), PathBuf::new());
        assert_eq!(super::strip_trailing_slashes(Path::new(".")), PathBuf::from("."));
        assert_eq!(super::strip_trailing_slashes(Path::new("./")), PathBuf::from("."));
        assert_eq!(super::strip_trailing_slashes(Path::new("/")), PathBuf::from("/"));
        assert_eq!(
            super::strip_trailing_slashes(Path::new("/tmp/foo///")),
            PathBuf::from("/tmp/foo")
        );
    }

    #[test]
    fn multiline_arrays_with_inline_comments_scale_linearly_and_reject_empty_elements() {
        let mut src = String::from(
            "[package]\nname = \"big-arr\"\nversion = \"0.1.0\"\n\n[effects]\nrequires = [ # open\n",
        );
        let count = 3_000usize;
        for i in 0..count {
            src.push_str(&format!("  \"Eff-{}\", # inline comment {}\n", i, i));
        }
        src.push_str("] # close\n");

        let parsed = Manifest::parse(&src).expect("3000-line array with comments must parse");
        let reqs = &parsed.effects.as_ref().unwrap().requires;
        assert_eq!(reqs.len(), count);
        assert_eq!(reqs[0], "Eff-0");
        assert_eq!(reqs[count - 1], format!("Eff-{}", count - 1));

        // Empty comma-separated elements must be rejected cleanly.
        for bad in [
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[effects]\nrequires = [\"Read-Env\",, \"Write\"]\n",
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[effects]\nrequires = [,]\n",
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[effects]\nrequires = [,\"Read-Env\"]\n",
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[effects]\nrequires = [\"Read-Env\",,]\n",
        ] {
            let err = Manifest::parse(bad)
                .expect_err("empty comma-separated array element must fail");
            assert!(err.contains("empty array element"), "got: {}", err);
        }

        // Valid single trailing comma continues to parse cleanly.
        let trailing_ok = Manifest::parse(
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[effects]\nrequires = [\"Read-Env\",]\n",
        )
        .expect("trailing comma must succeed");
        assert_eq!(
            trailing_ok.effects.unwrap().requires,
            vec!["Read-Env".to_string()]
        );
    }

    #[test]
    fn parses_validates_and_roundtrips_fmt_config_for_package_and_virtual_workspace() {
        let pkg_src = "\
[package]
name = \"demo\"
version = \"0.1.0\"

[fmt]
multi-recite-name = true
";
        let pkg = Manifest::parse(pkg_src).expect("parse package [fmt]");
        pkg.validate().expect("validate package [fmt]");
        assert_eq!(
            pkg.fmt,
            Some(FmtConfig {
                multi_recite_name: true,
            })
        );
        assert!(pkg.format_options().multi_recite_name);
        let rendered = pkg.to_toml_string();
        assert!(rendered.contains("[fmt]\nmulti-recite-name = true\n"));
        assert_eq!(Manifest::parse(&rendered).unwrap(), pkg);

        // Empty `[fmt]` table defaults `multi-recite-name` to `false`.
        let empty_fmt = Manifest::parse("[package]\nname = \"a\"\nversion = \"0.1.0\"\n[fmt]\n")
            .expect("empty [fmt] must parse");
        empty_fmt.validate().expect("empty [fmt] must validate");
        assert_eq!(
            empty_fmt.fmt,
            Some(FmtConfig {
                multi_recite_name: false,
            })
        );

        // Virtual `[workspace]` manifest allows `[fmt]`.
        let ws_src = "\
[workspace]
members = [\"crates/*\"]

[fmt]
multi-recite-name = true
";
        let ws = Manifest::parse(ws_src).expect("parse virtual workspace [fmt]");
        ws.validate().expect("virtual workspace [fmt] must validate");
        assert!(ws.is_virtual_workspace());
        assert_eq!(
            ws.fmt,
            Some(FmtConfig {
                multi_recite_name: true,
            })
        );
        let ws_rendered = ws.to_toml_string();
        assert_eq!(Manifest::parse(&ws_rendered).unwrap(), ws);

        // Reject unknown keys, non-bool values, duplicate keys, and duplicate `[fmt]`.
        let unknown_key = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[fmt]\nindent = 2\n";
        let err = Manifest::parse(unknown_key).unwrap_err();
        assert!(err.contains("unknown `[fmt]` key"), "got: {err}");

        let non_bool =
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[fmt]\nmulti-recite-name = \"yes\"\n";
        let err = Manifest::parse(non_bool).unwrap_err();
        assert!(err.contains("true") && err.contains("false"), "got: {err}");

        let dup_section =
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[fmt]\n[fmt]\nmulti-recite-name = true\n";
        let err = Manifest::parse(dup_section).unwrap_err();
        assert!(err.contains("duplicate `[fmt]`"), "got: {err}");

        let dup_key = "[package]\nname = \"a\"\nversion = \"0.1.0\"\n[fmt]\nmulti-recite-name = true\nmulti-recite-name = false\n";
        let err = Manifest::parse(dup_key).unwrap_err();
        assert!(err.contains("duplicate `[fmt]` key"), "got: {err}");
    }

    #[test]
    fn resolve_format_options_normalizes_dotdot_and_enforces_workspace_membership() {
        use std::fs;
        use std::time::{SystemTime, UNIX_EPOCH};
        use crate::MANIFEST;
        let tmp_base = std::env::temp_dir().join(format!(
            "kk-manifest-fmt-resolve-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
        ));
        fs::create_dir_all(&tmp_base).expect("create temp root");

        // 1. Lexical `sub/../other.kk` must NOT read `sub/Umibudo.toml`.
        let sub_dir = tmp_base.join("lex").join("sub");
        fs::create_dir_all(&sub_dir).expect("create sub dir");
        fs::write(
            sub_dir.join(MANIFEST),
            "[package]\nname = \"sub-pkg\"\nversion = \"0.1.0\"\n[fmt]\nmulti-recite-name = true\n",
        )
        .expect("write sub manifest");
        let other_file = tmp_base.join("lex").join("other.kk");
        fs::write(&other_file, "x = 1\n").expect("write other.kk");

        let dotdot_path = sub_dir.join("..").join("other.kk");
        let resolved_dotdot = Manifest::resolve_format_options_for_path(&dotdot_path)
            .expect("resolve sub/../other.kk");
        assert!(
            !resolved_dotdot.multi_recite_name,
            "sub/../other.kk must not inherit sibling sub/Umibudo.toml [fmt]"
        );

        // 2. Enclosing `[workspace]` with `[fmt]`: listed member inherits,
        //    explicit member `[fmt]` overrides, unrelated nested package does NOT inherit.
        let ws_root = tmp_base.join("ws");
        let member_inherit = ws_root.join("crates").join("member-a");
        let member_override = ws_root.join("crates").join("member-b");
        let unrelated_pkg = ws_root.join("vendor").join("independent");
        for dir in [&member_inherit, &member_override, &unrelated_pkg] {
            fs::create_dir_all(dir.join("src")).expect("create pkg src");
            fs::write(dir.join("src").join("main.kk"), "x = 1\n").expect("write main.kk");
        }
        fs::write(
            ws_root.join(MANIFEST),
            "[workspace]\nmembers = [\"crates/*\"]\n\n[fmt]\nmulti-recite-name = true\n",
        )
        .expect("write ws manifest");
        fs::write(
            member_inherit.join(MANIFEST),
            "[package]\nname = \"member-a\"\nversion = \"0.1.0\"\n",
        )
        .expect("write member-a manifest");
        fs::write(
            member_override.join(MANIFEST),
            "[package]\nname = \"member-b\"\nversion = \"0.1.0\"\n[fmt]\nmulti-recite-name = false\n",
        )
        .expect("write member-b manifest");
        fs::write(
            unrelated_pkg.join(MANIFEST),
            "[package]\nname = \"independent\"\nversion = \"0.1.0\"\n",
        )
        .expect("write independent manifest");

        let opts_member =
            Manifest::resolve_format_options_for_path(&member_inherit.join("src").join("main.kk"))
                .expect("resolve listed workspace member");
        assert!(
            opts_member.multi_recite_name,
            "listed workspace member without [fmt] must inherit enclosing workspace [fmt]"
        );

        let opts_override =
            Manifest::resolve_format_options_for_path(&member_override.join("src").join("main.kk"))
                .expect("resolve overriding workspace member");
        assert!(
            !opts_override.multi_recite_name,
            "member with explicit [fmt] must override enclosing workspace [fmt]"
        );

        let opts_unrelated =
            Manifest::resolve_format_options_for_path(&unrelated_pkg.join("src").join("main.kk"))
                .expect("resolve unrelated nested package");
        assert!(
            !opts_unrelated.multi_recite_name,
            "unrelated parent workspace must never hijack independent nested package formatting"
        );

        // 3. Malformed enclosing workspace manifest that claims a member must
        //    surface its error, while leaving unrelated nested packages unaffected.
        let bad_ws = tmp_base.join("bad-ws");
        let claimed = bad_ws.join("crates").join("claimed");
        let outsider = bad_ws.join("other").join("outsider");
        for dir in [&claimed, &outsider] {
            fs::create_dir_all(dir.join("src")).expect("create bad-ws child");
            fs::write(dir.join("src").join("main.kk"), "x = 1\n").expect("write child main.kk");
            fs::write(
                dir.join(MANIFEST),
                "[package]\nname = \"pkg\"\nversion = \"0.1.0\"\n",
            )
            .expect("write child manifest");
        }
        fs::write(
            bad_ws.join(MANIFEST),
            "[workspace]\nmembers = [\"crates/*\"]\n\n[fmt]\nindent = 2\n",
        )
        .expect("write malformed workspace manifest");

        let claimed_err =
            Manifest::resolve_format_options_for_path(&claimed.join("src").join("main.kk"))
                .expect_err("malformed workspace claiming member must surface error");
        assert!(
            claimed_err.contains("unknown `[fmt]` key"),
            "unexpected error: {claimed_err}"
        );

        let outsider_opts =
            Manifest::resolve_format_options_for_path(&outsider.join("src").join("main.kk"))
                .expect("malformed unrelated parent workspace must not break outsider package");
        assert!(!outsider_opts.multi_recite_name);

        let _ = fs::remove_dir_all(&tmp_base);
    }
}
