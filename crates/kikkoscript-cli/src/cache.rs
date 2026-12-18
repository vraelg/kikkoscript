//! Persistent content-addressed incremental compile and typecheck cache
//! stored under `<lock_root>/.umibudo/cache/`.
//!
//! Layout:
//! - `.umibudo/cache/check/<module_tree_id>.ii` — cached static typecheck
//!   inferred type, unhandled effect tags, and lint warnings serialized in the
//!   native `.ii` inert data format.
//! - `.umibudo/cache/kkb/<module_tree_id>.kkb` — cached verified `.kkb` v2
//!   bytecode artifacts (`HostBytecode::to_bytes` / `from_bytes` with SHA-256
//!   integrity and `Lambda::verify_detailed`).
//! - `.umibudo/cache/iface/<module_id>.ii` — persisted [`ModuleInterface`]
//!   summaries exported from [`ModuleCache`].
//!
//! Security and fail-closed guarantees:
//! - Refuses any symlink component on `.umibudo`, `.umibudo/cache`, its
//!   subdirectories, or individual cache entries.
//! - Bounded reads (`MAX_CHECK_CACHE_BYTES` / `MAX_BYTECODE_BYTES`) prevent
//!   host OOM on tampered files.
//! - Every cache write is atomic (temp file + rename) and every corrupt,
//!   truncated, schema-mismatched, or tampered cache file silently falls back
//!   to a fresh compilation without aborting user builds.

use std::{
    collections::BTreeMap,
    fs,
    io::Read,
    path::{Path, PathBuf},
};

use kikkoscript::{
    common::{
        bytecode::{BYTECODE_VERSION, MAX_BYTECODE_BYTES},
        sha256::Sha256,
    },
    ii::{self, IIValue},
    inspect::{DiagnosticInfo, TextRange},
    Edition, HostBytecode, Module, ModuleCache, ModuleId, ModuleInterface,
};

use crate::manifest::{strip_trailing_slashes, write_bytes_atomic_excl};

pub const UMIBUDO_DIR: &str = ".umibudo";
pub const CACHE_SUBDIR: &str = "cache";
const CHECK_DIR: &str = "check";
const KKB_DIR: &str = "kkb";
const IFACE_DIR: &str = "iface";

const CACHE_SCHEMA_VERSION: i64 = 2;
const MAX_CHECK_CACHE_BYTES: usize = 2 * 1024 * 1024;

/// Cached result of statically checking and linting a package module tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckCacheEntry {
    pub rendered_type: String,
    pub unhandled_effects: Vec<String>,
    pub warnings: Vec<(String, DiagnosticInfo)>,
}

/// Persistent on-disk cache rooted at `<lock_root>/.umibudo/cache/`.
#[derive(Debug, Clone)]
pub struct PersistentCache {
    lock_root: PathBuf,
}

impl PersistentCache {
    pub fn new(lock_root: PathBuf) -> Self {
        Self { lock_root }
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
        env_hasher.update(extra_fingerprint);
        let env_fp = env_hasher.finalize_bytes();

        compute_module_node_id(module, allow_user_macros, &env_fp, false)
    }

    /// Verifies that `<lock_root>/.umibudo` and `<lock_root>/.umibudo/cache`
    /// (if present) are real directories rather than symlinks.
    pub fn verify_cache_root_not_symlink(lock_root: &Path) -> Result<(), String> {
        let clean_root = strip_trailing_slashes(lock_root);
        let umibudo = clean_root.join(UMIBUDO_DIR);
        if let Ok(meta) = fs::symlink_metadata(&umibudo) {
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(format!(
                    "Security error: `{}` must be a real directory (not a symlink)",
                    umibudo.display()
                ));
            }
        }
        let cache = umibudo.join(CACHE_SUBDIR);
        if let Ok(meta) = fs::symlink_metadata(&cache) {
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(format!(
                    "Security error: `{}` must be a real directory (not a symlink)",
                    cache.display()
                ));
            }
        }
        Ok(())
    }

    fn subdir_path(&self, kind: &str) -> PathBuf {
        self.lock_root.join(UMIBUDO_DIR).join(CACHE_SUBDIR).join(kind)
    }

    fn ensure_safe_subdir(&self, kind: &str) -> Result<PathBuf, String> {
        Self::verify_cache_root_not_symlink(&self.lock_root)?;
        let umibudo = self.lock_root.join(UMIBUDO_DIR);
        ensure_real_dir(&umibudo)?;
        let cache = umibudo.join(CACHE_SUBDIR);
        ensure_real_dir(&cache)?;
        let sub = cache.join(kind);
        ensure_real_dir(&sub)?;
        Ok(sub)
    }

    /// Loads a previously cached static check entry if present and valid.
    /// Returns `None` on cache miss or any integrity/format mismatch.
    pub fn load_check(&self, key: ModuleId) -> Option<CheckCacheEntry> {
        Self::verify_cache_root_not_symlink(&self.lock_root).ok()?;
        let sub = self.subdir_path(CHECK_DIR);
        let sub_meta = fs::symlink_metadata(&sub).ok()?;
        if sub_meta.file_type().is_symlink() || !sub_meta.file_type().is_dir() {
            return None;
        }
        let file_path = sub.join(format!("{}.ii", Self::id_hex(key)));
        let raw = read_regular_bounded(&file_path, MAX_CHECK_CACHE_BYTES).ok()?;
        let text = String::from_utf8(raw).ok()?;
        let val = ii::parse(&text).ok()?;
        decode_check_entry(&val)
    }

    /// Persists a static check entry atomically in `.ii` format.
    pub fn store_check(&self, key: ModuleId, entry: &CheckCacheEntry) -> Result<(), String> {
        let sub = self.ensure_safe_subdir(CHECK_DIR)?;
        let file_path = sub.join(format!("{}.ii", Self::id_hex(key)));
        let val = encode_check_entry(entry);
        let rendered = ii::stringify_pretty(&val);
        write_atomic_no_symlink(&file_path, rendered.as_bytes())
    }

    /// Loads a verified `.kkb` v2 [`HostBytecode`] from `.umibudo/cache/kkb/`.
    /// Returns `None` on cache miss, symlink, or SHA-256/verifier failure.
    pub fn load_bytecode(&self, key: ModuleId, untrusted: bool) -> Option<HostBytecode> {
        Self::verify_cache_root_not_symlink(&self.lock_root).ok()?;
        let sub = self.subdir_path(KKB_DIR);
        let sub_meta = fs::symlink_metadata(&sub).ok()?;
        if sub_meta.file_type().is_symlink() || !sub_meta.file_type().is_dir() {
            return None;
        }
        let file_path = sub.join(format!("{}.kkb", Self::id_hex(key)));
        let raw = read_regular_bounded(&file_path, MAX_BYTECODE_BYTES).ok()?;
        if untrusted {
            HostBytecode::from_bytes_untrusted(&raw).ok()
        } else {
            HostBytecode::from_bytes(&raw).ok()
        }
    }

    /// Persists verified `.kkb` v2 bytecode atomically under `.umibudo/cache/kkb/`.
    pub fn store_bytecode(&self, key: ModuleId, bc: &HostBytecode) -> Result<(), String> {
        let sub = self.ensure_safe_subdir(KKB_DIR)?;
        let file_path = sub.join(format!("{}.kkb", Self::id_hex(key)));
        let bytes = bc.to_bytes().map_err(|e| e.to_string())?;
        write_atomic_no_symlink(&file_path, &bytes)
    }

    /// Persists portable [`ModuleInterface`] summaries from a [`ModuleCache`]
    /// into `.umibudo/cache/iface/<module_id>.ii`.
    pub fn store_module_interfaces(&self, cache: &ModuleCache) -> Result<usize, String> {
        if cache.is_empty() {
            return Ok(0);
        }
        let sub = self.ensure_safe_subdir(IFACE_DIR)?;
        let mut written = 0usize;
        for compiled in cache.values() {
            let iface = &compiled.interface;
            let file_path = sub.join(format!("{}.ii", Self::id_hex(iface.id)));
            if fs::symlink_metadata(&file_path).is_ok() {
                continue;
            }
            let val = encode_interface_summary(iface);
            let rendered = ii::stringify_pretty(&val);
            write_atomic_no_symlink(&file_path, rendered.as_bytes())?;
            written += 1;
        }
        Ok(written)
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
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => fs::create_dir(dir)
            .map_err(|err| format!("Could not create cache directory `{}`: {}", dir.display(), err)),
        Err(e) => Err(format!("Could not inspect `{}`: {}", dir.display(), e)),
    }
}

fn read_regular_bounded(path: &Path, max_bytes: usize) -> Result<Vec<u8>, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("Could not inspect `{}`: {}", path.display(), e))?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(format!(
            "Refusing to read `{}` (symlink or non-regular file)",
            path.display()
        ));
    }
    if meta.len() > max_bytes as u64 {
        return Err(format!(
            "Cache entry `{}` exceeds size bound ({} bytes)",
            path.display(),
            max_bytes
        ));
    }
    let file =
        fs::File::open(path).map_err(|e| format!("Could not open `{}`: {}", path.display(), e))?;
    let mut buf = Vec::with_capacity(meta.len().min(max_bytes as u64) as usize);
    file.take((max_bytes as u64).saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| format!("Could not read `{}`: {}", path.display(), e))?;
    if buf.len() > max_bytes {
        return Err(format!(
            "Cache entry `{}` exceeded size bound ({} bytes)",
            path.display(),
            max_bytes
        ));
    }
    Ok(buf)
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

fn encode_interface_summary(iface: &ModuleInterface) -> IIValue {
    let mut root = BTreeMap::new();
    root.insert(kw("schema"), IIValue::Int(CACHE_SCHEMA_VERSION));
    root.insert(kw("id"), IIValue::Str(PersistentCache::id_hex(iface.id)));
    root.insert(kw("name"), IIValue::Str(iface.canonical_name.clone()));
    root.insert(kw("pure-init"), IIValue::Bool(iface.is_pure_init));
    let mut exports = BTreeMap::new();
    for (name, scheme) in &iface.value_schemes {
        exports.insert(IIValue::Str(name.clone()), IIValue::Str(scheme.to_string()));
    }
    root.insert(kw("exports"), IIValue::Map(exports));
    let nested: Vec<IIValue> = iface
        .nested
        .keys()
        .map(|k| IIValue::Str(k.clone()))
        .collect();
    root.insert(kw("nested"), IIValue::List(nested));
    IIValue::Map(root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use kikkoscript::{Host, Source};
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
    fn check_bytecode_and_interface_cache_round_trip_and_invalidate() {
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

        // Compile via ModuleCache, persist `.kkb` + `ModuleInterface` `.ii` summaries.
        let mut mod_cache = ModuleCache::new();
        let host = Host::new();
        let bc = host
            .compile_module_bytecode_with_cache(&main_mod, &mut mod_cache)
            .expect("compile with ModuleCache");
        cache.store_bytecode(key1, &bc).expect("store kkb");
        let iface_count = cache
            .store_module_interfaces(&mod_cache)
            .expect("store module interfaces");
        assert!(iface_count >= 1, "expected persisted module interface summary");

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
}
