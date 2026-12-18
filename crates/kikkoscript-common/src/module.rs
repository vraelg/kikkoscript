use alloc::{
    borrow::ToOwned,
    string::String,
    sync::Arc,
    vec::Vec,
};
#[cfg(feature = "std")]
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format, vec,
};
#[cfg(feature = "std")]
use std::{
    fs,
    path::{Path, PathBuf},
};

#[cfg(feature = "std")]
use crate::error::ModuleLoadError;
use crate::source::Source;

#[cfg(feature = "std")]
type ScannedDirEntries = (Option<(PathBuf, Arc<Source>)>, Vec<Module>);

/// Selects which package entrypoint is preferred when loading a directory
/// package via [`Module::new_package_from_dir`].
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PackageEntry {
    /// Prefer `main.kk` over `lib.kk` (binary package; when both exist,
    /// `lib.kk` is mounted as sibling module `lib`).
    Binary,
    /// Prefer `lib.kk` over `main.kk` (library dependency; `main.kk` is not
    /// mounted when `lib.kk` is present).
    Library,
}

#[derive(Debug, Clone)]
pub struct Module {
    source: Arc<Source>,
    children: Vec<Module>,
    name_override: Option<String>,
    isolated_scope: bool,
    root_only: bool,
}

pub const ENTRY_POINT: &str = "main";
pub const LIB_ENTRY_POINT: &str = "lib";
pub const MOD_ENTRY_POINT: &str = "mod";
pub const EXTENSION: &str = "kk";

impl Module {
    /// Constructs a `Module` directly from an in-memory [`Source`] and child
    /// modules (useful for embedded hosts and virtual module trees).
    pub fn from_parts(source: Arc<Source>, children: Vec<Module>) -> Module {
        Module {
            source,
            children,
            name_override: None,
            isolated_scope: false,
            root_only: false,
        }
    }

    /// Assigns an explicit import name to this module (used when mounting
    /// external package dependencies as named child modules while preserving
    /// their real filesystem source paths in diagnostics).
    pub fn with_name(mut self, name: impl Into<String>) -> Module {
        self.name_override = Some(name.into());
        self
    }

    /// Marks this module as an isolated package boundary whose compilation sees
    /// only prelude, `std.*`, and its own declared `children` (never sibling
    /// modules belonging to its consumer).
    pub fn with_isolated_scope(mut self) -> Module {
        self.isolated_scope = true;
        self
    }

    /// Marks this module as visible exclusively to the direct enclosing root
    /// module (used for `[dev-dependencies]` so library and sibling modules can
    /// never import dev-only packages).
    pub fn with_root_only(mut self) -> Module {
        self.root_only = true;
        self
    }

    pub fn is_isolated_scope(&self) -> bool {
        self.isolated_scope
    }

    pub fn is_root_only(&self) -> bool {
        self.root_only
    }

    pub fn source(&self) -> &Arc<Source> {
        &self.source
    }

    pub fn children(&self) -> &[Module] {
        &self.children
    }

    /// Derives this module's identifier from its explicit override or source path:
    /// - An explicit [`Module::with_name`] override takes precedence.
    /// - A directory entrypoint `<dir>/main.kk`, `<dir>/mod.kk`, or `<dir>/lib.kk`
    ///   is named `<dir>`.
    /// - A file module `<name>.kk` is named `<name>`.
    pub fn name(&self) -> Option<String> {
        if let Some(ref explicit) = self.name_override {
            return Some(explicit.clone());
        }
        #[cfg(feature = "std")]
        {
            let path = self.source.as_path();
            let stem = path.file_stem()?.to_str()?;
            if matches!(stem, ENTRY_POINT | MOD_ENTRY_POINT | LIB_ENTRY_POINT) {
                path.parent()
                    .and_then(|p| p.file_name())
                    .and_then(|n| n.to_str())
                    .map(ToOwned::to_owned)
            } else {
                Some(stem.to_owned())
            }
        }
        #[cfg(not(feature = "std"))]
        {
            let path = self.source.path_str();
            let (parent, file) = match path.rsplit_once(['/', '\\']) {
                Some((p, f)) => (Some(p), f),
                None => (None, path),
            };
            let stem = file.rsplit_once('.').map(|(s, _)| s).unwrap_or(file);
            if stem.is_empty() {
                return None;
            }
            if matches!(stem, ENTRY_POINT | MOD_ENTRY_POINT | LIB_ENTRY_POINT) {
                let p = parent?;
                let dir = p.rsplit(['/', '\\']).find(|s| !s.is_empty())?;
                Some(dir.to_owned())
            } else {
                Some(stem.to_owned())
            }
        }
    }

    /// Loads a module tree from `entry_path` (preferring `main.kk` over
    /// `lib.kk` at the package root).
    #[cfg(feature = "std")]
    pub fn new_from_dir(entry_path: &Path) -> Result<Module, ModuleLoadError> {
        Self::new_package_from_dir(entry_path, PackageEntry::Binary)
    }

    /// Loads a package module tree from `entry_path`.
    ///
    /// When `entry` is [`PackageEntry::Library`] (external `Umibudo.toml`
    /// dependencies), `lib.kk` is preferred over `main.kk` (and `main.kk` is
    /// not mounted as a submodule when `lib.kk` is present). When `entry` is
    /// [`PackageEntry::Binary`], `main.kk` is preferred over `lib.kk` (and when
    /// both exist, `lib.kk` is mounted as sibling module `lib`).
    #[cfg(feature = "std")]
    pub fn new_package_from_dir(
        entry_path: &Path,
        entry: PackageEntry,
    ) -> Result<Module, ModuleLoadError> {
        let mut visited = BTreeSet::new();
        let mut total_dirs = 0usize;
        Self::new_from_dir_visited(entry_path, true, entry, &mut visited, &mut total_dirs)
    }

    #[cfg(feature = "std")]
    fn enter_dir(
        entry_path: &Path,
        visited: &mut BTreeSet<PathBuf>,
        total_dirs: &mut usize,
    ) -> Result<PathBuf, ModuleLoadError> {
        const MAX_MODULE_DIRS: usize = 4_096;
        *total_dirs += 1;
        if *total_dirs > MAX_MODULE_DIRS {
            return Err(ModuleLoadError::new(format!(
                "Module directory traversal exceeded maximum limit of {} directories at `{}`",
                MAX_MODULE_DIRS,
                entry_path.display()
            )));
        }
        let canonical = fs::canonicalize(entry_path).map_err(|err| {
            ModuleLoadError::with_io(
                format!(
                    "The path `{}` could not be read as a directory",
                    entry_path.display()
                ),
                err,
            )
        })?;
        if !visited.insert(canonical.clone()) {
            return Err(ModuleLoadError::new(format!(
                "Cyclic directory symlink detected while loading module `{}`",
                entry_path.display()
            )));
        }
        Ok(canonical)
    }

    #[cfg(feature = "std")]
    fn subdir_entry_point(dir: &Path) -> Option<PathBuf> {
        let mod_path = dir.join(format!("{}.{}", MOD_ENTRY_POINT, EXTENSION));
        if mod_path.is_file() {
            return Some(mod_path);
        }
        let main_path = dir.join(format!("{}.{}", ENTRY_POINT, EXTENSION));
        if main_path.is_file() {
            return Some(main_path);
        }
        None
    }

    /// Scans a Rust 2018 companion directory (`src/net/` paired with
    /// `src/net.kk`) for child modules without requiring `mod.kk`/`main.kk`.
    #[cfg(feature = "std")]
    fn scan_companion_children(
        dir_path: &Path,
        visited: &mut BTreeSet<PathBuf>,
        total_dirs: &mut usize,
    ) -> Result<Vec<Module>, ModuleLoadError> {
        let canonical = Self::enter_dir(dir_path, visited, total_dirs)?;
        let res = Self::scan_children_entries(dir_path, visited, total_dirs, false);
        visited.remove(&canonical);
        res.map(|(_, children)| children)
    }

    #[cfg(feature = "std")]
    fn scan_children_entries(
        dir_path: &Path,
        visited: &mut BTreeSet<PathBuf>,
        total_dirs: &mut usize,
        allow_entry_points: bool,
    ) -> Result<ScannedDirEntries, ModuleLoadError> {
        let paths = fs::read_dir(dir_path).map_err(|err| {
            ModuleLoadError::with_io(
                format!(
                    "The path `{}` could not be read as a directory",
                    dir_path.display()
                ),
                err,
            )
        })?;

        let mut entry: Option<(PathBuf, Arc<Source>)> = None;
        let mut file_children: BTreeMap<String, (PathBuf, Arc<Source>)> = BTreeMap::new();
        let mut subdirs: BTreeMap<String, PathBuf> = BTreeMap::new();

        for item in paths {
            let path = item
                .map_err(|err| {
                    ModuleLoadError::with_io(
                        format!(
                            "Err while scanning the module located at `{}`",
                            dir_path.display()
                        ),
                        err,
                    )
                })?
                .path();

            if path.is_dir() {
                if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                    subdirs.insert(name.to_owned(), path);
                }
            } else if path.is_file()
                && path.extension().and_then(|x| x.to_str()) == Some(EXTENSION)
            {
                let Some(stem) = path.file_stem().and_then(|x| x.to_str()) else {
                    continue;
                };
                let source = Source::path(&path).map_err(|err| {
                    ModuleLoadError::with_io(
                        format!("Could not read source file `{}`", path.display()),
                        err,
                    )
                })?;
                if allow_entry_points && matches!(stem, ENTRY_POINT | MOD_ENTRY_POINT) {
                    if let Some((ref other_path, _)) = entry {
                        return Err(ModuleLoadError::new(format!(
                            "Two potential entry points (`{}` and `{}`) for a single module",
                            other_path.display(),
                            path.display(),
                        )));
                    }
                    entry = Some((path, source));
                } else {
                    file_children.insert(stem.to_owned(), (path, source));
                }
            }
        }

        let children = Self::resolve_child_modules(file_children, subdirs, visited, total_dirs)?;
        Ok((entry, children))
    }

    #[cfg(feature = "std")]
    fn resolve_child_modules(
        file_children: BTreeMap<String, (PathBuf, Arc<Source>)>,
        mut subdirs: BTreeMap<String, PathBuf>,
        visited: &mut BTreeSet<PathBuf>,
        total_dirs: &mut usize,
    ) -> Result<Vec<Module>, ModuleLoadError> {
        let mut children = vec![];

        for (name, (file_path, source)) in file_children {
            if let Some(sub_dir) = subdirs.remove(&name) {
                if let Some(dup_entry) = Self::subdir_entry_point(&sub_dir) {
                    return Err(ModuleLoadError::new(format!(
                        "Duplicate child module `{}` (found both `{}` and `{}`)",
                        name,
                        file_path.display(),
                        dup_entry.display(),
                    )));
                }
                let nested = Self::scan_companion_children(&sub_dir, visited, total_dirs)?;
                children.push(Module::from_parts(source, nested));
            } else {
                children.push(Module::from_parts(source, Vec::new()));
            }
        }

        for (_name, sub_dir) in subdirs {
            if Self::subdir_entry_point(&sub_dir).is_some() {
                children.push(Self::new_from_dir_visited(
                    &sub_dir,
                    false,
                    PackageEntry::Binary,
                    visited,
                    total_dirs,
                )?);
            }
        }

        children.sort_by_key(|a| a.name());
        for pair in children.windows(2) {
            if let (Some(left_name), Some(right_name)) = (pair[0].name(), pair[1].name()) {
                if left_name == right_name {
                    return Err(ModuleLoadError::new(format!(
                        "Duplicate child module `{}` (found both `{}` and `{}`)",
                        left_name,
                        pair[0].source.path_str(),
                        pair[1].source.path_str(),
                    )));
                }
            }
        }
        Ok(children)
    }

    #[cfg(feature = "std")]
    fn new_from_dir_visited(
        entry_path: &Path,
        is_package_root: bool,
        entry: PackageEntry,
        visited: &mut BTreeSet<PathBuf>,
        total_dirs: &mut usize,
    ) -> Result<Module, ModuleLoadError> {
        let canonical = Self::enter_dir(entry_path, visited, total_dirs)?;

        let result = if is_package_root {
            let paths = fs::read_dir(entry_path).map_err(|err| {
                ModuleLoadError::with_io(
                    format!(
                        "The path `{}` could not be read as a directory",
                        entry_path.display()
                    ),
                    err,
                )
            })?;

            let mut main_entry: Option<(PathBuf, Arc<Source>)> = None;
            let mut lib_entry: Option<(PathBuf, Arc<Source>)> = None;
            let mut file_children: BTreeMap<String, (PathBuf, Arc<Source>)> = BTreeMap::new();
            let mut subdirs: BTreeMap<String, PathBuf> = BTreeMap::new();

            for item in paths {
                let path = item
                    .map_err(|err| {
                        ModuleLoadError::with_io(
                            format!(
                                "Err while scanning the module located at `{}`",
                                entry_path.display()
                            ),
                            err,
                        )
                    })?
                    .path();

                if path.is_dir() {
                    if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                        subdirs.insert(name.to_owned(), path);
                    }
                } else if path.is_file()
                    && path.extension().and_then(|x| x.to_str()) == Some(EXTENSION)
                {
                    let Some(stem) = path.file_stem().and_then(|x| x.to_str()) else {
                        continue;
                    };
                    let source = Source::path(&path).map_err(|err| {
                        ModuleLoadError::with_io(
                            format!("Could not read source file `{}`", path.display()),
                            err,
                        )
                    })?;
                    if stem == ENTRY_POINT {
                        main_entry = Some((path, source));
                    } else if stem == LIB_ENTRY_POINT {
                        lib_entry = Some((path, source));
                    } else {
                        file_children.insert(stem.to_owned(), (path, source));
                    }
                }
            }

            let source = match entry {
                PackageEntry::Library => {
                    if let Some((_, src)) = lib_entry {
                        src
                    } else if let Some((_, src)) = main_entry {
                        src
                    } else {
                        return Err(ModuleLoadError::new(format!(
                            "No entry point (e.g. `{}.{}` or `{}.{}`) in the directory for the module `{}`",
                            LIB_ENTRY_POINT,
                            EXTENSION,
                            ENTRY_POINT,
                            EXTENSION,
                            entry_path.display()
                        )));
                    }
                }
                PackageEntry::Binary => {
                    if let Some((_, src)) = main_entry {
                        if let Some((lib_path, lib_src)) = lib_entry {
                            file_children.insert(LIB_ENTRY_POINT.to_owned(), (lib_path, lib_src));
                        }
                        src
                    } else if let Some((_, src)) = lib_entry {
                        src
                    } else {
                        return Err(ModuleLoadError::new(format!(
                            "No entry point (e.g. `{}.{}` or `{}.{}`) in the directory for the module `{}`",
                            ENTRY_POINT,
                            EXTENSION,
                            LIB_ENTRY_POINT,
                            EXTENSION,
                            entry_path.display()
                        )));
                    }
                }
            };

            let mut children =
                Self::resolve_child_modules(file_children, subdirs, visited, total_dirs)?;
            // If `lib.kk` was mounted as a sibling of `main.kk`, give it the
            // explicit import name `"lib"` rather than deriving the parent dir name.
            for child in &mut children {
                if child.name_override.is_none()
                    && child
                        .source
                        .as_path()
                        .file_stem()
                        .and_then(|s| s.to_str())
                        == Some(LIB_ENTRY_POINT)
                {
                    child.name_override = Some(LIB_ENTRY_POINT.to_owned());
                }
            }
            children.sort_by_key(|a| a.name());
            Ok(Module::from_parts(source, children))
        } else {
            let (entry, children) =
                Self::scan_children_entries(entry_path, visited, total_dirs, true)?;
            let (_, source) = entry.ok_or_else(|| {
                ModuleLoadError::new(format!(
                    "No entry point (e.g. `{}.{}` or `{}.{}`) in the directory for the module `{}`",
                    MOD_ENTRY_POINT,
                    EXTENSION,
                    ENTRY_POINT,
                    EXTENSION,
                    entry_path.display()
                ))
            })?;
            Ok(Module::from_parts(source, children))
        };

        visited.remove(&canonical);
        result
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::{Module, PackageEntry};
    use std::fs;

    #[test]
    fn rejects_duplicate_file_and_directory_module_collision() {
        let base = std::env::temp_dir().join(format!(
            "kk-mod-collision-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("foo")).unwrap();
        fs::write(base.join("main.kk"), "1\n").unwrap();
        fs::write(base.join("foo.kk"), "2\n").unwrap();
        fs::write(base.join("foo").join("main.kk"), "3\n").unwrap();

        let err = Module::new_from_dir(&base)
            .expect_err("foo.kk and foo/main.kk must be rejected as duplicate modules");
        assert!(
            err.message().contains("Duplicate child module `foo`"),
            "unexpected error: {}",
            err
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn supports_lib_kk_rust_2018_submodules_and_mod_kk() {
        let base = std::env::temp_dir().join(format!(
            "kk-mod-rust2018-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("net")).unwrap();
        fs::create_dir_all(base.join("auth")).unwrap();
        fs::write(base.join("lib.kk"), "@pub use net\n").unwrap();
        fs::write(base.join("main.kk"), "use lib\n1\n").unwrap();
        fs::write(base.join("net.kk"), "@pub use http\n").unwrap();
        fs::write(base.join("net").join("http.kk"), "@pub { get }\nget = x -> x\n").unwrap();
        fs::write(base.join("auth").join("mod.kk"), "@pub { check }\ncheck = x -> x\n").unwrap();

        // `PackageEntry::Library` picks `lib.kk` and ignores `main.kk`.
        let lib_mod = Module::new_package_from_dir(&base, PackageEntry::Library).unwrap();
        assert!(lib_mod.source().path_display().ends_with("lib.kk"));
        let child_names: Vec<String> = lib_mod
            .children()
            .iter()
            .filter_map(|c| c.name())
            .collect();
        assert_eq!(child_names, vec!["auth", "net"]);
        let net_mod = lib_mod
            .children()
            .iter()
            .find(|c| c.name().as_deref() == Some("net"))
            .unwrap();
        assert!(net_mod.source().path_display().ends_with("net.kk"));
        let net_children: Vec<String> = net_mod
            .children()
            .iter()
            .filter_map(|c| c.name())
            .collect();
        assert_eq!(net_children, vec!["http"]);

        // `PackageEntry::Binary` picks `main.kk` and exposes `lib.kk` as sibling `lib`.
        let bin_mod = Module::new_package_from_dir(&base, PackageEntry::Binary).unwrap();
        assert!(bin_mod.source().path_display().ends_with("main.kk"));
        let bin_children: Vec<String> = bin_mod
            .children()
            .iter()
            .filter_map(|c| c.name())
            .collect();
        assert_eq!(bin_children, vec!["auth", "lib", "net"]);

        // Collision: `net.kk` + `net/mod.kk` must be rejected.
        fs::write(base.join("net").join("mod.kk"), "42\n").unwrap();
        let err = Module::new_package_from_dir(&base, PackageEntry::Library)
            .expect_err("net.kk + net/mod.kk must collide");
        assert!(
            err.message().contains("Duplicate child module `net`"),
            "err: {}",
            err
        );

        let _ = fs::remove_dir_all(&base);
    }
}
