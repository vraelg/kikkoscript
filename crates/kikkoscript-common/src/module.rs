use alloc::{
    borrow::ToOwned,
    string::String,
    sync::Arc,
    vec::Vec,
};
#[cfg(feature = "std")]
use alloc::{collections::BTreeSet, format, vec};
#[cfg(feature = "std")]
use std::{
    fs,
    path::{Path, PathBuf},
};

use crate::source::Source;

#[derive(Debug, Clone)]
pub struct Module {
    source: Arc<Source>,
    children: Vec<Module>,
    name_override: Option<String>,
}

pub const ENTRY_POINT: &str = "main";
pub const EXTENSION: &str = "kk";

impl Module {
    /// Constructs a `Module` directly from an in-memory [`Source`] and child
    /// modules (useful for embedded hosts and virtual module trees).
    pub fn from_parts(source: Arc<Source>, children: Vec<Module>) -> Module {
        Module {
            source,
            children,
            name_override: None,
        }
    }

    /// Assigns an explicit import name to this module (used when mounting
    /// external package dependencies as named child modules while preserving
    /// their real filesystem source paths in diagnostics).
    pub fn with_name(mut self, name: impl Into<String>) -> Module {
        self.name_override = Some(name.into());
        self
    }

    pub fn source(&self) -> &Arc<Source> {
        &self.source
    }

    pub fn children(&self) -> &[Module] {
        &self.children
    }

    /// Derives this module's identifier from its explicit override or source path:
    /// - An explicit [`Module::with_name`] override takes precedence.
    /// - A directory entrypoint `<dir>/main.kk` is named `<dir>`.
    /// - A file module `<name>.kk` is named `<name>`.
    pub fn name(&self) -> Option<String> {
        if let Some(ref explicit) = self.name_override {
            return Some(explicit.clone());
        }
        #[cfg(feature = "std")]
        {
            let stem = self.source.path.file_stem()?.to_str()?;
            if stem == ENTRY_POINT {
                self.source
                    .path
                    .parent()
                    .and_then(|p| p.file_name())
                    .and_then(|n| n.to_str())
                    .map(ToOwned::to_owned)
            } else {
                Some(stem.to_owned())
            }
        }
        #[cfg(not(feature = "std"))]
        {
            let path = self.source.path.as_str();
            let (parent, file) = match path.rsplit_once(['/', '\\']) {
                Some((p, f)) => (Some(p), f),
                None => (None, path),
            };
            let stem = file.rsplit_once('.').map(|(s, _)| s).unwrap_or(file);
            if stem.is_empty() {
                return None;
            }
            if stem == ENTRY_POINT {
                let p = parent?;
                let dir = p.rsplit(['/', '\\']).find(|s| !s.is_empty())?;
                Some(dir.to_owned())
            } else {
                Some(stem.to_owned())
            }
        }
    }

    #[cfg(feature = "std")]
    pub fn new_from_dir(entry_path: &Path) -> Result<Module, String> {
        let mut visited = BTreeSet::new();
        let mut total_dirs = 0usize;
        Self::new_from_dir_visited(entry_path, &mut visited, &mut total_dirs)
    }

    #[cfg(feature = "std")]
    fn new_from_dir_visited(
        entry_path: &Path,
        visited: &mut BTreeSet<PathBuf>,
        total_dirs: &mut usize,
    ) -> Result<Module, String> {
        const MAX_MODULE_DIRS: usize = 4_096;
        *total_dirs += 1;
        if *total_dirs > MAX_MODULE_DIRS {
            return Err(format!(
                "Module directory traversal exceeded maximum limit of {} directories at `{}`",
                MAX_MODULE_DIRS,
                entry_path.display()
            ));
        }
        let canonical = fs::canonicalize(entry_path).map_err(|_| {
            format!(
                "The path `{}` could not be read as a directory",
                entry_path.display()
            )
        })?;
        if !visited.insert(canonical.clone()) {
            return Err(format!(
                "Cyclic directory symlink detected while loading module `{}`",
                entry_path.display()
            ));
        }

        // grab the entries in the directory
        let paths = fs::read_dir(entry_path).map_err(|_| {
            format!(
                "The path `{}` could not be read as a directory",
                entry_path.display()
            )
        })?;

        // incrementally build up the struct
        let entry_point_name = format!("{}.{}", ENTRY_POINT, EXTENSION);
        let mut entry: Option<Arc<Source>> = None;
        let mut children = vec![];

        for path in paths {
            // get an actual entry
            let path = path
                .map_err(|_| {
                    format!(
                        "Err while scanning the module located at `{}`",
                        entry_path.display()
                    )
                })?
                .path();

            // classify the entry
            let is_source_file = path.extension().map(|x| x == EXTENSION).unwrap_or(false);
            let is_entry_point = path.file_stem().map(|x| x == ENTRY_POINT).unwrap_or(false);

            // grab the module at the given path
            let module = if path.is_dir() {
                if path.join(&entry_point_name).exists() {
                    Module::new_from_dir_visited(&path, visited, total_dirs)?
                } else {
                    continue;
                }
            } else if path.is_file() && is_source_file {
                let source = Source::path(&path)
                    .map_err(|_| format!("Could not read source file `{}`", path.display()))?;

                if is_entry_point {
                    if let Some(other_path) = entry {
                        return Err(format!(
                            "Two potential entry points (`{}` and `{}`) for a single module",
                            other_path.path.display(),
                            path.display(),
                        ));
                    } else {
                        entry = Some(source);
                    }
                    continue;
                } else {
                    Module {
                        source,
                        children: Vec::new(),
                        name_override: None,
                    }
                }
            } else {
                continue;
            };

            // append the module to the list of child modules
            children.push(module);
        }

        visited.remove(&canonical);

        let source = entry.ok_or_else(|| {
            format!(
                "No entry point (e.g. `{}`) in the directory for the module `{}`",
                entry_point_name,
                entry_path.display()
            )
        })?;

        children.sort_by(|a, b| a.name().cmp(&b.name()));
        for pair in children.windows(2) {
            if let (Some(left_name), Some(right_name)) = (pair[0].name(), pair[1].name()) {
                if left_name == right_name {
                    return Err(format!(
                        "Duplicate child module `{}` (found both `{}` and `{}`)",
                        left_name,
                        pair[0].source.path.display(),
                        pair[1].source.path.display(),
                    ));
                }
            }
        }
        Ok(Module {
            source,
            children,
            name_override: None,
        })
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::Module;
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
            err.contains("Duplicate child module `foo`"),
            "unexpected error: {}",
            err
        );

        let _ = fs::remove_dir_all(&base);
    }
}
