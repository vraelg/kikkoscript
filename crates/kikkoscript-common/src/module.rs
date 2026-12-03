use std::{fs, path::Path, sync::Arc};

use crate::source::Source;

#[derive(Debug, Clone)]
pub struct Module {
    source: Arc<Source>,
    children: Vec<Module>,
}

pub const ENTRY_POINT: &str = "main";
pub const EXTENSION: &str = "kk";

// TODO: handle symlinks, ugh

impl Module {
    /// Constructs a `Module` directly from an in-memory [`Source`] and child
    /// modules (useful for embedded hosts and virtual module trees).
    pub fn from_parts(source: Arc<Source>, children: Vec<Module>) -> Module {
        Module { source, children }
    }

    pub fn source(&self) -> &Arc<Source> {
        &self.source
    }

    pub fn children(&self) -> &[Module] {
        &self.children
    }

    /// Derives this module's identifier from its source path:
    /// - A directory entrypoint `<dir>/main.kk` is named `<dir>`.
    /// - A file module `<name>.kk` is named `<name>`.
    pub fn name(&self) -> Option<String> {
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

    pub fn new_from_dir(entry_path: &Path) -> Result<Module, String> {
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
                    Module::new_from_dir(&path)?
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
                    }
                }
            } else {
                continue;
            };

            // append the module to the list of child modules
            children.push(module);
        }

        let source = entry.ok_or_else(|| {
            format!(
                "No entry point (e.g. `{}`) in the directory for the module `{}`",
                entry_point_name,
                entry_path.display()
            )
        })?;

        children.sort_by(|a, b| a.name().cmp(&b.name()));
        Ok(Module { source, children })
    }
}
