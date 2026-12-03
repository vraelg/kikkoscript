use std::path::PathBuf;

use kikkoscript::{typecheck_module_with_prelude, typecheck_with_prelude, Module, Source};

use crate::{manifest::Manifest, SOURCE};

/// Runs static Hindley-Milner + Rémy row + effect-row type checking on a
/// single `.kk` file or Umibudo package and prints its inferred type.
pub fn check(path: PathBuf) -> Result<(), String> {
    let inferred = if path.is_file() {
        let source = Source::path(&path)
            .map_err(|_| format!("Could not find source file '{}'", path.display()))?;
        typecheck_with_prelude(source).map_err(|e| e.to_string())?
    } else {
        let (_manifest, root) = Manifest::package(&path)?;
        let module = Module::new_from_dir(&root.join(SOURCE))?;
        typecheck_module_with_prelude(&module).map_err(|e| e.to_string())?
    };

    println!("ok: {}", inferred);
    Ok(())
}
