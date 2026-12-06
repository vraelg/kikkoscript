use std::path::PathBuf;

use kikkoscript::{
    typecheck_module_with_prelude, typecheck_module_with_prelude_union, typecheck_with_prelude,
    typecheck_with_prelude_union, Module, Source,
};

use crate::{cli::TypeSystem, manifest::Manifest, SOURCE};

/// Runs static type checking on a single `.kk` file or Umibudo package and
/// prints its inferred type (`--types=hm` for Hindley-Milner + Rémy rows, or
/// `--types=union` for polar Simple-Sub `(A | B)` algebraic subtyping).
pub fn check(path: PathBuf, types: TypeSystem) -> Result<(), String> {
    let rendered = match types {
        TypeSystem::Hm => {
            let inferred = if path.is_file() {
                let source = Source::path(&path)
                    .map_err(|_| format!("Could not find source file '{}'", path.display()))?;
                typecheck_with_prelude(source).map_err(|e| e.to_string())?
            } else {
                let (_manifest, root) = Manifest::package(&path)?;
                let module = Module::new_from_dir(&root.join(SOURCE))?;
                typecheck_module_with_prelude(&module).map_err(|e| e.to_string())?
            };
            inferred.to_string()
        }
        TypeSystem::Union => {
            let inferred = if path.is_file() {
                let source = Source::path(&path)
                    .map_err(|_| format!("Could not find source file '{}'", path.display()))?;
                typecheck_with_prelude_union(source).map_err(|e| e.to_string())?
            } else {
                let (_manifest, root) = Manifest::package(&path)?;
                let module = Module::new_from_dir(&root.join(SOURCE))?;
                typecheck_module_with_prelude_union(&module).map_err(|e| e.to_string())?
            };
            inferred.to_string()
        }
    };

    println!("ok: {}", rendered);
    Ok(())
}
