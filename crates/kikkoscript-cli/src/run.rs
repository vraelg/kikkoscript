use std::{io, path::PathBuf};

use kikkoscript::{
    compile_module_with_prelude, compile_with_prelude, kernel, run_with_handler, Data, Module,
    Source,
};

use crate::{manifest::Manifest, SOURCE};

pub fn run(path: PathBuf) -> Result<(), String> {
    let closure = if path.is_file() {
        let source = Source::path(&path)
            .map_err(|_| format!("Could not find source file '{}'", path.display()))?;
        compile_with_prelude(source).map_err(|e| e.to_string())?
    } else {
        let (_manifest, root) = Manifest::package(&path)?;
        let module = Module::new_from_dir(&root.join(SOURCE))?;
        compile_module_with_prelude(&module).map_err(|e| e.to_string())?
    };

    let mut stdout = io::stdout();
    let result = run_with_handler(closure, |mut effect| {
        if let Some(res) = kernel::handle_io(&mut effect, &mut stdout) {
            res
        } else if let Some(res) = kernel::handle_shell(&mut effect) {
            res
        } else {
            Err(effect.format_unhandled())
        }
    })
    .map_err(|e| e.to_string())?;

    if result != Data::Unit {
        println!("{}", result);
    }

    Ok(())
}
