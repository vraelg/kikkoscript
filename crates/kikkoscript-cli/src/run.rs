use std::{io, path::PathBuf};

use kikkoscript::{
    compile_module_with_prelude, compile_with_prelude, host::Host, kernel, run_with_handler, Data,
    Source,
};

use crate::{deps, manifest::Manifest};

/// Default VM instruction step budget when `kk run --sandbox` is active.
const CLI_SANDBOX_STEPS: usize = 5_000_000;

pub fn run(path: PathBuf, sandbox: bool, allow_shell: bool) -> Result<(), String> {
    if sandbox {
        let mut stdout = io::stdout();
        let mut host = Host::sandbox(CLI_SANDBOX_STEPS)
            .with_macros(false)
            .with_io(&mut stdout);
        let result = if path.is_file() {
            host.eval_file(&path).map_err(|e| e.to_string())?
        } else {
            let (manifest, root) = Manifest::package(&path)?;
            let module = deps::load_package_module(root, &manifest, false)?;
            host.eval_module(&module).map_err(|e| e.to_string())?
        };
        if result != Data::Unit {
            println!("{}", result);
        }
        return Ok(());
    }

    let closure = if path.is_file() {
        let source = Source::path(&path)
            .map_err(|_| format!("Could not find source file '{}'", path.display()))?;
        compile_with_prelude(source).map_err(|e| e.to_string())?
    } else {
        let (manifest, root) = Manifest::package(&path)?;
        let module = deps::load_package_module(root, &manifest, true)?;
        compile_module_with_prelude(&module).map_err(|e| e.to_string())?
    };

    let mut stdout = io::stdout();
    let result = run_with_handler(closure, |mut effect| {
        if let Some(res) = kernel::handle_io(&mut effect, &mut stdout) {
            res
        } else if allow_shell {
            if let Some(res) = kernel::handle_shell(&mut effect) {
                res
            } else {
                Err(effect.format_unhandled())
            }
        } else if effect.name() == "Exec-Shell" || effect.name() == "Exec" {
            Err(format!(
                "Subprocess effect `{}` is disabled by default in `kk run` (re-run with `--allow-shell` to grant subprocess execution)",
                effect.name()
            ))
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
