use std::{io, path::PathBuf};

use kikkoscript::{compile, kernel, run_with_handler, Data, Source};

use crate::{manifest::Manifest, ENTRYPOINT, SOURCE};

pub fn run(path: PathBuf) -> Result<(), String> {
    let file = if path.is_file() {
        path
    } else {
        let (_manifest, root) = Manifest::package(&path)?;
        root.join(SOURCE).join(ENTRYPOINT)
    };

    let source = Source::path(&file)
        .map_err(|_| format!("Could not find source file '{}'", file.display()))?;

    let closure = compile(source).map_err(|e| e.to_string())?;
    let mut stdout = io::stdout();
    let result = run_with_handler(closure, |mut effect| {
        if let Some(res) = kernel::handle_io(&mut effect, &mut stdout) {
            res
        } else {
            Err(format!("Unhandled effect `{}`", effect.name()))
        }
    })
    .map_err(|e| e.to_string())?;

    if result != Data::Unit {
        println!("{}", result);
    }

    Ok(())
}
