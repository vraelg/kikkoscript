use std::path::PathBuf;

use kikkoscript::{compile, run as eval_closure, Data, Source};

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
    let result = eval_closure(closure).map_err(|e| e.to_string())?;

    if result != Data::Unit {
        println!("{}", result);
    }

    Ok(())
}
