use std::fs;

use crate::{
    cli::NewOpts,
    manifest::{is_valid_dep_name, Manifest},
    status::{Kind, Status},
    ENTRYPOINT, MANIFEST, SOURCE,
};

pub fn new(opts: NewOpts) -> Result<(), String> {
    let package = opts.path;
    let name = match opts.name {
        Some(explicit) => {
            if !is_valid_dep_name(&explicit) {
                return Err(format!(
                    "Invalid package name `{}`: expected a lowercase kebab-case identifier",
                    explicit
                ));
            }
            explicit
        }
        None => package
            .file_name()
            .ok_or("Can not determine directory name")?
            .to_str()
            .ok_or("Directory name is not representable")?
            .to_owned(),
    };

    // create the directory
    fs::create_dir_all(&package).map_err(|_| "Unable to create package directory")?;

    if package.join(MANIFEST).is_file() {
        Status::warn().log(&format!(
            "The manifest file ({}) has already been created",
            MANIFEST
        ))
    } else {
        // write the manifest
        let manifest = Manifest::new(name.clone());
        fs::write(package.join(MANIFEST), manifest.to_toml_string())
            .map_err(|_| "Could not write manifest file")?;
    }

    if package.join(SOURCE).is_dir() {
        Status::warn().log(&format!(
            "The source directory ({}/) has already been created",
            SOURCE
        ))
    } else {
        // create the source directory
        fs::create_dir(package.join(SOURCE)).map_err(|_| "Could not create source directory")?;
    }

    let entry_file = if opts.lib { "lib.kk" } else { ENTRYPOINT };
    let entry_path = package.join(SOURCE).join(entry_file);
    if entry_path.is_file() {
        Status::warn().log(&format!(
            "The source entrypoint ({}/{}) has already been created",
            SOURCE, entry_file
        ));
    } else if opts.lib {
        fs::write(
            &entry_path,
            format!(
                ";;;; Public library module for `{name}`.\n\n@pub {{ greet }}\n\n;;; Greets `who` by name.\n;;;\n;;; ```kk\n;;; assert-eq (\"Hello, \" ~ \"KikkoScript.\") \"Hello, KikkoScript.\"\n;;; ```\ngreet :: String -> String\ngreet = who -> \"Hello, \" ~ who ~ \".\"\n"
            ),
        )
        .map_err(|_| "Could not create library entrypoint")?;
    } else {
        fs::write(
            &entry_path,
            "effect Write\n\nWrite \"Hello, KikkoScript.\\n\"\n",
        )
        .map_err(|_| "Could not create source entrypoint")?;
    }

    let gitignore_path = package.join(".gitignore");
    if !gitignore_path.exists() {
        fs::write(&gitignore_path, ".umibudo/\n*.kkb\n")
            .map_err(|_| "Could not create .gitignore")?;
    }

    Status(Kind::Success, "Finished")
        .log(&format!("The package '{}' was created successfully", name));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn new_lib_and_name_scaffolds_gitignore_manifest_and_valid_lib() {
        let base = std::env::temp_dir().join(format!("kk_new_lib_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let pkg_dir = base.join("folder-name");

        new(NewOpts {
            path: pkg_dir.clone(),
            lib: true,
            name: Some("custom-lib".to_string()),
        })
        .expect("kk new --lib --name must succeed");

        let manifest_txt = fs::read_to_string(pkg_dir.join(MANIFEST)).unwrap();
        assert!(manifest_txt.contains("name = \"custom-lib\""));
        assert!(manifest_txt.contains("edition = \"2026\""));
        assert!(pkg_dir.join("src/lib.kk").is_file());
        assert!(!pkg_dir.join("src/main.kk").exists());
        let gi = fs::read_to_string(pkg_dir.join(".gitignore")).unwrap();
        assert!(gi.contains(".umibudo/") && gi.contains("*.kkb"));

        // Generated library must pass `kk check`, `kk test`, and `kk doc`.
        crate::check::check(pkg_dir.clone(), false, false).expect("new lib passes kk check");
        crate::test::test(pkg_dir.clone()).expect("new lib passes kk test");
        let md = crate::doc::generate_markdown(&pkg_dir).expect("new lib passes kk doc");
        assert!(md.contains("greet :: String -> String"), "got:\n{}", md);

        // Missing explicit paths must fail cleanly in check and run instead of walking up.
        let missing: PathBuf = pkg_dir.join("missing.kk");
        assert!(crate::check::check(missing.clone(), false, false).is_err());
        assert!(crate::run::run_with_writer(
            crate::cli::RunOpts {
                path: missing,
                ..crate::cli::RunOpts::default()
            },
            &mut Vec::new()
        )
        .is_err());

        let _ = fs::remove_dir_all(&base);
    }
}
