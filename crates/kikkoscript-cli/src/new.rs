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
        None => {
            let raw = package
                .file_name()
                .ok_or("Can not determine directory name")?
                .to_str()
                .ok_or("Directory name is not representable")?;
            if !is_valid_dep_name(raw) {
                return Err(format!(
                    "Directory name `{}` is not a valid lowercase kebab-case package name (pass `--name <pkg>`)",
                    raw
                ));
            }
            raw.to_owned()
        }
    };

    let clean_pkg = crate::manifest::strip_trailing_slashes(&package);
    if let Ok(meta) = fs::symlink_metadata(&clean_pkg) {
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: refusing to create package at symlink '{}'",
                package.display()
            ));
        }
        if !meta.is_dir() {
            return Err(format!(
                "Package path '{}' already exists and is not a directory",
                package.display()
            ));
        }
    } else {
        fs::create_dir_all(&clean_pkg).map_err(|_| "Unable to create package directory")?;
    }

    let manifest_path = clean_pkg.join(MANIFEST);
    if let Ok(meta) = fs::symlink_metadata(&manifest_path) {
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: refusing symlink at '{}'",
                manifest_path.display()
            ));
        }
        Status::warn().log(&format!(
            "The manifest file ({}) has already been created",
            MANIFEST
        ))
    } else {
        let manifest = Manifest::new(name.clone());
        manifest.validate()?;
        crate::manifest::write_bytes_atomic_excl(
            &manifest_path,
            manifest.to_toml_string().as_bytes(),
            false,
        )
        .map_err(|e| format!("Could not write manifest file: {}", e))?;
    }

    let src_dir = clean_pkg.join(SOURCE);
    if let Ok(meta) = fs::symlink_metadata(&src_dir) {
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: refusing symlink at '{}'",
                src_dir.display()
            ));
        }
        if !meta.is_dir() {
            return Err(format!(
                "Expected directory at '{}'",
                src_dir.display()
            ));
        }
        Status::warn().log(&format!(
            "The source directory ({}/) has already been created",
            SOURCE
        ))
    } else {
        fs::create_dir(&src_dir).map_err(|_| "Could not create source directory")?;
    }

    let entry_file = if opts.lib { "lib.kk" } else { ENTRYPOINT };
    let entry_path = src_dir.join(entry_file);
    if let Ok(meta) = fs::symlink_metadata(&entry_path) {
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: refusing symlink at '{}'",
                entry_path.display()
            ));
        }
        Status::warn().log(&format!(
            "The source entrypoint ({}/{}) has already been created",
            SOURCE, entry_file
        ));
    } else if opts.lib {
        let lib_src = format!(
            ";;;; Public library module for `{name}`.\n\n@pub {{ greet }}\n\n;;; Greets `who` by name.\n;;;\n;;; ```kk\n;;; assert-eq (\"Hello, \" ~ \"KikkoScript.\") \"Hello, KikkoScript.\"\n;;; ```\ngreet :: String -> String\ngreet = who -> \"Hello, \" ~ who ~ \".\"\n"
        );
        crate::manifest::write_bytes_atomic_excl(&entry_path, lib_src.as_bytes(), false)
            .map_err(|e| format!("Could not create library entrypoint: {}", e))?;
    } else {
        crate::manifest::write_bytes_atomic_excl(
            &entry_path,
            b"use std.io.{ println }\n\nprintln \"Hello, KikkoScript.\"\n",
            false,
        )
        .map_err(|e| format!("Could not create source entrypoint: {}", e))?;
    }

    let gitignore_path = clean_pkg.join(".gitignore");
    if let Ok(meta) = fs::symlink_metadata(&gitignore_path) {
        if meta.file_type().is_symlink() {
            return Err(format!(
                "Security error: refusing symlink at '{}'",
                gitignore_path.display()
            ));
        }
    } else {
        crate::manifest::write_bytes_atomic_excl(&gitignore_path, b".umibudo/\n*.kkb\n", false)
            .map_err(|e| format!("Could not create .gitignore: {}", e))?;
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
