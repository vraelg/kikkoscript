use std::{fs::File, io::Read, path::Path};

use serde::{Deserialize, Serialize};
use toml::{self, map::Map};

use crate::MANIFEST;

#[derive(Serialize, Deserialize)]
pub struct Manifest {
    pub package: Package,
    #[serde(default)]
    pub dependencies: Map<String, toml::Value>,
}

#[derive(Serialize, Deserialize)]
pub struct Package {
    // required keys
    pub name: String,         // package name
    pub version: String,      // package version, using semver
    #[serde(default)]
    pub authors: Vec<String>, // package authors

    // optional keys
    pub readme: Option<String>,        // path to package's readme
    pub license: Option<String>,       // path to package's license
    pub repository: Option<String>,    // URL to package's repository
    pub documentation: Option<String>, // URL to package's documentation
}

impl Manifest {
    pub fn new(name: String) -> Manifest {
        Manifest {
            package: Package {
                name,
                version: "0.1.0".to_string(),
                authors: vec![],
                readme: None,
                license: None,
                repository: None,
                documentation: None,
            },
            dependencies: Map::new(),
        }
    }

    pub fn package(mut path: &Path) -> Result<(Manifest, &Path), String> {
        let mut source = String::new();
        let mut file = None;

        // search up path for manifest
        while file.is_none() {
            match File::open(path.join(MANIFEST)) {
                Err(_) => {
                    path = path
                        .parent()
                        .ok_or("The manifest file could not be found")?;
                }
                Ok(f) => {
                    file = Some(f);
                }
            };
        }

        file.unwrap()
            .read_to_string(&mut source)
            .map_err(|e| format!("The manifest file could not be read: {}", e))?;

        let manifest = Manifest::parse(&source)?;
        if manifest.package.name.trim().is_empty() {
            return Err("Package `name` in manifest cannot be empty".to_string());
        }
        Ok((manifest, path))
    }

    pub fn parse(source: &str) -> Result<Manifest, String> {
        toml::from_str(source).map_err(|e| format!("Could not parse manifest file: {}", e))
    }
}
