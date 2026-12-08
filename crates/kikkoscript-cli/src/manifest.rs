use std::{collections::BTreeMap, fs::File, io::Read, path::Path};

use crate::MANIFEST;

/// Parsed `Umibudo.toml` package manifest using a zero-dependency TOML-subset
/// parser (no `serde` or `toml` crate needed).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub package: Package,
    pub dependencies: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    pub name: String,
    pub version: String,
    pub authors: Vec<String>,
    pub readme: Option<String>,
    pub license: Option<String>,
    pub repository: Option<String>,
    pub documentation: Option<String>,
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
            dependencies: BTreeMap::new(),
        }
    }

    /// Serializes this manifest cleanly into `Umibudo.toml` format.
    pub fn to_toml_string(&self) -> String {
        let mut out = String::new();
        out.push_str("[package]\n");
        out.push_str(&format!("name = {}\n", toml_quote(&self.package.name)));
        out.push_str(&format!(
            "version = {}\n",
            toml_quote(&self.package.version)
        ));
        if !self.package.authors.is_empty() {
            let items: Vec<String> = self.package.authors.iter().map(|a| toml_quote(a)).collect();
            out.push_str(&format!("authors = [{}]\n", items.join(", ")));
        }
        if let Some(ref readme) = self.package.readme {
            out.push_str(&format!("readme = {}\n", toml_quote(readme)));
        }
        if let Some(ref license) = self.package.license {
            out.push_str(&format!("license = {}\n", toml_quote(license)));
        }
        if let Some(ref repo) = self.package.repository {
            out.push_str(&format!("repository = {}\n", toml_quote(repo)));
        }
        if let Some(ref docs) = self.package.documentation {
            out.push_str(&format!("documentation = {}\n", toml_quote(docs)));
        }
        if !self.dependencies.is_empty() {
            out.push_str("\n[dependencies]\n");
            for (k, v) in &self.dependencies {
                out.push_str(&format!("{} = {}\n", k, toml_quote(v)));
            }
        }
        out
    }

    pub fn package(mut path: &Path) -> Result<(Manifest, &Path), String> {
        let mut source = String::new();
        let mut file = None;

        // Search up parent directories for `Umibudo.toml`.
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
        manifest.validate()?;
        Ok((manifest, path))
    }

    /// Validates required package fields and explicitly rejects external
    /// `[dependencies]` entries until a package registry resolver exists rather
    /// than silently ignoring them.
    pub fn validate(&self) -> Result<(), String> {
        if self.package.name.trim().is_empty() {
            return Err("Package `name` in manifest cannot be empty".to_string());
        }
        if self.package.version.trim().is_empty() {
            return Err("Package `version` in manifest cannot be empty".to_string());
        }
        if !self.dependencies.is_empty() {
            let names: Vec<&str> = self.dependencies.keys().map(String::as_str).collect();
            return Err(format!(
                "Package `{}` declares external dependencies ({}), which Umibudo does not resolve yet",
                self.package.name,
                names.join(", ")
            ));
        }
        Ok(())
    }

    /// Zero-dependency TOML-subset parser for `Umibudo.toml`.
    pub fn parse(source: &str) -> Result<Manifest, String> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Section {
            Root,
            Package,
            Dependencies,
        }

        let mut section = Section::Root;
        let mut name: Option<String> = None;
        let mut version: Option<String> = None;
        let mut authors: Vec<String> = Vec::new();
        let mut readme: Option<String> = None;
        let mut license: Option<String> = None;
        let mut repository: Option<String> = None;
        let mut documentation: Option<String> = None;
        let mut dependencies: BTreeMap<String, String> = BTreeMap::new();

        for (idx, raw_line) in source.lines().enumerate() {
            let line_no = idx + 1;
            let line = strip_toml_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            if line.starts_with('[') {
                if !line.ends_with(']') {
                    return Err(format!(
                        "Could not parse manifest file: unclosed section header on line {}",
                        line_no
                    ));
                }
                let header = line[1..line.len() - 1].trim();
                section = match header {
                    "package" => Section::Package,
                    "dependencies" => Section::Dependencies,
                    other => {
                        return Err(format!(
                            "Could not parse manifest file: unknown section `[{}]` on line {}",
                            other, line_no
                        ))
                    }
                };
                continue;
            }

            let Some((raw_key, raw_val)) = line.split_once('=') else {
                return Err(format!(
                    "Could not parse manifest file: expected `key = value` on line {}",
                    line_no
                ));
            };
            let key = raw_key.trim();
            let val = raw_val.trim();
            if key.is_empty() {
                return Err(format!(
                    "Could not parse manifest file: empty key on line {}",
                    line_no
                ));
            }

            match section {
                Section::Root => {
                    return Err(format!(
                        "Could not parse manifest file: key `{}` must appear inside `[package]` or `[dependencies]` (line {})",
                        key, line_no
                    ));
                }
                Section::Package => match key {
                    "name" => name = Some(parse_toml_string(val, line_no)?),
                    "version" => version = Some(parse_toml_string(val, line_no)?),
                    "authors" => authors = parse_toml_string_array(val, line_no)?,
                    "readme" => readme = Some(parse_toml_string(val, line_no)?),
                    "license" => license = Some(parse_toml_string(val, line_no)?),
                    "repository" => repository = Some(parse_toml_string(val, line_no)?),
                    "documentation" => documentation = Some(parse_toml_string(val, line_no)?),
                    other => {
                        return Err(format!(
                            "Could not parse manifest file: unknown `[package]` key `{}` on line {}",
                            other, line_no
                        ))
                    }
                },
                Section::Dependencies => {
                    let spec = if val.starts_with('"') || val.starts_with('\'') {
                        parse_toml_string(val, line_no)?
                    } else {
                        val.to_string()
                    };
                    dependencies.insert(key.to_string(), spec);
                }
            }
        }

        let name = name.ok_or_else(|| {
            "Could not parse manifest file: missing required `[package].name`".to_string()
        })?;
        let version = version.ok_or_else(|| {
            "Could not parse manifest file: missing required `[package].version`".to_string()
        })?;

        Ok(Manifest {
            package: Package {
                name,
                version,
                authors,
                readme,
                license,
                repository,
                documentation,
            },
            dependencies,
        })
    }
}

fn toml_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn strip_toml_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (i, &b) in bytes.iter().enumerate() {
        if in_double {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_double = false;
            }
        } else if in_single {
            if b == b'\'' {
                in_single = false;
            }
        } else if b == b'"' {
            in_double = true;
        } else if b == b'\'' {
            in_single = true;
        } else if b == b'#' {
            return &line[..i];
        }
    }
    line
}

fn parse_toml_string(val: &str, line_no: usize) -> Result<String, String> {
    if val.starts_with('\'') && val.ends_with('\'') && val.len() >= 2 {
        let inner = &val[1..val.len() - 1];
        if inner.contains('\'') {
            return Err(format!(
                "Could not parse manifest file: unescaped single quote on line {}",
                line_no
            ));
        }
        return Ok(inner.to_string());
    }
    if !(val.starts_with('"') && val.ends_with('"') && val.len() >= 2) {
        return Err(format!(
            "Could not parse manifest file: expected quoted string on line {}",
            line_no
        ));
    }
    let inner = &val[1..val.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '"' {
            return Err(format!(
                "Could not parse manifest file: unescaped quote inside string on line {}",
                line_no
            ));
        } else if ch == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    return Err(format!(
                        "Could not parse manifest file: unsupported escape `\\{}` on line {}",
                        other, line_no
                    ))
                }
                None => {
                    return Err(format!(
                        "Could not parse manifest file: trailing backslash on line {}",
                        line_no
                    ))
                }
            }
        } else {
            out.push(ch);
        }
    }
    Ok(out)
}

fn parse_toml_string_array(val: &str, line_no: usize) -> Result<Vec<String>, String> {
    if !(val.starts_with('[') && val.ends_with(']')) {
        return Err(format!(
            "Could not parse manifest file: expected array `[...]` on line {}",
            line_no
        ));
    }
    let inner = val[1..val.len() - 1].trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut items = Vec::new();
    let mut cur = String::new();
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for ch in inner.chars() {
        if in_double {
            cur.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            cur.push(ch);
            if ch == '\'' {
                in_single = false;
            }
        } else if ch == '"' {
            in_double = true;
            cur.push(ch);
        } else if ch == '\'' {
            in_single = true;
            cur.push(ch);
        } else if ch == ',' {
            let trimmed = cur.trim();
            if !trimmed.is_empty() {
                items.push(parse_toml_string(trimmed, line_no)?);
            }
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    let trimmed = cur.trim();
    if !trimmed.is_empty() {
        items.push(parse_toml_string(trimmed, line_no)?);
    }
    Ok(items)
}

#[cfg(test)]
mod tests {
    use super::Manifest;

    #[test]
    fn round_trip_zero_dep_manifest_parser() {
        let mut m = Manifest::new("hello-kk".to_string());
        m.package.authors = vec!["Gavriel Aela <aela@tuta.com>".to_string()];
        m.package.license = Some("MIT".to_string());
        let rendered = m.to_toml_string();
        let parsed = Manifest::parse(&rendered).expect("manifest should round-trip");
        assert_eq!(parsed, m);
        parsed.validate().expect("valid manifest");
    }

    #[test]
    fn rejects_unsupported_external_dependencies() {
        let src = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
foo = "1.0"
"#;
        let parsed = Manifest::parse(src).expect("should parse");
        let err = parsed.validate().unwrap_err();
        assert!(err.contains("foo"), "unexpected error: {err}");
    }

    #[test]
    fn rejects_unescaped_interior_quotes_in_manifest_strings() {
        let bad_double = "[package]\nname = \"a\"b\"\nversion = \"0.1.0\"\n";
        assert!(Manifest::parse(bad_double).is_err());

        let bad_single = "[package]\nname = 'a'b'\nversion = '0.1.0'\n";
        assert!(Manifest::parse(bad_single).is_err());
    }
}
