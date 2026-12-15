use std::{collections::BTreeMap, fs::File, io::Read, path::Path};

use crate::MANIFEST;

/// A single `[dependencies]` entry declared in `Umibudo.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DependencySpec {
    /// Local path dependency relative to the package directory:
    /// `math-lib = { path = "../math-lib" }`
    Path { path: String },
    /// Commit-pinned Git repository dependency (exact 40-hex commit SHA
    /// required for Nix-flake reproducibility):
    /// `util = { git = "https://example.org/util.git", rev = "0123..." }`
    Git { git: String, rev: String },
    /// Unsupported bare registry/version specification (rejected by `validate`).
    Unsupported(String),
}

/// Parsed `Umibudo.toml` package manifest using a zero-dependency TOML-subset
/// parser (no `serde` or `toml` crate needed).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub package: Package,
    pub dependencies: BTreeMap<String, DependencySpec>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    pub name: String,
    pub version: String,
    pub edition: Option<String>,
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
                edition: Some(kikkoscript::Edition::default().as_str().to_string()),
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
        if let Some(ref edition) = self.package.edition {
            out.push_str(&format!("edition = {}\n", toml_quote(edition)));
        }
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
            for (k, spec) in &self.dependencies {
                match spec {
                    DependencySpec::Path { path } => {
                        out.push_str(&format!("{} = {{ path = {} }}\n", k, toml_quote(path)));
                    }
                    DependencySpec::Git { git, rev } => {
                        out.push_str(&format!(
                            "{} = {{ git = {}, rev = {} }}\n",
                            k,
                            toml_quote(git),
                            toml_quote(rev)
                        ));
                    }
                    DependencySpec::Unsupported(raw) => {
                        out.push_str(&format!("{} = {}\n", k, toml_quote(raw)));
                    }
                }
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

    /// Validates required package fields and ensures every `[dependencies]`
    /// entry uses either a local `path` or an exact 40-hex commit-pinned `git`
    /// `rev` (rejecting floating refs and unsupported registry version strings).
    pub fn validate(&self) -> Result<(), String> {
        if !is_valid_dep_name(&self.package.name) {
            return Err(format!(
                "Invalid package `name` `{}` in manifest: expected a lowercase kebab-case identifier",
                self.package.name
            ));
        }
        if self.package.version.trim().is_empty()
            || self.package.version.bytes().any(|b| b < 0x20 || b == 0x7f)
        {
            return Err("Package `version` in manifest cannot be empty or contain control characters".to_string());
        }
        if let Some(ref edition) = self.package.edition {
            kikkoscript::Edition::parse(edition)?;
        }
        for (dep_name, spec) in &self.dependencies {
            if !is_valid_dep_name(dep_name) {
                return Err(format!(
                    "Invalid dependency name `{}` in `{}`: expected a lowercase kebab-case identifier",
                    dep_name, self.package.name
                ));
            }
            match spec {
                DependencySpec::Path { path } => {
                    if path.trim().is_empty() || path.bytes().any(|b| b == 0) {
                        return Err(format!(
                            "Dependency `{}` has an empty or NUL-containing `path` in manifest",
                            dep_name
                        ));
                    }
                }
                DependencySpec::Git { git, rev } => {
                    validate_git_url(git, true).map_err(|reason| {
                        format!(
                            "Dependency `{}` has an invalid `git` URL `{}`: {}",
                            dep_name, git, reason
                        )
                    })?;
                    if !is_valid_git_rev(rev) {
                        return Err(format!(
                            "Dependency `{}` must pin an exact 40-character hexadecimal git commit SHA in `rev` (got `{}`)",
                            dep_name, rev
                        ));
                    }
                }
                DependencySpec::Unsupported(raw) => {
                    return Err(format!(
                        "Dependency `{}` uses unsupported registry spec `{}`; Umibudo supports `{{ path = \"...\" }}` or commit-pinned `{{ git = \"...\", rev = \"<40-hex-sha>\" }}`",
                        dep_name, raw
                    ));
                }
            }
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
        let mut edition: Option<String> = None;
        let mut authors: Vec<String> = Vec::new();
        let mut readme: Option<String> = None;
        let mut license: Option<String> = None;
        let mut repository: Option<String> = None;
        let mut documentation: Option<String> = None;
        let mut seen_pkg_keys: std::collections::BTreeSet<String> =
            std::collections::BTreeSet::new();
        let mut dependencies: BTreeMap<String, DependencySpec> = BTreeMap::new();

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
                Section::Package => {
                    if !seen_pkg_keys.insert(key.to_string()) {
                        return Err(format!(
                            "Could not parse manifest file: duplicate `[package]` key `{}` on line {}",
                            key, line_no
                        ));
                    }
                    match key {
                        "name" => name = Some(parse_toml_string(val, line_no)?),
                        "version" => version = Some(parse_toml_string(val, line_no)?),
                        "edition" => edition = Some(parse_toml_string(val, line_no)?),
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
                    }
                }
                Section::Dependencies => {
                    let spec = parse_dependency_spec(key, val, line_no)?;
                    if dependencies.insert(key.to_string(), spec).is_some() {
                        return Err(format!(
                            "Could not parse manifest file: duplicate dependency `{}` on line {}",
                            key, line_no
                        ));
                    }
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
                edition,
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

pub fn is_valid_dep_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_lowercase() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '_')
}

pub fn is_valid_git_rev(rev: &str) -> bool {
    rev.len() == 40 && rev.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Validates a Git dependency URL against Umibudo's protocol allowlist.
///
/// Permits `https://`, `ssh://`, SCP-style `git@<host>:<path>`, and (only when
/// `allow_file_scheme` is `true`, i.e. top-level local manifests) `file://`.
/// Explicitly rejects `ext::`, `fd::`, cleartext `http://` / `git://`, leading
/// `-` flags, whitespace, NUL, and ASCII control characters.
///
/// Returns `Ok(true)` iff the URL uses the `file://` scheme.
pub fn validate_git_url(url: &str, allow_file_scheme: bool) -> Result<bool, String> {
    if url.is_empty() {
        return Err("URL cannot be empty".to_string());
    }
    if url.starts_with('-') {
        return Err("URL cannot start with `-`".to_string());
    }
    if url
        .bytes()
        .any(|b| b <= 0x20 || b == 0x7f || b == b'\0')
    {
        return Err("URL contains whitespace or control characters".to_string());
    }
    let lower = url.to_ascii_lowercase();
    if lower.starts_with("ext::") || lower.starts_with("fd::") {
        return Err("dangerous git remote helper protocol (`ext::`/`fd::`) is forbidden".to_string());
    }
    if lower.starts_with("http://") || lower.starts_with("git://") {
        return Err("unencrypted git protocol (`http://`/`git://`) is forbidden; use `https://` or `ssh://`".to_string());
    }
    if lower.starts_with("https://") {
        if url.len() <= "https://".len() {
            return Err("missing host in `https://` URL".to_string());
        }
        return Ok(false);
    }
    if lower.starts_with("ssh://") {
        if url.len() <= "ssh://".len() {
            return Err("missing host in `ssh://` URL".to_string());
        }
        return Ok(false);
    }
    if lower.starts_with("file://") {
        if !allow_file_scheme {
            return Err("`file://` git URLs are forbidden inside remote Git dependencies".to_string());
        }
        if url.len() <= "file://".len() {
            return Err("missing path in `file://` URL".to_string());
        }
        return Ok(true);
    }
    // SCP-style SSH: `git@host:owner/repo.git`
    if let Some(rest) = url.strip_prefix("git@") {
        if let Some((host, path)) = rest.split_once(':') {
            let host_ok = !host.is_empty()
                && !host.starts_with('-')
                && !host.contains('/')
                && host
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-');
            let path_ok = !path.is_empty() && !path.starts_with('-');
            if host_ok && path_ok {
                return Ok(false);
            }
        }
    }
    Err("unsupported git URL scheme (expected `https://`, `ssh://`, `git@host:path`, or top-level `file://`)".to_string())
}

fn parse_dependency_spec(name: &str, val: &str, line_no: usize) -> Result<DependencySpec, String> {
    if val.starts_with('"') || val.starts_with('\'') {
        let raw = parse_toml_string(val, line_no)?;
        return Ok(DependencySpec::Unsupported(raw));
    }
    if !(val.starts_with('{') && val.ends_with('}')) {
        return Ok(DependencySpec::Unsupported(val.to_string()));
    }
    let inner = val[1..val.len() - 1].trim();
    let mut fields: BTreeMap<String, String> = BTreeMap::new();
    let mut cur = String::new();
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut parts: Vec<String> = Vec::new();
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
                parts.push(trimmed.to_string());
            }
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    let trimmed = cur.trim();
    if !trimmed.is_empty() {
        parts.push(trimmed.to_string());
    }

    for part in parts {
        let Some((k, v)) = part.split_once('=') else {
            return Err(format!(
                "Could not parse dependency `{}` on line {}: expected `key = \"value\"` inside inline table",
                name, line_no
            ));
        };
        let key = k.trim();
        let sval = parse_toml_string(v.trim(), line_no)?;
        if fields.insert(key.to_string(), sval).is_some() {
            return Err(format!(
                "Duplicate key `{}` in dependency `{}` on line {}",
                key, name, line_no
            ));
        }
    }

    for key in fields.keys() {
        if matches!(key.as_str(), "branch" | "tag") {
            return Err(format!(
                "Dependency `{}` on line {} uses floating git ref `{}`; Umibudo requires an exact 40-character commit SHA `rev` for reproducibility",
                name, line_no, key
            ));
        }
        if !matches!(key.as_str(), "path" | "git" | "rev") {
            return Err(format!(
                "Unknown dependency key `{}` in `{}` on line {}",
                key, name, line_no
            ));
        }
    }

    let path = fields.remove("path");
    let git = fields.remove("git");
    let rev = fields.remove("rev");

    match (path, git, rev) {
        (Some(p), None, None) => Ok(DependencySpec::Path { path: p }),
        (None, Some(g), Some(r)) => Ok(DependencySpec::Git { git: g, rev: r }),
        (None, Some(_), None) => Err(format!(
            "Git dependency `{}` on line {} is missing required 40-character commit SHA `rev`",
            name, line_no
        )),
        (Some(_), Some(_), _) => Err(format!(
            "Dependency `{}` on line {} cannot specify both `path` and `git`",
            name, line_no
        )),
        _ => Err(format!(
            "Dependency `{}` on line {} must specify either `path` or `git` + `rev`",
            name, line_no
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::{DependencySpec, Manifest};

    #[test]
    fn round_trip_zero_dep_manifest_parser() {
        let mut m = Manifest::new("hello-kk".to_string());
        m.package.authors = vec!["Gavriel Aela <aela@tuta.com>".to_string()];
        m.package.license = Some("MIT".to_string());
        m.dependencies.insert(
            "local-math".to_string(),
            DependencySpec::Path {
                path: "../local-math".to_string(),
            },
        );
        m.dependencies.insert(
            "pinned-util".to_string(),
            DependencySpec::Git {
                git: "https://example.org/util.git".to_string(),
                rev: "0123456789abcdef0123456789abcdef01234567".to_string(),
            },
        );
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
    fn rejects_floating_or_unpinned_git_dependencies() {
        let missing_rev = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
util = { git = "https://example.org/util.git" }
"#;
        assert!(Manifest::parse(missing_rev).is_err());

        let branch_ref = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
util = { git = "https://example.org/util.git", branch = "main" }
"#;
        let err = Manifest::parse(branch_ref).unwrap_err();
        assert!(err.contains("floating git ref"), "unexpected error: {err}");

        let short_rev = r#"
[package]
name = "demo"
version = "0.1.0"

[dependencies]
util = { git = "https://example.org/util.git", rev = "deadbeef" }
"#;
        let parsed = Manifest::parse(short_rev).unwrap();
        let err = parsed.validate().unwrap_err();
        assert!(err.contains("40-character"), "unexpected error: {err}");
    }

    #[test]
    fn rejects_unescaped_interior_quotes_in_manifest_strings() {
        let bad_double = "[package]\nname = \"a\"b\"\nversion = \"0.1.0\"\n";
        assert!(Manifest::parse(bad_double).is_err());

        let bad_single = "[package]\nname = 'a'b'\nversion = '0.1.0'\n";
        assert!(Manifest::parse(bad_single).is_err());
    }

    #[test]
    fn validates_optional_package_edition() {
        let ok = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2026\"\n";
        let m = Manifest::parse(ok).unwrap();
        assert_eq!(m.package.edition.as_deref(), Some("2026"));
        m.validate().expect("edition 2026 must validate");

        let bad = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2099\"\n";
        let m_bad = Manifest::parse(bad).unwrap();
        assert!(m_bad.validate().is_err());
    }
}
