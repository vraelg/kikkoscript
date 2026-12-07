use std::{env::current_dir, ffi::OsStr, path::PathBuf};

pub fn package_dir(path: &OsStr) -> PathBuf {
    if path == "." {
        current_dir().expect("Can not determine package directory")
    } else {
        PathBuf::from(path)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    pub path: PathBuf,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeSystem {
    Hm,
    Union,
    Hybrid,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckOpts {
    pub path: PathBuf,
    pub types: TypeSystem,
    /// Reject unannotated top-level / `mod`-exported bindings that infer an
    /// untagged union in `--types=union` mode.
    pub strict_exports: bool,
    /// Emit machine-readable JSON diagnostics to stdout instead of human text
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FmtOpts {
    /// Check formatting without modifying files (exits non-zero if changes are needed)
    pub check: bool,
    pub path: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugGrammarOpts {
    pub path: PathBuf,
    pub grammar_expr: String,
    pub start_rule: String,
    pub input: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cli {
    /// Creates a new KikkoScript package
    New(Package),
    /// Statically type-checks a `.kk` file or package
    Check(CheckOpts),
    /// Formats `.kk` source files in canonical KikkoScript style
    Fmt(FmtOpts),
    /// Runs KikkoScript tests & doctests in a `.kk` file, `.md` doc, or package
    Test(Package),
    /// Runs the specified `.kk` file or package
    Run(Package),
    /// Starts an interactive KikkoScript REPL with condition debugging
    Repl,
    /// Steps interactively through a Raku-style record grammar against input text
    DebugGrammar(DebugGrammarOpts),
    /// Prints CLI help text
    Help,
    /// Prints CLI version string
    Version,
}

pub const HELP_TEXT: &str = "\
kk — The KikkoScript CLI & Umibudo package tool

USAGE:
    kk <SUBCOMMAND> [OPTIONS] [PATH]

SUBCOMMANDS:
    new [PATH]                               Creates a new KikkoScript package
    check [--types=hm|union|hybrid] [--strict-exports] [--json] [PATH]
                                             Statically type-checks a `.kk` file or package
    fmt [--check] [PATH]                     Formats `.kk` source files in canonical style
    test [PATH]                              Runs tests & doctests (`.kk`, `##` docs, `.md`, or package)
    run [PATH]                               Runs the specified `.kk` file or package
    repl                                     Starts an interactive REPL with condition debugging
    debug-grammar FILE GRAMMAR RULE INPUT    Steps through a record grammar in a color TUI

FLAGS:
    -h, --help                       Prints help information
    -V, --version                    Prints version information";

impl Cli {
    /// Parses CLI arguments from `std::env::args()` using a zero-dependency
    /// hand-rolled parser.
    pub fn from_env() -> Result<Cli, String> {
        let args: Vec<String> = std::env::args().skip(1).collect();
        Cli::parse_args(&args)
    }

    pub fn parse_args(args: &[String]) -> Result<Cli, String> {
        let Some(cmd) = args.first().map(String::as_str) else {
            return Ok(Cli::Help);
        };
        let rest = &args[1..];
        match cmd {
            "-h" | "--help" | "help" => Ok(Cli::Help),
            "-V" | "--version" => Ok(Cli::Version),
            "new" => match parse_package("new", rest)? {
                Some(pkg) => Ok(Cli::New(pkg)),
                None => Ok(Cli::Help),
            },
            "test" => match parse_package("test", rest)? {
                Some(pkg) => Ok(Cli::Test(pkg)),
                None => Ok(Cli::Help),
            },
            "run" => match parse_package("run", rest)? {
                Some(pkg) => Ok(Cli::Run(pkg)),
                None => Ok(Cli::Help),
            },
            "repl" => {
                if rest.iter().any(|a| a == "-h" || a == "--help") {
                    return Ok(Cli::Help);
                }
                if let Some(extra) = rest.first() {
                    return Err(format!("Unexpected argument `{}` for `kk repl`", extra));
                }
                Ok(Cli::Repl)
            }
            "check" => parse_check(rest),
            "fmt" => parse_fmt(rest),
            "debug-grammar" => {
                if rest.iter().any(|a| a == "-h" || a == "--help") {
                    return Ok(Cli::Help);
                }
                if rest.len() != 4 {
                    return Err(
                        "Usage: `kk debug-grammar <file.kk> <grammar-expr> <start-rule> <input>`"
                            .to_string(),
                    );
                }
                Ok(Cli::DebugGrammar(DebugGrammarOpts {
                    path: PathBuf::from(&rest[0]),
                    grammar_expr: rest[1].clone(),
                    start_rule: rest[2].clone(),
                    input: rest[3].clone(),
                }))
            }
            other => Err(format!(
                "Unknown subcommand `{}` (run `kk --help` for usage)",
                other
            )),
        }
    }
}

fn parse_package(cmd: &str, args: &[String]) -> Result<Option<Package>, String> {
    let mut path: Option<String> = None;
    for arg in args {
        if arg == "-h" || arg == "--help" {
            return Ok(None);
        }
        if arg.starts_with('-') {
            return Err(format!("Unknown flag `{}` for `kk {}`", arg, cmd));
        }
        if path.is_some() {
            return Err(format!(
                "Unexpected extra positional argument `{}` for `kk {}`",
                arg, cmd
            ));
        }
        path = Some(arg.clone());
    }
    let resolved = package_dir(OsStr::new(path.as_deref().unwrap_or(".")));
    Ok(Some(Package { path: resolved }))
}

fn parse_check(args: &[String]) -> Result<Cli, String> {
    let mut types = TypeSystem::Hm;
    let mut strict_exports = false;
    let mut json = false;
    let mut path: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => return Ok(Cli::Help),
            "--json" => json = true,
            "--strict-exports" => strict_exports = true,
            "--types" => {
                i += 1;
                let val = args.get(i).ok_or_else(|| {
                    "Expected `hm`, `union`, or `hybrid` after `--types`".to_string()
                })?;
                types = parse_type_system(val)?;
            }
            s if s.starts_with("--types=") => {
                types = parse_type_system(&s["--types=".len()..])?;
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk check`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk check`", p));
                }
                path = Some(p.to_string());
            }
        }
        i += 1;
    }
    Ok(Cli::Check(CheckOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))),
        types,
        strict_exports,
        json,
    }))
}

fn parse_type_system(val: &str) -> Result<TypeSystem, String> {
    match val {
        "hm" => Ok(TypeSystem::Hm),
        "union" | "simplesub" | "simple-sub" => Ok(TypeSystem::Union),
        "hybrid" | "dotty" => Ok(TypeSystem::Hybrid),
        other => Err(format!(
            "Invalid `--types` value `{}` (expected `hm`, `union`, or `hybrid`)",
            other
        )),
    }
}

fn parse_fmt(args: &[String]) -> Result<Cli, String> {
    let mut check = false;
    let mut path: Option<String> = None;
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--check" => check = true,
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk fmt`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk fmt`", p));
                }
                path = Some(p.to_string());
            }
        }
    }
    Ok(Cli::Fmt(FmtOpts {
        check,
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(items: &[&str]) -> Vec<String> {
        items.iter().map(|x| (*x).to_string()).collect()
    }

    #[test]
    fn parses_subcommands_and_flags() {
        assert_eq!(Cli::parse_args(&s(&[])).unwrap(), Cli::Help);
        assert_eq!(Cli::parse_args(&s(&["--version"])).unwrap(), Cli::Version);
        assert_eq!(Cli::parse_args(&s(&["repl"])).unwrap(), Cli::Repl);
        assert_eq!(
            Cli::parse_args(&s(&["fmt", "--check", "src/main.kk"])).unwrap(),
            Cli::Fmt(FmtOpts {
                check: true,
                path: PathBuf::from("src/main.kk"),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["check", "--types=union", "--strict-exports", "--json", "app.kk"]))
                .unwrap(),
            Cli::Check(CheckOpts {
                path: PathBuf::from("app.kk"),
                types: TypeSystem::Union,
                strict_exports: true,
                json: true,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["check", "--types", "hybrid", "app.kk"])).unwrap(),
            Cli::Check(CheckOpts {
                path: PathBuf::from("app.kk"),
                types: TypeSystem::Hybrid,
                strict_exports: false,
                json: false,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["check", "--types", "hm", "app.kk"])).unwrap(),
            Cli::Check(CheckOpts {
                path: PathBuf::from("app.kk"),
                types: TypeSystem::Hm,
                strict_exports: false,
                json: false,
            })
        );
        assert_eq!(Cli::parse_args(&s(&["new", "--help"])).unwrap(), Cli::Help);
        assert_eq!(Cli::parse_args(&s(&["run", "--help"])).unwrap(), Cli::Help);
        assert_eq!(Cli::parse_args(&s(&["test", "-h"])).unwrap(), Cli::Help);
        assert!(Cli::parse_args(&s(&["bogus"])).is_err());
        assert!(Cli::parse_args(&s(&["check", "--types=nope"])).is_err());
    }
}
