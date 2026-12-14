use std::{
    env::current_dir,
    ffi::OsStr,
    path::{Component, PathBuf},
};

pub fn package_dir(path: &OsStr) -> PathBuf {
    let pb = PathBuf::from(path);
    if path == "." || pb.file_name().is_none() {
        let base = if pb.is_absolute() {
            pb
        } else {
            current_dir()
                .expect("Can not determine package directory")
                .join(pb)
        };
        let mut normalized = PathBuf::new();
        for comp in base.components() {
            match comp {
                Component::CurDir => {}
                Component::ParentDir => {
                    normalized.pop();
                }
                other => normalized.push(other.as_os_str()),
            }
        }
        normalized
    } else {
        pb
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    pub path: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckOpts {
    pub path: PathBuf,
    /// Emit machine-readable JSON diagnostics to stdout instead of human text
    pub json: bool,
    /// Reject any unhandled top-level algebraic effect at check time
    pub strict_effects: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FmtOpts {
    /// Check formatting without modifying files (exits non-zero if changes are needed)
    pub check: bool,
    pub path: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocOpts {
    pub path: PathBuf,
    /// Optional output Markdown file path (prints to stdout when omitted)
    pub output: Option<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugGrammarOpts {
    pub path: PathBuf,
    pub grammar_expr: String,
    pub start_rule: String,
    pub input: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunOpts {
    pub path: PathBuf,
    /// Run inside a resource-bounded sandbox (step/frame/memory caps, no shell, no user macros)
    pub sandbox: bool,
    /// Explicitly grant `Exec-Shell` (`qx`/`qqx`) and `Exec` subprocess execution
    pub allow_shell: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplOpts {
    /// Run REPL expressions inside a strict sandbox (no shell)
    pub sandbox: bool,
    /// Explicitly grant `Exec-Shell` (`qx`/`qqx`) and `Exec` subprocess execution
    pub allow_shell: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cli {
    /// Creates a new KikkoScript package
    New(Package),
    /// Fetches pinned Git/path dependencies into `.umibudo/deps/` and writes `Umibudo.lock`
    Fetch(Package),
    /// Resolves dependencies and writes deterministic `Umibudo.lock`
    Lock(Package),
    /// Statically type-checks a `.kk` file or package
    Check(CheckOpts),
    /// Formats `.kk` source files in canonical KikkoScript style
    Fmt(FmtOpts),
    /// Extracts `;;;` / `;;;;` doc comments and signatures into Markdown documentation
    Doc(DocOpts),
    /// Runs KikkoScript tests & doctests in a `.kk` file, `.md` doc, or package
    Test(Package),
    /// Runs the specified `.kk` file or package
    Run(RunOpts),
    /// Starts an interactive KikkoScript REPL with condition debugging
    Repl(ReplOpts),
    /// Starts the zero-dependency JSON-RPC 2.0 Language Server Protocol server on stdio
    Lsp,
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
    fetch [PATH]                             Fetches pinned dependencies and updates Umibudo.lock
    lock [PATH]                              Resolves dependencies and writes Umibudo.lock
    check [--json] [--strict-effects] [PATH] Statically type-checks a `.kk` file or package
    fmt [--check] [PATH]                     Formats `.kk` source files in canonical style
    doc [--output FILE] [PATH]               Generates Markdown docs from `;;;`/`;;;;` comments & signatures
    test [PATH]                              Runs tests & doctests (`.kk`, `;;;` docs, `.md`, or package)
    run [--sandbox | --allow-shell] [PATH]   Runs the specified `.kk` file or package (shell off by default)
    repl [--sandbox | --allow-shell]         Starts an interactive REPL with condition debugging
    lsp                                      Starts the Language Server Protocol server on stdio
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
            "fetch" => match parse_package("fetch", rest)? {
                Some(pkg) => Ok(Cli::Fetch(pkg)),
                None => Ok(Cli::Help),
            },
            "lock" => match parse_package("lock", rest)? {
                Some(pkg) => Ok(Cli::Lock(pkg)),
                None => Ok(Cli::Help),
            },
            "test" => match parse_package("test", rest)? {
                Some(pkg) => Ok(Cli::Test(pkg)),
                None => Ok(Cli::Help),
            },
            "run" => parse_run(rest),
            "repl" => parse_repl(rest),
            "lsp" => {
                if rest.iter().any(|a| a == "-h" || a == "--help") {
                    Ok(Cli::Help)
                } else if rest.is_empty() {
                    Ok(Cli::Lsp)
                } else {
                    Err(format!("Unexpected argument `{}` for `kk lsp`", rest[0]))
                }
            }
            "check" => parse_check(rest),
            "fmt" => parse_fmt(rest),
            "doc" => parse_doc(rest),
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
    let mut json = false;
    let mut strict_effects = false;
    let mut path: Option<String> = None;
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--json" => json = true,
            "--strict-effects" => strict_effects = true,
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
    }
    Ok(Cli::Check(CheckOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))),
        json,
        strict_effects,
    }))
}

fn parse_run(args: &[String]) -> Result<Cli, String> {
    let mut sandbox = false;
    let mut allow_shell = false;
    let mut path: Option<String> = None;
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--sandbox" => sandbox = true,
            "--allow-shell" => allow_shell = true,
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk run`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk run`", p));
                }
                path = Some(p.to_string());
            }
        }
    }
    if sandbox && allow_shell {
        return Err("Cannot combine `--sandbox` with `--allow-shell` on `kk run`".to_string());
    }
    Ok(Cli::Run(RunOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))),
        sandbox,
        allow_shell,
    }))
}

fn parse_repl(args: &[String]) -> Result<Cli, String> {
    let mut sandbox = false;
    let mut allow_shell = false;
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--sandbox" => sandbox = true,
            "--allow-shell" => allow_shell = true,
            other => {
                return Err(format!("Unexpected argument `{}` for `kk repl`", other));
            }
        }
    }
    if sandbox && allow_shell {
        return Err("Cannot combine `--sandbox` with `--allow-shell` on `kk repl`".to_string());
    }
    Ok(Cli::Repl(ReplOpts {
        sandbox,
        allow_shell,
    }))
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

fn parse_doc(args: &[String]) -> Result<Cli, String> {
    let mut output: Option<PathBuf> = None;
    let mut path: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "-o" | "--output" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected a file path after `--output` for `kk doc`".to_string());
                };
                output = Some(PathBuf::from(next));
                i += 2;
                continue;
            }
            s if s.starts_with("--output=") => {
                let val = &s["--output=".len()..];
                if val.is_empty() {
                    return Err("Expected a non-empty file path after `--output=`".to_string());
                }
                output = Some(PathBuf::from(val));
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk doc`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk doc`", p));
                }
                path = Some(p.to_string());
            }
        }
        i += 1;
    }
    Ok(Cli::Doc(DocOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))),
        output,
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
        assert_eq!(
            Cli::parse_args(&s(&["repl"])).unwrap(),
            Cli::Repl(ReplOpts {
                sandbox: false,
                allow_shell: false,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["repl", "--sandbox"])).unwrap(),
            Cli::Repl(ReplOpts {
                sandbox: true,
                allow_shell: false,
            })
        );
        assert_eq!(Cli::parse_args(&s(&["lsp"])).unwrap(), Cli::Lsp);
        assert_eq!(Cli::parse_args(&s(&["lsp", "--help"])).unwrap(), Cli::Help);
        assert!(Cli::parse_args(&s(&["lsp", "--unknown"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&["fetch", "pkg"])).unwrap(),
            Cli::Fetch(Package {
                path: PathBuf::from("pkg"),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["lock", "pkg"])).unwrap(),
            Cli::Lock(Package {
                path: PathBuf::from("pkg"),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["run", "--sandbox", "app.kk"])).unwrap(),
            Cli::Run(RunOpts {
                path: PathBuf::from("app.kk"),
                sandbox: true,
                allow_shell: false,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["run", "--allow-shell", "app.kk"])).unwrap(),
            Cli::Run(RunOpts {
                path: PathBuf::from("app.kk"),
                sandbox: false,
                allow_shell: true,
            })
        );
        assert!(Cli::parse_args(&s(&["run", "--sandbox", "--allow-shell", "app.kk"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&["fmt", "--check", "src/main.kk"])).unwrap(),
            Cli::Fmt(FmtOpts {
                check: true,
                path: PathBuf::from("src/main.kk"),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["doc", "--output", "docs/api.md", "src/net.kk"])).unwrap(),
            Cli::Doc(DocOpts {
                path: PathBuf::from("src/net.kk"),
                output: Some(PathBuf::from("docs/api.md")),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["doc", "src/net.kk"])).unwrap(),
            Cli::Doc(DocOpts {
                path: PathBuf::from("src/net.kk"),
                output: None,
            })
        );
        assert!(Cli::parse_args(&s(&["doc", "--output"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&["check", "--json", "--strict-effects", "app.kk"])).unwrap(),
            Cli::Check(CheckOpts {
                path: PathBuf::from("app.kk"),
                json: true,
                strict_effects: true,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["check", "app.kk"])).unwrap(),
            Cli::Check(CheckOpts {
                path: PathBuf::from("app.kk"),
                json: false,
                strict_effects: false,
            })
        );
        assert_eq!(Cli::parse_args(&s(&["new", "--help"])).unwrap(), Cli::Help);
        assert_eq!(Cli::parse_args(&s(&["run", "--help"])).unwrap(), Cli::Help);
        assert_eq!(Cli::parse_args(&s(&["test", "-h"])).unwrap(), Cli::Help);
        assert!(Cli::parse_args(&s(&["bogus"])).is_err());
        assert!(Cli::parse_args(&s(&["check", "--unknown"])).is_err());
    }
}
