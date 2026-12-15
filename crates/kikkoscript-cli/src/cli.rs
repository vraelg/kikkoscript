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
pub struct NewOpts {
    pub path: PathBuf,
    /// Scaffold a library package (`src/lib.kk` with `@pub`) instead of `src/main.kk`
    pub lib: bool,
    /// Override the generated `[package].name` in `Umibudo.toml`
    pub name: Option<String>,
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
    pub input: Option<String>,
    pub input_file: Option<PathBuf>,
    pub why: bool,
    pub profile: bool,
    pub trace: bool,
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunOpts {
    pub path: PathBuf,
    /// Run inside a resource-bounded sandbox (step/frame/memory caps, no shell, no user macros)
    pub sandbox: bool,
    /// Explicitly grant `Exec-Shell` (`qx`/`qqx`), `Exec`, and `Exec-Proc` subprocess execution
    pub allow_shell: bool,
    /// Refuse to execute when running as UID 0 or EUID 0
    pub forbid_root: bool,
    /// Explicitly forbid `Exec-Shell` (`qx`/`qqx`) even when other capabilities are granted
    pub forbid_shell: bool,
    /// Explicitly forbid TCP network effects and offline-lock package dependency resolution
    pub forbid_net: bool,
    /// Allowlisted executables for shell-free `Exec-Proc` / `Exec` (leaves `Exec-Shell` forbidden)
    pub allow_exec: Vec<String>,
    /// Jailed read-only directory capabilities (`--ro-dir [NAME=]PATH`)
    pub ro_dirs: Vec<(Option<String>, PathBuf)>,
    /// Jailed read-write directory capabilities (`--rw-dir [NAME=]PATH`)
    pub rw_dirs: Vec<(Option<String>, PathBuf)>,
    /// Explicitly grant OS CSPRNG (`Csprng-Bytes`)
    pub allow_csprng: bool,
    /// Explicitly grant fork-free `Os-Uid` / `Os-Umask` inspection
    pub allow_uid: bool,
    /// Explicitly grant atomic `0o700` `Fs-Mktemp-Dir` strictly confined under this base directory
    pub allow_mktemp: Option<PathBuf>,
}

impl Default for RunOpts {
    fn default() -> Self {
        RunOpts {
            path: PathBuf::from("."),
            sandbox: false,
            allow_shell: false,
            forbid_root: false,
            forbid_shell: false,
            forbid_net: false,
            allow_exec: Vec::new(),
            ro_dirs: Vec::new(),
            rw_dirs: Vec::new(),
            allow_csprng: false,
            allow_uid: false,
            allow_mktemp: None,
        }
    }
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
    New(NewOpts),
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
    new [--lib] [--name NAME] [PATH]         Creates a new KikkoScript package
    fetch [PATH]                             Fetches pinned dependencies and updates Umibudo.lock
    lock [PATH]                              Resolves dependencies and writes Umibudo.lock
    check [--json] [--strict-effects] [PATH] Statically type-checks a `.kk` file or package
    fmt [--check] [PATH]                     Formats `.kk` source files in canonical style
    doc [--output FILE] [PATH]               Generates Markdown docs from `;;;`/`;;;;` comments & signatures
    test [PATH]                              Runs tests & doctests (`.kk`, `;;;` docs, `.md`, or package)
    run [RUN-OPTIONS] [PATH]                 Runs the specified `.kk` file or package (shell off by default)
    repl [--sandbox | --allow-shell]         Starts an interactive REPL with condition debugging
    lsp                                      Starts the Language Server Protocol server on stdio
    debug-grammar [OPTS] FILE GRAMMAR RULE [INPUT]
                                             Debugs a grammar (--input-file, --why, --profile, --trace, --json)

RUN OPTIONS (`kk run`):
    --sandbox                        Bounded steps/memory, no shell, no user macros
    --allow-shell                    Grant `Exec-Shell` (`qx`/`qqx`), `Exec`, and `Exec-Proc`
    --forbid-root                    Refuse execution when real or effective UID is 0
    --forbid-shell                   Explicitly forbid `Exec-Shell` (`qx`/`qqx`)
    --forbid-net                     Explicitly forbid TCP network effects and git fetches
    --allow-exec PROG[,PROG...]      Allowlist executables for shell-free `Exec-Proc` / `Exec`
    --ro-dir [NAME=]PATH             Bind jailed read-only `Dir-Cap` (default name: `ro-dir`)
    --rw-dir [NAME=]PATH             Bind jailed read-write `Dir-Cap` (default name: `rw-dir`)
    --allow-csprng                   Grant OS CSPRNG (`Csprng-Bytes`)
    --allow-uid                      Grant fork-free `Os-Uid` and `Os-Umask`
    --allow-mktemp DIR               Grant atomic `0o700` `Fs-Mktemp-Dir` under `DIR`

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
            "new" => parse_new(rest),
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
            "debug-grammar" => parse_debug_grammar(rest),
            other => Err(format!(
                "Unknown subcommand `{}` (run `kk --help` for usage)",
                other
            )),
        }
    }
}

fn parse_debug_grammar(args: &[String]) -> Result<Cli, String> {
    let mut input_file: Option<PathBuf> = None;
    let mut why = false;
    let mut profile = false;
    let mut trace = false;
    let mut json = false;
    let mut positionals: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => return Ok(Cli::Help),
            "--why" => why = true,
            "--profile" => profile = true,
            "--trace" => trace = true,
            "--json" => json = true,
            "--input-file" => {
                i += 1;
                let Some(p) = args.get(i) else {
                    return Err("`--input-file` requires a file path (or `-` for stdin)".to_string());
                };
                input_file = Some(PathBuf::from(p));
            }
            s if s.starts_with("--input-file=") => {
                let p = &s["--input-file=".len()..];
                if p.is_empty() {
                    return Err("`--input-file=` requires a non-empty path (or `-` for stdin)".to_string());
                }
                input_file = Some(PathBuf::from(p));
            }
            "--" => {
                positionals.extend(args[i + 1..].iter().cloned());
                break;
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk debug-grammar`", s));
            }
            _ => positionals.push(args[i].clone()),
        }
        i += 1;
    }

    if positionals.len() < 3 || positionals.len() > 4 {
        return Err(
            "Usage: `kk debug-grammar [--input-file PATH|-] [--why] [--profile] [--trace] [--json] <file.kk> <grammar-expr> <start-rule> [input]`"
                .to_string(),
        );
    }
    if positionals.len() == 4 && input_file.is_some() {
        return Err(
            "Provide either positional `<input>` or `--input-file <path>`, not both".to_string(),
        );
    }
    if positionals.len() == 3 && input_file.is_none() {
        return Err(
            "Missing `<input>` (pass positional input string or `--input-file <path>` / `--input-file -`)"
                .to_string(),
        );
    }
    Ok(Cli::DebugGrammar(DebugGrammarOpts {
        path: PathBuf::from(&positionals[0]),
        grammar_expr: positionals[1].clone(),
        start_rule: positionals[2].clone(),
        input: positionals.get(3).cloned(),
        input_file,
        why,
        profile,
        trace,
        json,
    }))
}

fn parse_new(args: &[String]) -> Result<Cli, String> {
    let mut lib = false;
    let mut name: Option<String> = None;
    let mut path: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--lib" => lib = true,
            "--name" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected a package name after `--name` for `kk new`".to_string());
                };
                if next.trim().is_empty() {
                    return Err("Package name for `--name` cannot be empty".to_string());
                }
                name = Some(next.clone());
                i += 2;
                continue;
            }
            s if s.starts_with("--name=") => {
                let val = &s["--name=".len()..];
                if val.trim().is_empty() {
                    return Err("Package name for `--name=` cannot be empty".to_string());
                }
                name = Some(val.to_string());
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk new`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk new`", p));
                }
                path = Some(p.to_string());
            }
        }
        i += 1;
    }
    Ok(Cli::New(NewOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))),
        lib,
        name,
    }))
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

fn is_valid_kk_binding_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    if !first.is_ascii_lowercase() {
        return false;
    }
    bytes.all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
}

fn parse_named_dir(flag: &str, raw: &str) -> Result<(Option<String>, PathBuf), String> {
    if raw.is_empty() {
        return Err(format!("Expected a directory path for `{}`", flag));
    }
    if raw.bytes().any(|b| b == 0) {
        return Err(format!("Path for `{}` contains NUL byte", flag));
    }
    // Treat `NAME=PATH` as a named capability binding whenever `=` precedes any path separator.
    if let Some(eq_idx) = raw.find('=') {
        let prefix = &raw[..eq_idx];
        let rest = &raw[eq_idx + 1..];
        if !prefix.contains('/') && !prefix.contains('\\') {
            if !is_valid_kk_binding_name(prefix) {
                return Err(format!(
                    "Invalid capability binding name `{}` in `{} {}` (expected lowercase kebab-case identifier `[a-z][a-z0-9-]*`)",
                    prefix, flag, raw
                ));
            }
            if rest.is_empty() {
                return Err(format!(
                    "Expected a non-empty path after `{}='` in `{}`",
                    prefix, flag
                ));
            }
            return Ok((Some(prefix.to_string()), PathBuf::from(rest)));
        }
    }
    Ok((None, PathBuf::from(raw)))
}

fn push_allow_exec(dst: &mut Vec<String>, raw: &str) -> Result<(), String> {
    if raw.is_empty() {
        return Err("Expected at least one executable name for `--allow-exec`".to_string());
    }
    if raw.bytes().any(|b| b == 0) {
        return Err("Executable entry in `--allow-exec` contains NUL byte".to_string());
    }
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            return Err("Empty executable entry in `--allow-exec`".to_string());
        }
        dst.push(trimmed.to_string());
    }
    Ok(())
}

fn parse_run(args: &[String]) -> Result<Cli, String> {
    let mut opts = RunOpts::default();
    let mut path: Option<String> = None;
    let mut end_of_flags = false;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if end_of_flags {
            if arg.bytes().any(|b| b == 0) {
                return Err("Script path for `kk run` contains NUL byte".to_string());
            }
            if path.is_some() {
                return Err(format!("Unexpected extra argument `{}` for `kk run`", arg));
            }
            path = Some(arg.to_string());
            i += 1;
            continue;
        }
        match arg {
            "--" => {
                end_of_flags = true;
            }
            "-h" | "--help" => return Ok(Cli::Help),
            "--sandbox" => opts.sandbox = true,
            "--allow-shell" => opts.allow_shell = true,
            "--forbid-root" => opts.forbid_root = true,
            "--forbid-shell" => opts.forbid_shell = true,
            "--forbid-net" => opts.forbid_net = true,
            "--allow-csprng" => opts.allow_csprng = true,
            "--allow-uid" => opts.allow_uid = true,
            "--allow-exec" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected executable name(s) after `--allow-exec`".to_string());
                };
                push_allow_exec(&mut opts.allow_exec, next)?;
                i += 2;
                continue;
            }
            s if s.starts_with("--allow-exec=") => {
                push_allow_exec(&mut opts.allow_exec, &s["--allow-exec=".len()..])?;
            }
            "--ro-dir" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected `[NAME=]PATH` after `--ro-dir`".to_string());
                };
                opts.ro_dirs.push(parse_named_dir("--ro-dir", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--ro-dir=") => {
                opts.ro_dirs
                    .push(parse_named_dir("--ro-dir", &s["--ro-dir=".len()..])?);
            }
            "--rw-dir" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected `[NAME=]PATH` after `--rw-dir`".to_string());
                };
                opts.rw_dirs.push(parse_named_dir("--rw-dir", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--rw-dir=") => {
                opts.rw_dirs
                    .push(parse_named_dir("--rw-dir", &s["--rw-dir=".len()..])?);
            }
            "--allow-mktemp" => {
                if opts.allow_mktemp.is_some() {
                    return Err("Duplicate `--allow-mktemp` flag on `kk run`".to_string());
                }
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected a base directory path after `--allow-mktemp`".to_string());
                };
                if next.is_empty() || next.bytes().any(|b| b == 0) {
                    return Err(
                        "Expected a valid non-empty base directory path after `--allow-mktemp`"
                            .to_string(),
                    );
                }
                opts.allow_mktemp = Some(PathBuf::from(next));
                i += 2;
                continue;
            }
            s if s.starts_with("--allow-mktemp=") => {
                if opts.allow_mktemp.is_some() {
                    return Err("Duplicate `--allow-mktemp` flag on `kk run`".to_string());
                }
                let val = &s["--allow-mktemp=".len()..];
                if val.is_empty() || val.bytes().any(|b| b == 0) {
                    return Err(
                        "Expected a valid non-empty base directory path after `--allow-mktemp=`"
                            .to_string(),
                    );
                }
                opts.allow_mktemp = Some(PathBuf::from(val));
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk run`", s));
            }
            p => {
                if p.bytes().any(|b| b == 0) {
                    return Err("Script path for `kk run` contains NUL byte".to_string());
                }
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk run`", p));
                }
                path = Some(p.to_string());
            }
        }
        i += 1;
    }
    if opts.sandbox && opts.allow_shell {
        return Err("Cannot combine `--sandbox` with `--allow-shell` on `kk run`".to_string());
    }
    if opts.forbid_shell && opts.allow_shell {
        return Err("Cannot combine `--forbid-shell` with `--allow-shell` on `kk run`".to_string());
    }
    if opts.allow_shell && !opts.allow_exec.is_empty() {
        return Err("Cannot combine `--allow-shell` with `--allow-exec` on `kk run`".to_string());
    }
    opts.path = package_dir(OsStr::new(path.as_deref().unwrap_or(".")));
    Ok(Cli::Run(opts))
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
                ..RunOpts::default()
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["run", "--allow-shell", "app.kk"])).unwrap(),
            Cli::Run(RunOpts {
                path: PathBuf::from("app.kk"),
                allow_shell: true,
                ..RunOpts::default()
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&[
                "run",
                "--forbid-root",
                "--forbid-net",
                "--forbid-shell",
                "--allow-exec=git,nix",
                "--allow-exec",
                "sops",
                "--ro-dir",
                "repo=.",
                "--rw-dir=/tmp/out",
                "--allow-csprng",
                "--allow-uid",
                "--allow-mktemp=/tmp",
                "plan.kk"
            ]))
            .unwrap(),
            Cli::Run(RunOpts {
                path: PathBuf::from("plan.kk"),
                sandbox: false,
                allow_shell: false,
                forbid_root: true,
                forbid_shell: true,
                forbid_net: true,
                allow_exec: vec!["git".to_string(), "nix".to_string(), "sops".to_string()],
                ro_dirs: vec![(Some("repo".to_string()), PathBuf::from("."))],
                rw_dirs: vec![(None, PathBuf::from("/tmp/out"))],
                allow_csprng: true,
                allow_uid: true,
                allow_mktemp: Some(PathBuf::from("/tmp")),
            })
        );
        assert!(Cli::parse_args(&s(&["run", "--sandbox", "--allow-shell", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--forbid-shell", "--allow-shell", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--allow-shell", "--allow-exec=git", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--ro-dir", "BAD=/tmp", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--allow-exec=", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--allow-exec=git,", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--allow-mktemp"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--allow-mktemp=/tmp", "--allow-mktemp=/var/tmp", "app.kk"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&["run", "--", "--allow-shell.kk"])).unwrap(),
            Cli::Run(RunOpts {
                path: PathBuf::from("--allow-shell.kk"),
                allow_shell: false,
                ..RunOpts::default()
            })
        );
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
        assert_eq!(
            Cli::parse_args(&s(&["new", "--lib", "--name", "my-lib", "dir"])).unwrap(),
            Cli::New(NewOpts {
                path: PathBuf::from("dir"),
                lib: true,
                name: Some("my-lib".to_string()),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["new", "--name=custom", "dir"])).unwrap(),
            Cli::New(NewOpts {
                path: PathBuf::from("dir"),
                lib: false,
                name: Some("custom".to_string()),
            })
        );
        assert!(Cli::parse_args(&s(&["new", "--name"])).is_err());
        assert_eq!(Cli::parse_args(&s(&["run", "--help"])).unwrap(), Cli::Help);
        assert_eq!(Cli::parse_args(&s(&["test", "-h"])).unwrap(), Cli::Help);
        assert!(Cli::parse_args(&s(&["bogus"])).is_err());
        assert!(Cli::parse_args(&s(&["check", "--unknown"])).is_err());
    }
}
