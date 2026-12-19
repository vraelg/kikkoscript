use std::{
    env::current_dir,
    ffi::OsStr,
    path::{Component, PathBuf},
};

pub fn package_dir(path: &OsStr) -> Result<PathBuf, crate::error::CliError> {
    let pb = PathBuf::from(path);
    if path == "." || pb.file_name().is_none() {
        let base = if pb.is_absolute() {
            pb
        } else {
            current_dir()
                .map_err(|err| {
                    crate::error::CliError::io("Cannot determine current working directory", err)
                })?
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
        Ok(normalized)
    } else {
        Ok(pb)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FetchOpts {
    pub path: PathBuf,
    pub locked: bool,
    pub offline: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockOpts {
    pub path: PathBuf,
    pub offline: bool,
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
pub struct InitOpts {
    pub path: PathBuf,
    /// Scaffold a library package (`src/lib.kk` with `@pub`) instead of `src/main.kk`
    pub lib: bool,
    /// Override the generated `[package].name` in `Umibudo.toml`
    pub name: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AddOpts {
    pub dep_name: String,
    pub dep_path: Option<String>,
    pub git: Option<String>,
    pub rev: Option<String>,
    pub git_ref: Option<String>,
    pub dev: bool,
    pub package: Option<String>,
    pub offline: bool,
    pub path: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpdateOpts {
    pub dep: Option<String>,
    pub git_ref: Option<String>,
    pub package: Option<String>,
    pub offline: bool,
    pub path: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TreeOpts {
    pub path: PathBuf,
    pub package: Option<String>,
    pub dev: bool,
    pub locked: bool,
    pub offline: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CleanOpts {
    pub path: PathBuf,
    pub deps: bool,
    pub all: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestOpts {
    pub path: PathBuf,
    pub package: Option<String>,
    pub filter: Option<String>,
    pub locked: bool,
    pub offline: bool,
}

impl Default for TestOpts {
    fn default() -> Self {
        Self {
            path: PathBuf::from("."),
            package: None,
            filter: None,
            locked: false,
            offline: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckOpts {
    pub path: PathBuf,
    /// Emit machine-readable JSON diagnostics to stdout instead of human text
    pub json: bool,
    /// Reject any unhandled top-level algebraic effect at check time
    pub strict_effects: bool,
    /// Select a specific workspace member (`-p <pkg>`)
    pub package: Option<String>,
    /// Also type-check `tests/**/*.kk`, `examples/**/*.kk`, and `[dev-dependencies]`
    pub tests: bool,
    /// Require an up-to-date `Umibudo.lock`
    pub locked: bool,
    /// Forbid network git fetches
    pub offline: bool,
}

impl Default for CheckOpts {
    fn default() -> Self {
        Self {
            path: PathBuf::from("."),
            json: false,
            strict_effects: false,
            package: None,
            tests: false,
            locked: false,
            offline: false,
        }
    }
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
    /// Optional workspace member package (`-p <pkg>`)
    pub package: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildMode {
    /// Standalone self-executing binary embedding verified `.kkb` bytecode
    Standalone,
    /// Standalone verified `.kkb` bytecode file
    Bytecode,
    /// Self-contained Rust source file embedding verified `.kkb` bytecode
    EmitRust,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildProfile {
    /// Pure/sandboxed standalone binary (no shell, no clock, no env, no net, bounded steps)
    Pure,
    /// Default least-privilege CLI binary (stdio/args/exit/clock/os-info; NO shell, NO ambient env, NO net)
    Cli,
    /// Automation script profile (`cli` + `mktemp`, still requires explicit `--allow-exec` or `--allow-shell`)
    Script,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildOpts {
    pub path: PathBuf,
    pub output: Option<PathBuf>,
    pub mode: BuildMode,
    pub no_typecheck: bool,
    pub package: Option<String>,
    pub bin: Option<String>,
    pub example: Option<String>,
    pub locked: bool,
    pub offline: bool,
    pub profile: Option<BuildProfile>,
    pub allow_exec: Vec<String>,
    pub allow_env: Vec<String>,
    pub allow_tcp: Vec<(String, u16)>,
    pub allow_clock: Option<bool>,
    pub allow_mktemp: Option<bool>,
    pub allow_shell: bool,
    pub trust_manifest_caps: bool,
    pub step_budget: Option<usize>,
    pub memory_budget: Option<usize>,
}

impl Default for BuildOpts {
    fn default() -> Self {
        Self {
            path: PathBuf::from("."),
            output: None,
            mode: BuildMode::Standalone,
            no_typecheck: false,
            package: None,
            bin: None,
            example: None,
            locked: false,
            offline: false,
            profile: None,
            allow_exec: Vec::new(),
            allow_env: Vec::new(),
            allow_tcp: Vec::new(),
            allow_clock: None,
            allow_mktemp: None,
            allow_shell: false,
            trust_manifest_caps: false,
            step_budget: None,
            memory_budget: None,
        }
    }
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
    pub breaks: Vec<String>,
    pub break_fail: bool,
    pub ignores: Vec<String>,
    pub max_steps: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunOpts {
    pub path: PathBuf,
    /// Select a specific workspace member (`-p <pkg>`)
    pub package: Option<String>,
    /// Select a specific binary target (`--bin <name>`)
    pub bin: Option<String>,
    /// Select a specific example target (`--example <name>`)
    pub example: Option<String>,
    /// Require an up-to-date `Umibudo.lock`
    pub locked: bool,
    /// Forbid network git fetches during package resolution
    pub offline: bool,
    /// Run inside a resource-bounded sandbox (step/frame/memory caps, no shell, no user macros)
    pub sandbox: bool,
    /// Explicitly grant `Exec-Shell`, `Exec`, `Exec-Proc`, and `Exec-Interactive`
    pub allow_shell: bool,
    /// Refuse to execute when running as UID 0 or EUID 0
    pub forbid_root: bool,
    /// Explicitly forbid `Exec-Shell` even when other capabilities are granted
    pub forbid_shell: bool,
    /// Explicitly forbid TCP network effects and offline-lock package dependency resolution
    pub forbid_net: bool,
    /// Allowlisted executables for shell-free `Exec-Proc` / `Exec` (leaves `Exec-Shell` and `Exec-Interactive` forbidden)
    pub allow_exec: Vec<String>,
    /// Allowlisted executables for interactive stdio-inheriting `Exec-Interactive`
    pub allow_exec_interactive: Vec<String>,
    /// Allowlisted guest environment variable keys permitted in `Exec-Proc` / `Exec-Interactive` `env` maps
    pub allow_exec_env: Vec<String>,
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
    /// Allowlisted environment variable names exposed via `Read-Env` (`--allow-env KEY[,KEY...]`)
    pub allow_env: Vec<String>,
    /// Explicitly grant wall-clock, monotonic clock, and bounded sleep (`Clock-Now`, `Clock-Monotonic`, `Clock-Sleep`)
    pub allow_clock: bool,
    /// Allowlisted outbound TCP `(host, port)` endpoints (`--allow-tcp HOST:PORT[,...]`)
    pub allow_tcp: Vec<(String, u16)>,
    /// Explicitly grant bounded stdin reading (`Read-Line`, `Read-Stdin`, `Read-Stdin-Bytes`)
    pub allow_stdin: bool,
    /// Explicitly grant POSIX terminal / TUI driver (`Term-*`)
    pub allow_term: bool,
    /// Explicitly grant process ID inspection (`Os-Pid`)
    pub allow_pid: bool,
    /// Explicitly grant current working directory lookup (`Os-Cwd`)
    pub allow_cwd: bool,
    /// Explicitly grant `PATH` executable lookup (`Os-Which`)
    pub allow_which: bool,
    /// Explicitly grant multi-core pure data parallelism (`Par-Map` / `std.par`)
    pub allow_par: bool,
    /// Optional worker thread cap for `std.par` (`--max-par-threads N`)
    pub max_par_threads: Option<usize>,
    /// Optional VM instruction step budget override (`--step-budget N`)
    pub step_budget: Option<usize>,
    /// Optional VM cumulative heap memory budget override in bytes (`--memory-budget N`)
    pub memory_budget: Option<usize>,
    /// Optional VM call-stack frame limit override (`--max-frames N`)
    pub max_frames: Option<usize>,
    /// Script arguments passed after `--` (exposed to scripts via `Os-Args` / `std.os.args` / `std.cli`)
    pub script_args: Vec<String>,
}

impl Default for RunOpts {
    fn default() -> Self {
        RunOpts {
            path: PathBuf::from("."),
            package: None,
            bin: None,
            example: None,
            locked: false,
            offline: false,
            sandbox: false,
            allow_shell: false,
            forbid_root: false,
            forbid_shell: false,
            forbid_net: false,
            allow_exec: Vec::new(),
            allow_exec_interactive: Vec::new(),
            allow_exec_env: Vec::new(),
            ro_dirs: Vec::new(),
            rw_dirs: Vec::new(),
            allow_csprng: false,
            allow_uid: false,
            allow_mktemp: None,
            allow_env: Vec::new(),
            allow_clock: false,
            allow_tcp: Vec::new(),
            allow_stdin: false,
            allow_term: false,
            allow_pid: false,
            allow_cwd: false,
            allow_which: false,
            allow_par: false,
            max_par_threads: None,
            step_budget: None,
            memory_budget: None,
            max_frames: None,
            script_args: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplOpts {
    /// Run REPL expressions inside a strict sandbox (no shell)
    pub sandbox: bool,
    /// Explicitly grant `Exec-Shell`, `Exec`, `Exec-Proc`, and `Exec-Interactive` subprocess execution
    pub allow_shell: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cli {
    /// Creates a new KikkoScript package
    New(NewOpts),
    /// Initializes an existing directory as a KikkoScript package
    Init(InitOpts),
    /// Adds a local path or commit-pinned git dependency to `Umibudo.toml`
    Add(AddOpts),
    /// Advances pinned git dependencies to fresh 40-hex SHAs and updates `Umibudo.lock`
    Update(UpdateOpts),
    /// Displays the deterministic dependency tree
    Tree(TreeOpts),
    /// Removes `.umibudo/cache/` (and optionally `.umibudo/deps/`)
    Clean(CleanOpts),
    /// Fetches pinned Git/path dependencies into `.umibudo/deps/` and writes `Umibudo.lock`
    Fetch(FetchOpts),
    /// Resolves dependencies and writes deterministic `Umibudo.lock`
    Lock(LockOpts),
    /// Statically type-checks a `.kk` file, package, or workspace
    Check(CheckOpts),
    /// Formats `.kk` and `.ii` files in canonical style
    Fmt(FmtOpts),
    /// Extracts `;;;` / `;;;;` doc comments and signatures into Markdown documentation
    Doc(DocOpts),
    /// Runs KikkoScript tests & doctests in a `.kk` file, `.md` doc, package, or workspace
    Test(TestOpts),
    /// Runs the specified `.kk` file, `.kkb` bytecode, package, or workspace target
    Run(RunOpts),
    /// Builds a verified `.kkb` bytecode artifact, standalone binary, or Rust wrapper
    Build(BuildOpts),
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
    init [--lib] [--name NAME] [PATH]        Initializes an existing directory as a package
    add NAME (--path DIR | --git URL [--rev SHA | --ref REF]) [--dev] [-p PKG] [--offline] [PATH]
                                             Adds a local or commit-pinned git dependency
    update [DEP] [--ref REF] [-p PKG] [PATH] Resolves git refs to pinned 40-hex SHAs & refreshes Umibudo.lock
    tree [-p PKG] [--dev] [--locked] [--offline] [PATH]
                                             Prints the resolved dependency tree
    clean [--deps | --all] [PATH]            Removes `.umibudo/cache/` (and optionally `.umibudo/deps/`)
    fetch [--locked] [--offline] [PATH]      Fetches pinned dependencies and verifies/writes Umibudo.lock
    lock [--offline] [PATH]                  Resolves workspace dependencies and writes Umibudo.lock
    check [-p PKG] [--tests] [--json] [--strict-effects] [--locked] [--offline] [PATH]
                                             Statically type-checks a `.kk` file, package, or workspace
    fmt [--check] [PATH]                     Formats `.kk` and `.ii` files in canonical style
    doc [-p PKG] [--output FILE] [PATH]      Generates Markdown docs from `;;;`/`;;;;` comments & signatures
    test [-p PKG] [--filter PAT] [--locked] [--offline] [PATH] [FILTER]
                                             Runs tests & doctests (with `[dev-dependencies]` isolated)
    run [RUN-OPTIONS] [PATH] [-- ARGS...]    Runs a `.kk` file, `.kkb` bytecode, or package target (`--bin`/`--example`)
    build [BUILD-OPTIONS] [PATH]             Builds a least-privilege standalone binary (`--profile`, `-o`, `--bytecode`, `--emit-rust`)
    repl [--sandbox | --allow-shell]         Starts an interactive REPL with condition debugging
    lsp                                      Starts the Language Server Protocol server on stdio
    debug-grammar [OPTS] FILE GRAMMAR RULE [INPUT]
                                             Debugs a grammar (--input-file, --why, --profile, --trace, --json, --break, --break-fail, --ignore, --max-steps)

TARGET & WORKSPACE OPTIONS (`run`, `build`, `check`, `test`, `tree`, `add`, `update`, `doc`):
    -p, --package PKG                Select a workspace member package
    --bin NAME                       Select binary target (`src/bin/<name>.kk`, `src/bin/<name>/main.kk`, `[[bin]]`)
    --example NAME                   Select example target (`examples/<name>.kk`, `examples/<name>/main.kk`)
    --locked                         Require an existing, up-to-date `Umibudo.lock`
    --offline                        Forbid network git fetches (use `.umibudo/deps/` cache only)

BUILD PROFILE OPTIONS (`kk build`):
    --profile pure|sandbox|cli|script
                                     Select standalone runtime capability profile (default: `cli`, no ambient shell)
    --allow-exec PROG[,PROG...]      Allowlist shell-free executables for built binary
    --allow-env KEY[,KEY...]         Allowlist environment variables for built binary
    --allow-tcp HOST:PORT[,...]      Allowlist outbound TCP endpoints for built binary
    --allow-clock / --no-clock       Enable or disable wall/monotonic clock in built binary
    --allow-mktemp                   Enable temp dir creation in built binary
    --allow-shell                    Explicitly opt in to `Exec-Shell` in built binary
    --trust-manifest-caps            Explicitly opt in to `[build]` capability grants from `Umibudo.toml`
    --step-budget N                  Set VM instruction step budget in built binary
    --memory-budget BYTES            Set VM heap memory budget in built binary

RUN OPTIONS (`kk run`):
    --sandbox                        Bounded steps/memory, no shell, no user macros
    --allow-shell                    Grant `Exec-Shell`, `Exec`, `Exec-Proc`, `Exec-Interactive`
    --forbid-root                    Refuse execution when real or effective UID is 0
    --forbid-shell                   Explicitly forbid `Exec-Shell`
    --forbid-net                     Explicitly forbid TCP network effects and git fetches
    --allow-exec PROG[,PROG...]      Allowlist executables for shell-free `Exec-Proc` / `Exec`
    --allow-exec-interactive PROG    Allowlist executables for stdio-inheriting `Exec-Interactive`
    --allow-exec-env KEY[,KEY...]    Allowlist guest env variable keys for `Exec-Proc` / `Exec-Interactive`
    --ro-dir [NAME=]PATH             Bind jailed read-only `Dir-Cap` (default name: `ro-dir`)
    --rw-dir [NAME=]PATH             Bind jailed read-write `Dir-Cap` (default name: `rw-dir`)
    --allow-csprng                   Grant OS CSPRNG (`Csprng-Bytes`)
    --allow-uid                      Grant fork-free `Os-Uid` and `Os-Umask`
    --allow-mktemp DIR               Grant atomic `0o700` `Fs-Mktemp-Dir` under `DIR`
    --allow-env KEY[,KEY...]         Allowlist environment variable names for `Read-Env`
    --allow-clock                    Grant `Clock-Now`, `Clock-Monotonic`, and bounded `Clock-Sleep`
    --allow-tcp HOST:PORT[,...]      Allowlist outbound TCP `(host, port)` endpoints
    --allow-stdin                    Grant bounded stdin (`Read-Line`, `Read-Stdin`, `Read-Stdin-Bytes`)
    --allow-term                     Grant POSIX terminal/TUI driver (`Term-*`)
    --allow-pid                      Grant process ID inspection (`Os-Pid`)
    --allow-cwd                      Grant current working directory lookup (`Os-Cwd`)
    --allow-which                    Grant `PATH` executable lookup (`Os-Which`)
    --allow-par                      Grant multi-core pure data parallelism (`std.par`)
    --max-par-threads N              Cap worker threads for `std.par`
    --step-budget N                  Set VM instruction step budget
    --memory-budget BYTES            Set VM cumulative heap memory budget in bytes
    --max-frames N                   Set VM call-stack frame limit
    -- ARGS...                       Pass remaining arguments to the script via `Os-Args`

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
            "init" => parse_init(rest),
            "add" => parse_add(rest),
            "update" => parse_update(rest),
            "tree" => parse_tree(rest),
            "clean" => parse_clean(rest),
            "fetch" => parse_fetch(rest),
            "lock" => parse_lock(rest),
            "test" => parse_test(rest),
            "run" => parse_run(rest),
            "build" => parse_build(rest),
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
    let mut breaks: Vec<String> = Vec::new();
    let mut break_fail = false;
    let mut ignores: Vec<String> = Vec::new();
    let mut max_steps: Option<usize> = None;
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
            "--break-fail" => break_fail = true,
            "--break" => {
                i += 1;
                let Some(spec) = args.get(i) else {
                    return Err("`--break` requires a rule name or conditional breakpoint spec".to_string());
                };
                if spec.trim().is_empty() {
                    return Err("`--break` requires a non-empty breakpoint spec".to_string());
                }
                breaks.push(spec.clone());
            }
            s if s.starts_with("--break=") => {
                let spec = &s["--break=".len()..];
                if spec.trim().is_empty() {
                    return Err("`--break=` requires a non-empty breakpoint spec".to_string());
                }
                breaks.push(spec.to_string());
            }
            "--ignore" => {
                i += 1;
                let Some(rule) = args.get(i) else {
                    return Err("`--ignore` requires a rule name".to_string());
                };
                if rule.trim().is_empty() {
                    return Err("`--ignore` requires a non-empty rule name".to_string());
                }
                ignores.push(rule.trim().to_string());
            }
            s if s.starts_with("--ignore=") => {
                let rule = s["--ignore=".len()..].trim();
                if rule.is_empty() {
                    return Err("`--ignore=` requires a non-empty rule name".to_string());
                }
                ignores.push(rule.to_string());
            }
            "--max-steps" => {
                i += 1;
                let Some(raw) = args.get(i) else {
                    return Err("`--max-steps` requires a positive integer".to_string());
                };
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid `--max-steps` value `{}`", raw))?;
                if parsed == 0 || parsed > 50_000_000 {
                    return Err("`--max-steps` must be between 1 and 50000000".to_string());
                }
                max_steps = Some(parsed);
            }
            s if s.starts_with("--max-steps=") => {
                let raw = &s["--max-steps=".len()..];
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid `--max-steps=` value `{}`", raw))?;
                if parsed == 0 || parsed > 50_000_000 {
                    return Err("`--max-steps=` must be between 1 and 50000000".to_string());
                }
                max_steps = Some(parsed);
            }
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
            "Usage: `kk debug-grammar [--input-file PATH|-] [--why] [--profile] [--trace] [--json] [--break SPEC] [--break-fail] [--ignore RULE] [--max-steps N] <file.kk> <grammar-expr> <start-rule> [input]`"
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
        breaks,
        break_fail,
        ignores,
        max_steps,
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
            "--" => {
                for p in &args[i + 1..] {
                    if path.is_some() {
                        return Err(format!("Unexpected extra argument `{}` for `kk new`", p));
                    }
                    path = Some(p.clone());
                }
                break;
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
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
        lib,
        name,
    }))
}

fn parse_nonempty_flag_value(cmd: &str, flag: &str, val: &str) -> Result<String, String> {
    if val.trim().is_empty() || val.bytes().any(|b| b == 0) {
        return Err(format!(
            "Value for `{}` on `kk {}` cannot be empty or contain NUL",
            flag, cmd
        ));
    }
    Ok(val.to_string())
}

fn parse_build_profile(raw: &str) -> Result<BuildProfile, String> {
    match raw {
        "pure" | "sandbox" => Ok(BuildProfile::Pure),
        "cli" => Ok(BuildProfile::Cli),
        "script" => Ok(BuildProfile::Script),
        other => Err(format!(
            "Unknown `--profile` value `{}` for `kk build` (expected `pure`, `sandbox`, `cli`, or `script`)",
            other
        )),
    }
}

fn parse_init(args: &[String]) -> Result<Cli, String> {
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
                    return Err("Expected a package name after `--name` for `kk init`".to_string());
                };
                name = Some(parse_nonempty_flag_value("init", "--name", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--name=") => {
                name = Some(parse_nonempty_flag_value(
                    "init",
                    "--name=",
                    &s["--name=".len()..],
                )?);
            }
            "--" => {
                for p in &args[i + 1..] {
                    if path.is_some() {
                        return Err(format!("Unexpected extra argument `{}` for `kk init`", p));
                    }
                    path = Some(p.clone());
                }
                break;
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk init`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk init`", p));
                }
                path = Some(p.to_string());
            }
        }
        i += 1;
    }
    Ok(Cli::Init(InitOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
        lib,
        name,
    }))
}

fn parse_add(args: &[String]) -> Result<Cli, String> {
    let mut dep_name: Option<String> = None;
    let mut dep_path: Option<String> = None;
    let mut git: Option<String> = None;
    let mut rev: Option<String> = None;
    let mut git_ref: Option<String> = None;
    let mut dev = false;
    let mut package: Option<String> = None;
    let mut offline = false;
    let mut path: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--dev" => dev = true,
            "--offline" => offline = true,
            "--path" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected directory path after `--path` for `kk add`".to_string());
                };
                dep_path = Some(parse_nonempty_flag_value("add", "--path", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--path=") => {
                dep_path = Some(parse_nonempty_flag_value(
                    "add",
                    "--path=",
                    &s["--path=".len()..],
                )?);
            }
            "--git" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected git URL after `--git` for `kk add`".to_string());
                };
                git = Some(parse_nonempty_flag_value("add", "--git", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--git=") => {
                git = Some(parse_nonempty_flag_value("add", "--git=", &s["--git=".len()..])?);
            }
            "--rev" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected 40-hex commit SHA after `--rev` for `kk add`".to_string());
                };
                rev = Some(parse_nonempty_flag_value("add", "--rev", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--rev=") => {
                rev = Some(parse_nonempty_flag_value("add", "--rev=", &s["--rev=".len()..])?);
            }
            "--ref" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected git ref name after `--ref` for `kk add`".to_string());
                };
                git_ref = Some(parse_nonempty_flag_value("add", "--ref", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--ref=") => {
                git_ref = Some(parse_nonempty_flag_value(
                    "add",
                    "--ref=",
                    &s["--ref=".len()..],
                )?);
            }
            "-p" | "--package" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected package name after `-p` / `--package` for `kk add`".to_string());
                };
                package = Some(parse_nonempty_flag_value("add", "--package", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--package=") => {
                package = Some(parse_nonempty_flag_value(
                    "add",
                    "--package=",
                    &s["--package=".len()..],
                )?);
            }
            "--" => {
                for pos in &args[i + 1..] {
                    if dep_name.is_none() {
                        dep_name = Some(parse_nonempty_flag_value("add", "NAME", pos)?);
                    } else if path.is_none() {
                        path = Some(pos.clone());
                    } else {
                        return Err(format!("Unexpected extra argument `{}` for `kk add`", pos));
                    }
                }
                break;
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk add`", s));
            }
            pos => {
                if dep_name.is_none() {
                    dep_name = Some(parse_nonempty_flag_value("add", "NAME", pos)?);
                } else if path.is_none() {
                    path = Some(pos.to_string());
                } else {
                    return Err(format!("Unexpected extra argument `{}` for `kk add`", pos));
                }
            }
        }
        i += 1;
    }

    let dep_name = dep_name.ok_or_else(|| {
        "Usage: `kk add <name> (--path <dir> | --git <url> [--rev <sha> | --ref <ref>]) [--dev] [-p <pkg>] [PATH]`"
            .to_string()
    })?;
    if dep_path.is_some() && git.is_some() {
        return Err("Cannot specify both `--path` and `--git` on `kk add`".to_string());
    }
    if dep_path.is_none() && git.is_none() {
        return Err("`kk add` requires either `--path <dir>` or `--git <url>`".to_string());
    }
    if rev.is_some() && git_ref.is_some() {
        return Err("Cannot combine `--rev` and `--ref` on `kk add`".to_string());
    }
    if dep_path.is_some() && (rev.is_some() || git_ref.is_some()) {
        return Err("`--rev` and `--ref` are only valid with `--git` on `kk add`".to_string());
    }
    Ok(Cli::Add(AddOpts {
        dep_name,
        dep_path,
        git,
        rev,
        git_ref,
        dev,
        package,
        offline,
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
    }))
}

fn looks_like_filesystem_path(arg: &str) -> bool {
    arg == "."
        || arg == ".."
        || arg.contains('/')
        || arg.contains('\\')
        || arg.ends_with(".kk")
        || arg.ends_with(".md")
        || arg.ends_with(".markdown")
        || std::path::Path::new(arg).exists()
}

fn parse_update(args: &[String]) -> Result<Cli, String> {
    let mut dep: Option<String> = None;
    let mut git_ref: Option<String> = None;
    let mut package: Option<String> = None;
    let mut offline = false;
    let mut positionals: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--offline" => offline = true,
            "--dep" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected dependency name after `--dep` for `kk update`".to_string());
                };
                dep = Some(parse_nonempty_flag_value("update", "--dep", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--dep=") => {
                dep = Some(parse_nonempty_flag_value(
                    "update",
                    "--dep=",
                    &s["--dep=".len()..],
                )?);
            }
            "--ref" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected git ref name after `--ref` for `kk update`".to_string());
                };
                git_ref = Some(parse_nonempty_flag_value("update", "--ref", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--ref=") => {
                git_ref = Some(parse_nonempty_flag_value(
                    "update",
                    "--ref=",
                    &s["--ref=".len()..],
                )?);
            }
            "-p" | "--package" => {
                let Some(next) = args.get(i + 1) else {
                    return Err(
                        "Expected package name after `-p` / `--package` for `kk update`".to_string(),
                    );
                };
                package = Some(parse_nonempty_flag_value("update", "--package", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--package=") => {
                package = Some(parse_nonempty_flag_value(
                    "update",
                    "--package=",
                    &s["--package=".len()..],
                )?);
            }
            "--" => {
                positionals.extend(args[i + 1..].iter().cloned());
                break;
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk update`", s));
            }
            pos => positionals.push(pos.to_string()),
        }
        i += 1;
    }

    let path_str = match positionals.len() {
        0 => None,
        1 => {
            let p = positionals.remove(0);
            if dep.is_some() || looks_like_filesystem_path(&p) {
                Some(p)
            } else {
                dep = Some(p);
                None
            }
        }
        2 => {
            if dep.is_some() {
                return Err("Unexpected extra positional arguments for `kk update`".to_string());
            }
            dep = Some(positionals.remove(0));
            Some(positionals.remove(0))
        }
        _ => {
            return Err("Too many positional arguments for `kk update`".to_string());
        }
    };

    Ok(Cli::Update(UpdateOpts {
        dep,
        git_ref,
        package,
        offline,
        path: package_dir(OsStr::new(path_str.as_deref().unwrap_or(".")))
            .map_err(|e| e.to_string())?,
    }))
}

fn parse_tree(args: &[String]) -> Result<Cli, String> {
    let mut package: Option<String> = None;
    let mut dev = false;
    let mut locked = false;
    let mut offline = false;
    let mut path: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--dev" => dev = true,
            "--locked" => locked = true,
            "--offline" => offline = true,
            "-p" | "--package" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected package name after `-p` / `--package` for `kk tree`".to_string());
                };
                package = Some(parse_nonempty_flag_value("tree", "--package", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--package=") => {
                package = Some(parse_nonempty_flag_value(
                    "tree",
                    "--package=",
                    &s["--package=".len()..],
                )?);
            }
            "--" => {
                for p in &args[i + 1..] {
                    if path.is_some() {
                        return Err(format!("Unexpected extra argument `{}` for `kk tree`", p));
                    }
                    path = Some(p.clone());
                }
                break;
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk tree`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk tree`", p));
                }
                path = Some(p.to_string());
            }
        }
        i += 1;
    }
    Ok(Cli::Tree(TreeOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
        package,
        dev,
        locked,
        offline,
    }))
}

fn parse_clean(args: &[String]) -> Result<Cli, String> {
    let mut deps = false;
    let mut all = false;
    let mut path: Option<String> = None;
    let mut after_sep = false;
    for arg in args {
        if after_sep {
            if path.is_some() {
                return Err(format!("Unexpected extra argument `{}` for `kk clean`", arg));
            }
            path = Some(arg.clone());
            continue;
        }
        match arg.as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--deps" => deps = true,
            "--all" => all = true,
            "--" => after_sep = true,
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk clean`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk clean`", p));
                }
                path = Some(p.to_string());
            }
        }
    }
    Ok(Cli::Clean(CleanOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
        deps,
        all,
    }))
}

fn parse_fetch(args: &[String]) -> Result<Cli, String> {
    let mut locked = false;
    let mut offline = false;
    let mut path: Option<String> = None;
    let mut after_sep = false;
    for arg in args {
        if after_sep {
            if path.is_some() {
                return Err(format!(
                    "Unexpected extra positional argument `{}` for `kk fetch`",
                    arg
                ));
            }
            path = Some(arg.clone());
            continue;
        }
        match arg.as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--locked" => locked = true,
            "--offline" => offline = true,
            "--" => after_sep = true,
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk fetch`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!(
                        "Unexpected extra positional argument `{}` for `kk fetch`",
                        p
                    ));
                }
                path = Some(p.to_string());
            }
        }
    }
    Ok(Cli::Fetch(FetchOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
        locked,
        offline,
    }))
}

fn parse_lock(args: &[String]) -> Result<Cli, String> {
    let mut offline = false;
    let mut path: Option<String> = None;
    let mut after_sep = false;
    for arg in args {
        if after_sep {
            if path.is_some() {
                return Err(format!(
                    "Unexpected extra positional argument `{}` for `kk lock`",
                    arg
                ));
            }
            path = Some(arg.clone());
            continue;
        }
        match arg.as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--offline" => offline = true,
            "--" => after_sep = true,
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk lock`", s));
            }
            p => {
                if path.is_some() {
                    return Err(format!(
                        "Unexpected extra positional argument `{}` for `kk lock`",
                        p
                    ));
                }
                path = Some(p.to_string());
            }
        }
    }
    Ok(Cli::Lock(LockOpts {
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
        offline,
    }))
}

fn parse_test(args: &[String]) -> Result<Cli, String> {
    let mut package: Option<String> = None;
    let mut filter: Option<String> = None;
    let mut locked = false;
    let mut offline = false;
    let mut positionals: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--locked" => locked = true,
            "--offline" => offline = true,
            "-p" | "--package" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected package name after `-p` / `--package` for `kk test`".to_string());
                };
                package = Some(parse_nonempty_flag_value("test", "--package", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--package=") => {
                package = Some(parse_nonempty_flag_value(
                    "test",
                    "--package=",
                    &s["--package=".len()..],
                )?);
            }
            "-k" | "--filter" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected pattern after `--filter` for `kk test`".to_string());
                };
                filter = Some(parse_nonempty_flag_value("test", "--filter", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--filter=") => {
                filter = Some(parse_nonempty_flag_value(
                    "test",
                    "--filter=",
                    &s["--filter=".len()..],
                )?);
            }
            "--" => {
                positionals.extend(args[i + 1..].iter().cloned());
                break;
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk test`", s));
            }
            pos => positionals.push(pos.to_string()),
        }
        i += 1;
    }

    let path_str = match positionals.len() {
        0 => None,
        1 => {
            let arg = positionals.remove(0);
            if filter.is_some() || looks_like_filesystem_path(&arg) {
                Some(arg)
            } else {
                filter = Some(arg);
                None
            }
        }
        2 => {
            if filter.is_some() {
                return Err("Unexpected extra positional arguments for `kk test`".to_string());
            }
            let p = positionals.remove(0);
            filter = Some(positionals.remove(0));
            Some(p)
        }
        _ => {
            return Err("Too many positional arguments for `kk test`".to_string());
        }
    };

    Ok(Cli::Test(TestOpts {
        path: package_dir(OsStr::new(path_str.as_deref().unwrap_or(".")))
            .map_err(|e| e.to_string())?,
        package,
        filter,
        locked,
        offline,
    }))
}

fn parse_check(args: &[String]) -> Result<Cli, String> {
    let mut json = false;
    let mut strict_effects = false;
    let mut package: Option<String> = None;
    let mut tests = false;
    let mut locked = false;
    let mut offline = false;
    let mut path: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--json" => json = true,
            "--strict-effects" => strict_effects = true,
            "--tests" => tests = true,
            "--locked" => locked = true,
            "--offline" => offline = true,
            "-p" | "--package" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected package name after `-p` / `--package` for `kk check`".to_string());
                };
                package = Some(parse_nonempty_flag_value("check", "--package", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--package=") => {
                package = Some(parse_nonempty_flag_value(
                    "check",
                    "--package=",
                    &s["--package=".len()..],
                )?);
            }
            "--" => {
                for p in &args[i + 1..] {
                    if path.is_some() {
                        return Err(format!("Unexpected extra argument `{}` for `kk check`", p));
                    }
                    path = Some(p.clone());
                }
                break;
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
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
        json,
        strict_effects,
        package,
        tests,
        locked,
        offline,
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

fn push_csv_nonempty(flag: &str, dst: &mut Vec<String>, raw: &str) -> Result<(), String> {
    if raw.is_empty() {
        return Err(format!("Expected at least one value for `{}`", flag));
    }
    if raw.bytes().any(|b| b == 0) {
        return Err(format!("Entry in `{}` contains NUL byte", flag));
    }
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            return Err(format!("Empty entry in `{}`", flag));
        }
        dst.push(trimmed.to_string());
    }
    Ok(())
}

fn push_allow_tcp(dst: &mut Vec<(String, u16)>, raw: &str) -> Result<(), String> {
    if raw.is_empty() {
        return Err("Expected `HOST:PORT` endpoint(s) for `--allow-tcp`".to_string());
    }
    if raw.bytes().any(|b| b == 0) {
        return Err("Endpoint in `--allow-tcp` contains NUL byte".to_string());
    }
    for part in raw.split(',') {
        let trimmed = part.trim();
        let Some((host_raw, port_raw)) = trimmed.rsplit_once(':') else {
            return Err(format!(
                "Invalid `--allow-tcp` endpoint `{}` (expected `HOST:PORT`)",
                trimmed
            ));
        };
        let host = host_raw.trim_start_matches('[').trim_end_matches(']').trim();
        if host.is_empty() {
            return Err(format!(
                "Invalid `--allow-tcp` endpoint `{}`: empty host",
                trimmed
            ));
        }
        let port: u16 = port_raw.parse().map_err(|_| {
            format!(
                "Invalid port `{}` in `--allow-tcp` endpoint `{}` (expected 1..=65535)",
                port_raw, trimmed
            )
        })?;
        if port == 0 {
            return Err(format!(
                "Invalid port `0` in `--allow-tcp` endpoint `{}` (expected 1..=65535)",
                trimmed
            ));
        }
        dst.push((host.to_string(), port));
    }
    Ok(())
}

fn parse_positive_usize(flag: &str, raw: &str) -> Result<usize, String> {
    let val: usize = raw
        .parse()
        .map_err(|_| format!("Expected positive integer for `{}`, got `{}`", flag, raw))?;
    if val == 0 {
        return Err(format!("Value for `{}` must be greater than 0", flag));
    }
    Ok(val)
}

fn parse_run(args: &[String]) -> Result<Cli, String> {
    let mut opts = RunOpts::default();
    let mut path: Option<String> = None;
    let mut end_of_flags = false;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if end_of_flags {
            if path.is_none() {
                if arg.bytes().any(|b| b == 0) {
                    return Err("Script path for `kk run` contains NUL byte".to_string());
                }
                path = Some(arg.to_string());
            } else {
                opts.script_args.push(arg.to_string());
            }
            i += 1;
            continue;
        }
        match arg {
            "--" => {
                end_of_flags = true;
            }
            "-h" | "--help" => return Ok(Cli::Help),
            "--locked" => opts.locked = true,
            "--offline" => opts.offline = true,
            "-p" | "--package" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected package name after `-p` / `--package` for `kk run`".to_string());
                };
                opts.package = Some(parse_nonempty_flag_value("run", "--package", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--package=") => {
                opts.package = Some(parse_nonempty_flag_value(
                    "run",
                    "--package=",
                    &s["--package=".len()..],
                )?);
            }
            "--bin" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected binary target name after `--bin` for `kk run`".to_string());
                };
                opts.bin = Some(parse_nonempty_flag_value("run", "--bin", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--bin=") => {
                opts.bin = Some(parse_nonempty_flag_value("run", "--bin=", &s["--bin=".len()..])?);
            }
            "--example" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected example target name after `--example` for `kk run`".to_string());
                };
                opts.example = Some(parse_nonempty_flag_value("run", "--example", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--example=") => {
                opts.example = Some(parse_nonempty_flag_value(
                    "run",
                    "--example=",
                    &s["--example=".len()..],
                )?);
            }
            "--sandbox" => opts.sandbox = true,
            "--allow-shell" => opts.allow_shell = true,
            "--forbid-root" => opts.forbid_root = true,
            "--forbid-shell" => opts.forbid_shell = true,
            "--forbid-net" => opts.forbid_net = true,
            "--allow-csprng" => opts.allow_csprng = true,
            "--allow-uid" => opts.allow_uid = true,
            "--allow-clock" => opts.allow_clock = true,
            "--allow-stdin" => opts.allow_stdin = true,
            "--allow-term" => opts.allow_term = true,
            "--allow-pid" => opts.allow_pid = true,
            "--allow-cwd" => opts.allow_cwd = true,
            "--allow-which" => opts.allow_which = true,
            "--allow-par" => opts.allow_par = true,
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
            "--allow-exec-interactive" => {
                let Some(next) = args.get(i + 1) else {
                    return Err(
                        "Expected executable name(s) after `--allow-exec-interactive`".to_string(),
                    );
                };
                push_csv_nonempty(
                    "--allow-exec-interactive",
                    &mut opts.allow_exec_interactive,
                    next,
                )?;
                i += 2;
                continue;
            }
            s if s.starts_with("--allow-exec-interactive=") => {
                push_csv_nonempty(
                    "--allow-exec-interactive",
                    &mut opts.allow_exec_interactive,
                    &s["--allow-exec-interactive=".len()..],
                )?;
            }
            "--allow-exec-env" => {
                let Some(next) = args.get(i + 1) else {
                    return Err(
                        "Expected environment variable key(s) after `--allow-exec-env`".to_string(),
                    );
                };
                push_csv_nonempty("--allow-exec-env", &mut opts.allow_exec_env, next)?;
                i += 2;
                continue;
            }
            s if s.starts_with("--allow-exec-env=") => {
                push_csv_nonempty(
                    "--allow-exec-env",
                    &mut opts.allow_exec_env,
                    &s["--allow-exec-env=".len()..],
                )?;
            }
            "--allow-env" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected environment variable name(s) after `--allow-env`".to_string());
                };
                push_csv_nonempty("--allow-env", &mut opts.allow_env, next)?;
                i += 2;
                continue;
            }
            s if s.starts_with("--allow-env=") => {
                push_csv_nonempty("--allow-env", &mut opts.allow_env, &s["--allow-env=".len()..])?;
            }
            "--allow-tcp" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected `HOST:PORT` endpoint(s) after `--allow-tcp`".to_string());
                };
                push_allow_tcp(&mut opts.allow_tcp, next)?;
                i += 2;
                continue;
            }
            s if s.starts_with("--allow-tcp=") => {
                push_allow_tcp(&mut opts.allow_tcp, &s["--allow-tcp=".len()..])?;
            }
            "--max-par-threads" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected positive integer after `--max-par-threads`".to_string());
                };
                opts.max_par_threads = Some(parse_positive_usize("--max-par-threads", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--max-par-threads=") => {
                opts.max_par_threads = Some(parse_positive_usize(
                    "--max-par-threads",
                    &s["--max-par-threads=".len()..],
                )?);
            }
            "--step-budget" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected positive integer after `--step-budget`".to_string());
                };
                opts.step_budget = Some(parse_positive_usize("--step-budget", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--step-budget=") => {
                opts.step_budget = Some(parse_positive_usize(
                    "--step-budget",
                    &s["--step-budget=".len()..],
                )?);
            }
            "--memory-budget" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected positive integer after `--memory-budget`".to_string());
                };
                opts.memory_budget = Some(parse_positive_usize("--memory-budget", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--memory-budget=") => {
                opts.memory_budget = Some(parse_positive_usize(
                    "--memory-budget",
                    &s["--memory-budget=".len()..],
                )?);
            }
            "--max-frames" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected positive integer after `--max-frames`".to_string());
                };
                opts.max_frames = Some(parse_positive_usize("--max-frames", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--max-frames=") => {
                opts.max_frames = Some(parse_positive_usize(
                    "--max-frames",
                    &s["--max-frames=".len()..],
                )?);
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
    if opts.forbid_net && !opts.allow_tcp.is_empty() {
        return Err("Cannot combine `--forbid-net` with `--allow-tcp` on `kk run`".to_string());
    }
    if opts.bin.is_some() && opts.example.is_some() {
        return Err("Cannot combine `--bin` with `--example` on `kk run`".to_string());
    }
    opts.path =
        package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?;
    Ok(Cli::Run(opts))
}

fn parse_build(args: &[String]) -> Result<Cli, String> {
    let mut opts = BuildOpts::default();
    let mut mode: Option<BuildMode> = None;
    let mut path: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--bytecode" => {
                if mode.is_some() {
                    return Err("Cannot combine `--bytecode` with `--emit-rust` on `kk build`".to_string());
                }
                mode = Some(BuildMode::Bytecode);
            }
            "--emit-rust" => {
                if mode.is_some() {
                    return Err("Cannot combine `--emit-rust` with `--bytecode` on `kk build`".to_string());
                }
                mode = Some(BuildMode::EmitRust);
            }
            "--no-typecheck" => opts.no_typecheck = true,
            "--locked" => opts.locked = true,
            "--offline" => opts.offline = true,
            "--allow-clock" => opts.allow_clock = Some(true),
            "--no-clock" => opts.allow_clock = Some(false),
            "--allow-mktemp" => opts.allow_mktemp = Some(true),
            "--allow-shell" => opts.allow_shell = true,
            "--trust-manifest-caps" => opts.trust_manifest_caps = true,
            "-p" | "--package" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected package name after `-p` / `--package` for `kk build`".to_string());
                };
                opts.package = Some(parse_nonempty_flag_value("build", "--package", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--package=") => {
                opts.package = Some(parse_nonempty_flag_value(
                    "build",
                    "--package=",
                    &s["--package=".len()..],
                )?);
            }
            "--bin" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected binary name after `--bin` for `kk build`".to_string());
                };
                opts.bin = Some(parse_nonempty_flag_value("build", "--bin", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--bin=") => {
                opts.bin = Some(parse_nonempty_flag_value("build", "--bin=", &s["--bin=".len()..])?);
            }
            "--example" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected example name after `--example` for `kk build`".to_string());
                };
                opts.example = Some(parse_nonempty_flag_value("build", "--example", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--example=") => {
                opts.example = Some(parse_nonempty_flag_value(
                    "build",
                    "--example=",
                    &s["--example=".len()..],
                )?);
            }
            "--profile" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected profile (`pure`, `sandbox`, `cli`, or `script`) after `--profile`".to_string());
                };
                opts.profile = Some(parse_build_profile(next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--profile=") => {
                opts.profile = Some(parse_build_profile(&s["--profile=".len()..])?);
            }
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
            "--allow-env" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected environment variable name(s) after `--allow-env`".to_string());
                };
                push_csv_nonempty("--allow-env", &mut opts.allow_env, next)?;
                i += 2;
                continue;
            }
            s if s.starts_with("--allow-env=") => {
                push_csv_nonempty("--allow-env", &mut opts.allow_env, &s["--allow-env=".len()..])?;
            }
            "--allow-tcp" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected `HOST:PORT` endpoint(s) after `--allow-tcp`".to_string());
                };
                push_allow_tcp(&mut opts.allow_tcp, next)?;
                i += 2;
                continue;
            }
            s if s.starts_with("--allow-tcp=") => {
                push_allow_tcp(&mut opts.allow_tcp, &s["--allow-tcp=".len()..])?;
            }
            "--step-budget" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected positive integer after `--step-budget`".to_string());
                };
                opts.step_budget = Some(parse_positive_usize("--step-budget", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--step-budget=") => {
                opts.step_budget = Some(parse_positive_usize(
                    "--step-budget",
                    &s["--step-budget=".len()..],
                )?);
            }
            "--memory-budget" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected positive integer after `--memory-budget`".to_string());
                };
                opts.memory_budget = Some(parse_positive_usize("--memory-budget", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--memory-budget=") => {
                opts.memory_budget = Some(parse_positive_usize(
                    "--memory-budget",
                    &s["--memory-budget=".len()..],
                )?);
            }
            "-o" | "--output" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected an output path after `-o` / `--output` for `kk build`".to_string());
                };
                if next.is_empty() || next.bytes().any(|b| b == 0) {
                    return Err("Output path for `kk build` cannot be empty or contain NUL".to_string());
                }
                opts.output = Some(PathBuf::from(next));
                i += 2;
                continue;
            }
            s if s.starts_with("--output=") => {
                let val = &s["--output=".len()..];
                if val.is_empty() || val.bytes().any(|b| b == 0) {
                    return Err("Output path for `--output=` cannot be empty or contain NUL".to_string());
                }
                opts.output = Some(PathBuf::from(val));
            }
            "--" => {
                for p in &args[i + 1..] {
                    if p.bytes().any(|b| b == 0) {
                        return Err("Target path for `kk build` contains NUL byte".to_string());
                    }
                    if path.is_some() {
                        return Err(format!("Unexpected extra argument `{}` for `kk build`", p));
                    }
                    path = Some(p.clone());
                }
                break;
            }
            s if s.starts_with('-') => {
                return Err(format!("Unknown flag `{}` for `kk build`", s));
            }
            p => {
                if p.bytes().any(|b| b == 0) {
                    return Err("Target path for `kk build` contains NUL byte".to_string());
                }
                if path.is_some() {
                    return Err(format!("Unexpected extra argument `{}` for `kk build`", p));
                }
                path = Some(p.to_string());
            }
        }
        i += 1;
    }
    if opts.bin.is_some() && opts.example.is_some() {
        return Err("Cannot combine `--bin` with `--example` on `kk build`".to_string());
    }
    if opts.profile == Some(BuildProfile::Pure) {
        if opts.trust_manifest_caps {
            return Err(
                "Cannot combine `--profile pure` with `--trust-manifest-caps` on `kk build`"
                    .to_string(),
            );
        }
        if opts.allow_shell {
            return Err(
                "Cannot combine `--profile pure` with `--allow-shell` on `kk build`".to_string(),
            );
        }
        if !opts.allow_exec.is_empty() {
            return Err(
                "Cannot combine `--profile pure` with `--allow-exec` on `kk build`".to_string(),
            );
        }
        if !opts.allow_env.is_empty() {
            return Err(
                "Cannot combine `--profile pure` with `--allow-env` on `kk build`".to_string(),
            );
        }
        if !opts.allow_tcp.is_empty() {
            return Err(
                "Cannot combine `--profile pure` with `--allow-tcp` on `kk build`".to_string(),
            );
        }
        if opts.allow_clock == Some(true) {
            return Err(
                "Cannot combine `--profile pure` with `--allow-clock` on `kk build`".to_string(),
            );
        }
        if opts.allow_mktemp == Some(true) {
            return Err(
                "Cannot combine `--profile pure` with `--allow-mktemp` on `kk build`".to_string(),
            );
        }
    }
    if opts.allow_shell && !opts.allow_exec.is_empty() {
        return Err("Cannot combine `--allow-shell` with `--allow-exec` on `kk build`".to_string());
    }
    opts.mode = mode.unwrap_or(BuildMode::Standalone);
    opts.path =
        package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?;
    Ok(Cli::Build(opts))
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
    let mut after_sep = false;
    for arg in args {
        if after_sep {
            if path.is_some() {
                return Err(format!("Unexpected extra argument `{}` for `kk fmt`", arg));
            }
            path = Some(arg.clone());
            continue;
        }
        match arg.as_str() {
            "-h" | "--help" => return Ok(Cli::Help),
            "--check" => check = true,
            "--" => after_sep = true,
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
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
    }))
}

fn parse_doc(args: &[String]) -> Result<Cli, String> {
    let mut output: Option<PathBuf> = None;
    let mut package: Option<String> = None;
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
            "-p" | "--package" => {
                let Some(next) = args.get(i + 1) else {
                    return Err("Expected package name after `-p` / `--package` for `kk doc`".to_string());
                };
                package = Some(parse_nonempty_flag_value("doc", "--package", next)?);
                i += 2;
                continue;
            }
            s if s.starts_with("--package=") => {
                package = Some(parse_nonempty_flag_value(
                    "doc",
                    "--package=",
                    &s["--package=".len()..],
                )?);
            }
            "--" => {
                for p in &args[i + 1..] {
                    if path.is_some() {
                        return Err(format!("Unexpected extra argument `{}` for `kk doc`", p));
                    }
                    path = Some(p.clone());
                }
                break;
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
        path: package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())?,
        output,
        package,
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
            Cli::parse_args(&s(&["fetch", "--locked", "--offline", "pkg"])).unwrap(),
            Cli::Fetch(FetchOpts {
                path: PathBuf::from("pkg"),
                locked: true,
                offline: true,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["lock", "--offline", "pkg"])).unwrap(),
            Cli::Lock(LockOpts {
                path: PathBuf::from("pkg"),
                offline: true,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["init", "--lib", "--name", "demo", "dir"])).unwrap(),
            Cli::Init(InitOpts {
                path: PathBuf::from("dir"),
                lib: true,
                name: Some("demo".to_string()),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["add", "util", "--path", "../util", "--dev", "-p", "app", "ws"])).unwrap(),
            Cli::Add(AddOpts {
                dep_name: "util".to_string(),
                dep_path: Some("../util".to_string()),
                git: None,
                rev: None,
                git_ref: None,
                dev: true,
                package: Some("app".to_string()),
                offline: false,
                path: PathBuf::from("ws"),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&[
                "add",
                "net",
                "--git=https://example.org/net.git",
                "--ref",
                "main",
            ]))
            .unwrap(),
            Cli::Add(AddOpts {
                dep_name: "net".to_string(),
                dep_path: None,
                git: Some("https://example.org/net.git".to_string()),
                rev: None,
                git_ref: Some("main".to_string()),
                dev: false,
                package: None,
                offline: false,
                path: package_dir(OsStr::new(".")).unwrap(),
            })
        );
        assert!(Cli::parse_args(&s(&["add", "x", "--path", "a", "--git", "https://e.org/a.git"])).is_err());
        assert!(Cli::parse_args(&s(&["add", "x", "--git", "https://e.org/a.git", "--rev", "abc", "--ref", "main"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&["update", "util", "--ref=v2", "-p", "app", "./ws"])).unwrap(),
            Cli::Update(UpdateOpts {
                dep: Some("util".to_string()),
                git_ref: Some("v2".to_string()),
                package: Some("app".to_string()),
                offline: false,
                path: PathBuf::from("./ws"),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["tree", "-p", "app", "--dev", "--locked", "--offline", "ws"])).unwrap(),
            Cli::Tree(TreeOpts {
                path: PathBuf::from("ws"),
                package: Some("app".to_string()),
                dev: true,
                locked: true,
                offline: true,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["clean", "--all", "ws"])).unwrap(),
            Cli::Clean(CleanOpts {
                path: PathBuf::from("ws"),
                deps: false,
                all: true,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["test", "-p", "app", "--locked", "math"])).unwrap(),
            Cli::Test(TestOpts {
                path: package_dir(OsStr::new(".")).unwrap(),
                package: Some("app".to_string()),
                filter: Some("math".to_string()),
                locked: true,
                offline: false,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["test", "./pkg", "filter-me"])).unwrap(),
            Cli::Test(TestOpts {
                path: PathBuf::from("./pkg"),
                package: None,
                filter: Some("filter-me".to_string()),
                locked: false,
                offline: false,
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
                ..RunOpts::default()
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
            Cli::parse_args(&s(&[
                "run",
                "--allow-env=HOME,USER",
                "--allow-clock",
                "--allow-tcp=127.0.0.1:8080",
                "--allow-stdin",
                "--allow-term",
                "--allow-pid",
                "--allow-cwd",
                "--allow-which",
                "--allow-par",
                "--max-par-threads=2",
                "--step-budget=50000",
                "--memory-budget=1048576",
                "--max-frames=128",
                "app.kk",
                "--",
                "--flag",
                "val",
            ]))
            .unwrap(),
            Cli::Run(RunOpts {
                path: PathBuf::from("app.kk"),
                allow_env: vec!["HOME".to_string(), "USER".to_string()],
                allow_clock: true,
                allow_tcp: vec![("127.0.0.1".to_string(), 8080)],
                allow_stdin: true,
                allow_term: true,
                allow_pid: true,
                allow_cwd: true,
                allow_which: true,
                allow_par: true,
                max_par_threads: Some(2),
                step_budget: Some(50_000),
                memory_budget: Some(1_048_576),
                max_frames: Some(128),
                script_args: vec!["--flag".to_string(), "val".to_string()],
                ..RunOpts::default()
            })
        );
        assert!(Cli::parse_args(&s(&["run", "--forbid-net", "--allow-tcp=127.0.0.1:80", "a.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--allow-tcp=127.0.0.1:0", "a.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--step-budget=0", "a.kk"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&["build", "app.kk"])).unwrap(),
            Cli::Build(BuildOpts {
                path: PathBuf::from("app.kk"),
                mode: BuildMode::Standalone,
                ..BuildOpts::default()
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["build", "--bytecode", "-o", "out.kkb", "app.kk"])).unwrap(),
            Cli::Build(BuildOpts {
                path: PathBuf::from("app.kk"),
                output: Some(PathBuf::from("out.kkb")),
                mode: BuildMode::Bytecode,
                ..BuildOpts::default()
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&[
                "build",
                "--emit-rust",
                "--output=gen.rs",
                "--no-typecheck",
                "--profile=cli",
                "--allow-env=HOME",
                "--bin",
                "cli",
                "-p",
                "core",
                "--locked",
                "--offline",
                "pkg",
            ]))
            .unwrap(),
            Cli::Build(BuildOpts {
                path: PathBuf::from("pkg"),
                output: Some(PathBuf::from("gen.rs")),
                mode: BuildMode::EmitRust,
                no_typecheck: true,
                package: Some("core".to_string()),
                bin: Some("cli".to_string()),
                locked: true,
                offline: true,
                profile: Some(BuildProfile::Cli),
                allow_env: vec!["HOME".to_string()],
                ..BuildOpts::default()
            })
        );
        assert!(Cli::parse_args(&s(&["build", "--bytecode", "--emit-rust", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["build", "--profile=pure", "--allow-shell", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["build", "--profile=pure", "--allow-env=HOME", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["build", "--profile=pure", "--allow-exec=cat", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["build", "--profile=pure", "--allow-tcp=127.0.0.1:80", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["build", "--profile=pure", "--allow-clock", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["build", "--profile=pure", "--allow-mktemp", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["build", "--bin", "a", "--example", "b", "pkg"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&["test", "--", "-weird-filter"])).unwrap(),
            Cli::Test(TestOpts {
                path: package_dir(OsStr::new(".")).unwrap(),
                filter: Some("-weird-filter".to_string()),
                ..TestOpts::default()
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["check", "--", "-dir"])).unwrap(),
            Cli::Check(CheckOpts {
                path: PathBuf::from("-dir"),
                ..CheckOpts::default()
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["clean", "--all", "--", "-ws"])).unwrap(),
            Cli::Clean(CleanOpts {
                path: PathBuf::from("-ws"),
                deps: false,
                all: true,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["tree", "--", "-ws"])).unwrap(),
            Cli::Tree(TreeOpts {
                path: PathBuf::from("-ws"),
                package: None,
                dev: false,
                locked: false,
                offline: false,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["update", "--", "-dep", "./ws"])).unwrap(),
            Cli::Update(UpdateOpts {
                dep: Some("-dep".to_string()),
                git_ref: None,
                package: None,
                offline: false,
                path: PathBuf::from("./ws"),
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
                package: None,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["doc", "-p", "core", "ws"])).unwrap(),
            Cli::Doc(DocOpts {
                path: PathBuf::from("ws"),
                output: None,
                package: Some("core".to_string()),
            })
        );
        assert!(Cli::parse_args(&s(&["doc", "--output"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&[
                "check",
                "--json",
                "--strict-effects",
                "--tests",
                "--locked",
                "--offline",
                "-p",
                "app",
                "ws",
            ]))
            .unwrap(),
            Cli::Check(CheckOpts {
                path: PathBuf::from("ws"),
                json: true,
                strict_effects: true,
                package: Some("app".to_string()),
                tests: true,
                locked: true,
                offline: true,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["check", "app.kk"])).unwrap(),
            Cli::Check(CheckOpts {
                path: PathBuf::from("app.kk"),
                ..CheckOpts::default()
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
        assert_eq!(
            Cli::parse_args(&s(&[
                "debug-grammar",
                "--break",
                "paren if fail",
                "--break=expr @ 4",
                "--break-fail",
                "--ignore",
                "ws",
                "--max-steps=500000",
                "g.kk",
                "Lang",
                "top",
                "(a",
            ]))
            .unwrap(),
            Cli::DebugGrammar(DebugGrammarOpts {
                path: PathBuf::from("g.kk"),
                grammar_expr: "Lang".to_string(),
                start_rule: "top".to_string(),
                input: Some("(a".to_string()),
                input_file: None,
                why: false,
                profile: false,
                trace: false,
                json: false,
                breaks: vec!["paren if fail".to_string(), "expr @ 4".to_string()],
                break_fail: true,
                ignores: vec!["ws".to_string()],
                max_steps: Some(500_000),
            })
        );
        assert!(Cli::parse_args(&s(&["debug-grammar", "--max-steps=0", "g.kk", "G", "top", "x"])).is_err());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--break", "", "g.kk", "G", "top", "x"])).is_err());
    }
}
