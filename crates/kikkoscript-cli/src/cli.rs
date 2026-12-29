use std::{
    env::current_dir,
    ffi::OsStr,
    path::{Component, PathBuf},
};

/// Upper bound for CLI `--max-io-bytes` and `[build].max-io-bytes` (256 MiB).
pub const MAX_CLI_IO_BYTES: usize = 256 * 1024 * 1024;

/// Validates a subprocess environment variable allowlist key for
/// `--allow-exec-env`, `--allow-exec-env-override`, `[build].allow-exec-env`,
/// and `[build].allow-exec-env-override` using the canonical KikkoScript exec
/// environment policy in [`kikkoscript::host`].
pub(crate) fn validate_exec_env_key(key: &str) -> Result<(), String> {
    kikkoscript::host::validate_exec_env_allowlist_key(key)
}

/// Validates a host environment variable allowlist entry for `--allow-env` and
/// `[build].allow-env`, rejecting empty keys as well as `=`, NUL, CR, and LF.
pub(crate) fn validate_env_key(key: &str) -> Result<(), String> {
    if key.trim().is_empty() || key.contains(['=', '\0', '\n', '\r']) {
        return Err(format!("Invalid env allowlist entry `{}`", key));
    }
    Ok(())
}

/// Validates a CLI or manifest executable allowlist entry (`--allow-exec` /
/// `--allow-exec-interactive`), rejecting whitespace-only entries in addition to
/// the core `validate_exec_program_spec` rules.
pub(crate) fn validate_cli_exec_program(prog: &str) -> Result<(), String> {
    if prog.trim().is_empty() {
        return Err(format!("Invalid executable allowlist entry `{}`", prog));
    }
    kikkoscript::host::validate_exec_program_spec(prog)
}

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
    pub cache_dir: Option<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockOpts {
    pub path: PathBuf,
    pub offline: bool,
    pub accept_effect_changes: bool,
    pub cache_dir: Option<PathBuf>,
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
    pub allow_effects: Vec<String>,
    pub allow_macros: bool,
    pub accept_effect_changes: bool,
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
    pub accept_effect_changes: bool,
    pub cache_dir: Option<PathBuf>,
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
    pub cache_dir: Option<PathBuf>,
    pub no_cache: bool,
}

impl Default for CleanOpts {
    fn default() -> Self {
        Self {
            path: PathBuf::from("."),
            deps: false,
            all: false,
            cache_dir: None,
            no_cache: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestOpts {
    pub path: PathBuf,
    pub package: Option<String>,
    pub filter: Option<String>,
    pub locked: bool,
    pub offline: bool,
    pub step_budget: Option<usize>,
    pub max_frames: Option<usize>,
    pub json: bool,
    pub cache_dir: Option<PathBuf>,
    pub no_cache: bool,
}

impl Default for TestOpts {
    fn default() -> Self {
        Self {
            path: PathBuf::from("."),
            package: None,
            filter: None,
            locked: false,
            offline: false,
            step_budget: None,
            max_frames: None,
            json: false,
            cache_dir: None,
            no_cache: false,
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
    /// Check a standalone `.kk` file in the context of the package at `DIR` (`--in-package DIR`)
    pub in_package: Option<PathBuf>,
    /// Optional external persistent cache root (`--cache-dir DIR`)
    pub cache_dir: Option<PathBuf>,
    /// Disable reading and writing the persistent cache (`--no-cache`)
    pub no_cache: bool,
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
            in_package: None,
            cache_dir: None,
            no_cache: false,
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
    pub forbid_root: bool,
    pub allow_exec: Vec<String>,
    pub allow_exec_interactive: Vec<String>,
    pub allow_exec_env: Vec<String>,
    pub allow_exec_env_override: Vec<String>,
    pub allow_env: Vec<String>,
    pub allow_tcp: Vec<(String, u16)>,
    pub allow_clock: Option<bool>,
    pub allow_mktemp: Option<bool>,
    pub allow_term: bool,
    pub allow_ro_dir: bool,
    pub allow_rw_dir: bool,
    pub allow_shell: bool,
    pub allow_par: bool,
    pub max_par_threads: Option<usize>,
    pub trust_manifest_caps: bool,
    pub max_io_bytes: Option<usize>,
    pub step_budget: Option<usize>,
    pub memory_budget: Option<usize>,
    pub max_frames: Option<usize>,
    pub exec_timeout_ms: Option<u64>,
    pub cache_dir: Option<PathBuf>,
    pub no_cache: bool,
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
            forbid_root: false,
            allow_exec: Vec::new(),
            allow_exec_interactive: Vec::new(),
            allow_exec_env: Vec::new(),
            allow_exec_env_override: Vec::new(),
            allow_env: Vec::new(),
            allow_tcp: Vec::new(),
            allow_clock: None,
            allow_mktemp: None,
            allow_term: false,
            allow_ro_dir: false,
            allow_rw_dir: false,
            allow_shell: false,
            allow_par: false,
            max_par_threads: None,
            trust_manifest_caps: false,
            max_io_bytes: None,
            step_budget: None,
            memory_budget: None,
            max_frames: None,
            exec_timeout_ms: None,
            cache_dir: None,
            no_cache: false,
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum ProfileSort {
    #[default]
    Backtracks,
    Steps,
    Alloc,
    Calls,
}

impl ProfileSort {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "backtracks" | "backtrack" => Ok(ProfileSort::Backtracks),
            "steps" => Ok(ProfileSort::Steps),
            "alloc" => Ok(ProfileSort::Alloc),
            "calls" | "enters" => Ok(ProfileSort::Calls),
            other => Err(format!(
                "Unknown `--sort` value `{}` (expected `steps`, `alloc`, `backtracks`, or `calls`)",
                other
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            ProfileSort::Backtracks => "backtracks",
            ProfileSort::Steps => "steps",
            ProfileSort::Alloc => "alloc",
            ProfileSort::Calls => "calls",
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
    pub dfa_report: bool,
    pub explain_dfa: bool,
    pub verify_dfa: bool,
    pub flamegraph: bool,
    pub sort: ProfileSort,
    pub highlight: Option<String>,
    pub breaks: Vec<String>,
    pub break_fail: bool,
    pub ignores: Vec<String>,
    pub max_steps: Option<usize>,
    pub max_depth: Option<usize>,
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
    /// Allowlisted host environment variable keys inherited read-only by `Exec-Proc` / `Exec-Interactive`
    pub allow_exec_env: Vec<String>,
    /// Allowlisted guest environment variable keys permitted to be overridden in `Exec-Proc` / `Exec-Interactive` `env` maps
    pub allow_exec_env_override: Vec<String>,
    /// Jailed read-only directory capabilities (`--ro-dir [NAME=]PATH`)
    pub ro_dirs: Vec<(Option<String>, PathBuf)>,
    /// Jailed read-write directory capabilities (`--rw-dir [NAME=]PATH`)
    pub rw_dirs: Vec<(Option<String>, PathBuf)>,
    /// Explicitly grant OS CSPRNG (`Csprng-Bytes`)
    pub allow_csprng: bool,
    /// Explicitly grant `Os-Uid` / `Os-Umask` inspection (procfs on Linux, shell-free `ps`/`id` on other Unix)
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
    /// Optional per-operation I/O byte cap for stdin, `Dir-Cap`, mktemp, and subprocess output (`--max-io-bytes N`)
    pub max_io_bytes: Option<usize>,
    /// Optional VM instruction step budget override (`--step-budget N`)
    pub step_budget: Option<usize>,
    /// Optional VM cumulative heap memory budget override in bytes (`--memory-budget N`)
    pub memory_budget: Option<usize>,
    /// Optional VM call-stack frame limit override (`--max-frames N`)
    pub max_frames: Option<usize>,
    /// Optional wall-clock subprocess timeout in milliseconds (`--exec-timeout-ms MS`)
    pub exec_timeout_ms: Option<u64>,
    /// Optional external persistent bytecode cache root (`--cache-dir DIR`)
    pub cache_dir: Option<PathBuf>,
    /// Disable reading and writing the persistent bytecode cache (`--no-cache`)
    pub no_cache: bool,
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
            allow_exec_env_override: Vec::new(),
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
            max_io_bytes: None,
            step_budget: None,
            memory_budget: None,
            max_frames: None,
            exec_timeout_ms: None,
            cache_dir: None,
            no_cache: false,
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
    add NAME (--path DIR | --git URL [--rev SHA | --ref REF]) [--allow-effect NAME]... [--allow-macros] [--accept-effect-changes] [--dev] [-p PKG] [--offline] [PATH]
                                             Adds a local or commit-pinned git dependency (pure and macro-free by default unless granted)
    update [DEP] [--ref REF] [--accept-effect-changes] [-p PKG] [--cache-dir DIR] [PATH]
                                             Resolves git refs to pinned 40-hex SHAs, diffs dep effects, & refreshes Umibudo.lock
    tree [-p PKG] [--dev] [--locked] [--offline] [PATH]
                                             Prints the resolved dependency tree
    clean [--deps | --all] [--cache-dir DIR | --no-cache] [PATH]
                                             Removes persistent cache (and optionally `.umibudo/deps/`)
    fetch [--locked] [--offline] [--cache-dir DIR] [PATH]
                                             Fetches pinned dependencies and verifies/writes Umibudo.lock
    lock [--accept-effect-changes] [--offline] [--cache-dir DIR] [PATH]
                                             Resolves workspace dependencies, diffs dep effects, & writes Umibudo.lock
    check [-p PKG] [--in-package DIR] [--tests] [--json] [--strict-effects] [--locked] [--offline] [--cache-dir DIR | --no-cache] [PATH]
                                             Statically type-checks a `.kk` file, package, or workspace
    fmt [--check] [PATH]                     Formats `.kk` and `.ii` files in canonical style
    doc [-p PKG] [-o, --output FILE] [PATH]  Generates Markdown docs from `;;;`/`;;;;` comments & signatures
    test [-p PKG] [-k, --filter PAT] [--step-budget N] [--max-frames N] [--json] [--locked] [--offline] [--cache-dir DIR | --no-cache] [PATH] [FILTER]
                                             Runs tests & doctests (with `[dev-dependencies]` isolated)
    run [RUN-OPTIONS] [PATH] [-- ARGS...]    Runs a `.kk` file, `.kkb` bytecode, or package target (`--bin`/`--example`)
    build [BUILD-OPTIONS] [PATH]             Builds a least-privilege standalone binary (`--profile`, `-o`, `--bytecode`, `--emit-rust`, `--no-typecheck`)
    repl [--sandbox | --allow-shell]         Starts an interactive REPL with condition debugging
    lsp                                      Starts the Language Server Protocol server on stdio
    debug-grammar [OPTS] FILE GRAMMAR RULE [INPUT]
                                             Debugs a grammar (--input-file, --why, --profile, --sort, --trace, --flamegraph, --dfa-report, --explain-dfa, --verify-dfa, --highlight, --json, --break, --break-fail, --ignore, --max-steps, --max-depth)

TARGET & WORKSPACE OPTIONS (`run`, `build`, `check`, `test`, `tree`, `add`, `update`, `doc`):
    -p, --package PKG                Select a workspace member package
    --bin NAME                       Select binary target (`src/bin/<name>.kk`, `src/bin/<name>/main.kk`, `[[bin]]`)
    --example NAME                   Select example target (`examples/<name>.kk`, `examples/<name>/main.kk`)
    --locked                         Require an existing, up-to-date `Umibudo.lock`
    --offline                        Forbid network git fetches (use `.umibudo/deps/` cache only)
    --in-package DIR                 (`check`) Type-check a single `.kk` file inside the package at `DIR`
    --cache-dir DIR                  Store/clean persistent cache under `DIR` (overrides `KK_CACHE_DIR` / `XDG_CACHE_HOME`)
    --no-cache                       Disable reading and writing the persistent cache

BUILD PROFILE OPTIONS (`kk build`):
    --profile pure|sandbox|cli|script
                                     Select standalone runtime capability profile (default: `cli`, no ambient shell or term)
    --no-typecheck                   Skip static type checking when compiling bytecode
    --forbid-root                    Refuse execution in built binary when real, effective, saved, or fs UID is 0
    --allow-exec PROG[,PROG...]      Allowlist shell-free executables (`Exec-Proc`, `Exec-Proc-Batch[-Opts]`, `Exec`) for built binary
    --allow-exec-interactive PROG[,PROG...]
                                     Allowlist stdio-inheriting executables for built binary
    --allow-exec-env KEY[,KEY...]    Forward allowlisted host env vars read-only to built binary subprocesses
    --allow-exec-env-override KEY[,KEY...]
                                     Allow explicit guest `Proc-Req.env` overrides for operational vars (e.g. `CARGO_TARGET_DIR`, `RUSTC`, `RUSTFLAGS`, `PATH`) in built binary
    --exec-timeout-ms MS             Set wall-clock subprocess timeout in milliseconds for built binary
    --allow-env KEY[,KEY...]         Allowlist environment variables (`Read-Env`, `Read-All-Env`) for built binary
    --allow-tcp HOST:PORT[,...]      Allowlist outbound TCP endpoints for built binary
    --allow-clock / --no-clock       Enable or disable wall/monotonic clock in built binary
    --allow-mktemp / --no-mktemp     Enable or disable temp dir creation in built binary
    --allow-term                     Enable POSIX terminal/TUI driver (`Term-*`) in built binary
    --allow-ro-dir                   Permit runtime `--ro-dir [NAME=]PATH` flags on built binary
    --allow-rw-dir                   Permit runtime `--rw-dir [NAME=]PATH` flags on built binary
    --allow-shell                    Explicitly opt in to `Exec-Shell` in built binary
    --allow-par                      Grant multi-core pure data parallelism (`std.par`) in built binary
    --max-par-threads N              Cap worker threads for `std.par` in built binary
    --trust-manifest-caps            Explicitly opt in to `[build]` / `[[bin]]` capability grants from `Umibudo.toml`
    --max-io-bytes BYTES             Set per-operation I/O byte cap in built binary (default: 4 MiB)
    --step-budget N                  Set VM instruction step budget in built binary
    --memory-budget BYTES            Set VM heap memory budget in built binary
    --max-frames N                   Set VM call-stack frame limit in built binary

RUN OPTIONS (`kk run`):
    --sandbox                        Bounded steps/memory/frames/io, no shell/exec/rw-dir/mktemp/tcp/env/term/csprng/uid/pid/cwd/which/clock/par/cache-dir, no user macros
    --allow-shell                    Grant `Exec-Shell`, `Exec`, `Exec-Proc`, `Exec-Interactive`
    --forbid-root                    Refuse execution when real, effective, saved, or fs UID is 0
    --forbid-shell                   Explicitly forbid `Exec-Shell`
    --forbid-net                     Explicitly forbid TCP network effects and git fetches
    --allow-exec PROG[,PROG...]      Allowlist executables for shell-free `Exec-Proc` / `Exec-Proc-Batch[-Opts]` / `Exec`
    --allow-exec-interactive PROG[,PROG...]
                                     Allowlist executables for stdio-inheriting `Exec-Interactive`
    --allow-exec-env KEY[,KEY...]    Forward allowlisted host env vars read-only to `Exec-Proc` / `Exec-Interactive`
    --allow-exec-env-override KEY[,KEY...]
                                     Allow explicit guest `Proc-Req.env` overrides for operational vars (e.g. `CARGO_TARGET_DIR`, `RUSTC`, `RUSTFLAGS`, `PATH`)
    --exec-timeout-ms MS             Set wall-clock subprocess timeout in milliseconds
    --ro-dir [NAME=]PATH             Register jailed read-only `Dir-Cap` for `std.os.dir-cap` (default name: `ro-dir`)
    --rw-dir [NAME=]PATH             Register jailed read-write `Dir-Cap` for `std.os.dir-cap` (default name: `rw-dir`)
    --allow-csprng                   Grant OS CSPRNG (`Csprng-Bytes`)
    --allow-uid                      Grant `Os-Uid` and `Os-Umask` (procfs on Linux, shell-free `ps`/`id` on other Unix)
    --allow-mktemp DIR               Grant atomic `0o700` `Fs-Mktemp-Dir` under `DIR`
    --allow-env KEY[,KEY...]         Allowlist environment variable names for `Read-Env` / `Read-All-Env`
    --allow-clock                    Grant `Clock-Now`, `Clock-Monotonic`, and bounded `Clock-Sleep`
    --allow-tcp HOST:PORT[,...]      Allowlist outbound TCP `(host, port)` endpoints
    --allow-stdin                    Grant bounded stdin (`Read-Line`, `Read-Stdin`, `Read-Stdin-Bytes`, `Read-Password`, `Read-Password-Secret`)
    --allow-term                     Grant POSIX terminal/TUI driver (`Term-*`)
    --allow-pid                      Grant process ID inspection (`Os-Pid`)
    --allow-cwd                      Grant current working directory lookup (`Os-Cwd`)
    --allow-which                    Grant `PATH` executable lookup (`Os-Which`)
    --allow-par                      Grant multi-core pure data parallelism (`std.par`)
    --max-par-threads N              Cap worker threads for `std.par`
    --max-io-bytes BYTES             Set per-operation I/O byte cap for stdin, dirs, mktemp, and exec output (default: 4 MiB)
    --step-budget N                  Set VM instruction step budget
    --memory-budget BYTES            Set VM cumulative heap memory budget in bytes
    --max-frames N                   Set VM call-stack frame limit
    --cache-dir DIR                  Store package bytecode cache under `DIR` (overrides `KK_CACHE_DIR` / `XDG_CACHE_HOME`)
    --no-cache                       Disable reading and writing the persistent package bytecode cache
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

/// Splits `--flag=value` into `("--flag", Some("value"))`; leaves bare flags,
/// short flags (including `-p=foo`), and positional arguments as `(arg, None)`.
fn split_long_flag(arg: &str) -> (&str, Option<&str>) {
    if arg.starts_with("--") {
        if let Some((flag, val)) = arg.split_once('=') {
            return (flag, Some(val));
        }
    }
    (arg, None)
}

fn flag_label(flag: &str, inline: Option<&str>) -> String {
    if inline.is_some() {
        format!("{}=", flag)
    } else {
        flag.to_string()
    }
}

fn resolve_default_path(path: Option<String>) -> Result<PathBuf, String> {
    package_dir(OsStr::new(path.as_deref().unwrap_or("."))).map_err(|e| e.to_string())
}

/// Cursor over a subcommand's CLI arguments providing uniform `--flag value` /
/// `--flag=value` extraction and positional-path helpers.
struct ArgParser<'a> {
    cmd: &'a str,
    args: &'a [String],
    i: usize,
}

impl<'a> ArgParser<'a> {
    fn new(cmd: &'a str, args: &'a [String]) -> Self {
        Self { cmd, args, i: 0 }
    }

    fn next(&mut self) -> Option<&'a str> {
        let arg = self.args.get(self.i)?;
        self.i += 1;
        Some(arg.as_str())
    }

    fn rest(&mut self) -> &'a [String] {
        let tail = &self.args[self.i..];
        self.i = self.args.len();
        tail
    }

    fn val(&mut self, inline: Option<&'a str>, missing_err: &str) -> Result<&'a str, String> {
        match inline {
            Some(val) => Ok(val),
            None => self.next().ok_or_else(|| missing_err.to_string()),
        }
    }

    fn nonempty(
        &mut self,
        inline: Option<&'a str>,
        flag: &str,
        missing_err: &str,
    ) -> Result<String, String> {
        let val = self.val(inline, missing_err)?;
        parse_nonempty_flag_value(self.cmd, &flag_label(flag, inline), val)
    }

    fn package(&mut self, inline: Option<&'a str>) -> Result<String, String> {
        let msg = format!(
            "Expected package name after `-p` / `--package` for `kk {}`",
            self.cmd
        );
        self.nonempty(inline, "--package", &msg)
    }

    fn positive_usize(&mut self, inline: Option<&'a str>, flag: &str) -> Result<usize, String> {
        let msg = format!("Expected positive integer after `{}`", flag);
        let raw = self.val(inline, &msg)?;
        parse_positive_usize(flag, raw)
    }

    fn positive_u64(&mut self, inline: Option<&'a str>, flag: &str) -> Result<u64, String> {
        let msg = format!("Expected positive integer after `{}`", flag);
        let raw = self.val(inline, &msg)?;
        parse_positive_u64(flag, raw)
    }

    fn parse_dir_no_parent(
        &mut self,
        inline: Option<&'a str>,
        flag: &str,
        slot: &mut Option<PathBuf>,
    ) -> Result<(), String> {
        if slot.is_some() {
            return Err(format!("Duplicate `{}` flag on `kk {}`", flag, self.cmd));
        }
        let msg = format!("Expected a directory path after `{}`", flag);
        let val = self.val(inline, &msg)?;
        if val.is_empty() || val.bytes().any(|b| b == 0) {
            return Err(format!(
                "Expected a valid non-empty directory path after `{}`",
                flag_label(flag, inline)
            ));
        }
        let dir = PathBuf::from(val);
        if dir.components().any(|c| matches!(c, Component::ParentDir)) {
            return Err(format!(
                "Invalid directory '{}' for `{}`: parent directory traversal (`..`) is forbidden",
                dir.display(),
                flag
            ));
        }
        *slot = Some(dir);
        Ok(())
    }

    fn set_path(
        &self,
        slot: &mut Option<String>,
        arg: &str,
        positional_word: bool,
    ) -> Result<(), String> {
        if slot.is_some() {
            let kind = if positional_word {
                "positional argument"
            } else {
                "argument"
            };
            return Err(format!(
                "Unexpected extra {} `{}` for `kk {}`",
                kind, arg, self.cmd
            ));
        }
        *slot = Some(arg.to_string());
        Ok(())
    }

    fn take_single_rest(
        &mut self,
        slot: &mut Option<String>,
        positional_word: bool,
    ) -> Result<(), String> {
        for p in self.rest() {
            self.set_path(slot, p, positional_word)?;
        }
        Ok(())
    }

    fn unknown<T>(&self, arg: &str) -> Result<T, String> {
        Err(format!("Unknown flag `{}` for `kk {}`", arg, self.cmd))
    }
}

/// Mutable view over the workspace, target, capability, and budget flags shared
/// identically by `kk run` and `kk build`.
struct SharedExecCaps<'a> {
    target_noun: &'a str,
    locked: &'a mut bool,
    offline: &'a mut bool,
    package: &'a mut Option<String>,
    bin: &'a mut Option<String>,
    example: &'a mut Option<String>,
    forbid_root: &'a mut bool,
    allow_shell: &'a mut bool,
    allow_exec: &'a mut Vec<String>,
    allow_exec_interactive: &'a mut Vec<String>,
    allow_exec_env: &'a mut Vec<String>,
    allow_exec_env_override: &'a mut Vec<String>,
    allow_env: &'a mut Vec<String>,
    allow_tcp: &'a mut Vec<(String, u16)>,
    max_io_bytes: &'a mut Option<usize>,
    step_budget: &'a mut Option<usize>,
    memory_budget: &'a mut Option<usize>,
    exec_timeout_ms: &'a mut Option<u64>,
}

impl SharedExecCaps<'_> {
    fn try_parse<'a>(
        &mut self,
        p: &mut ArgParser<'a>,
        flag: &str,
        inline: Option<&'a str>,
    ) -> Result<bool, String> {
        match (flag, inline) {
            ("--locked", None) => *self.locked = true,
            ("--offline", None) => *self.offline = true,
            ("--forbid-root", None) => *self.forbid_root = true,
            ("--allow-shell", None) => *self.allow_shell = true,
            ("-p" | "--package", v) => *self.package = Some(p.package(v)?),
            ("--bin", v) => {
                let msg = format!(
                    "Expected binary{} name after `--bin` for `kk {}`",
                    self.target_noun, p.cmd
                );
                *self.bin = Some(p.nonempty(v, "--bin", &msg)?);
            }
            ("--example", v) => {
                let msg = format!(
                    "Expected example{} name after `--example` for `kk {}`",
                    self.target_noun, p.cmd
                );
                *self.example = Some(p.nonempty(v, "--example", &msg)?);
            }
            ("--allow-exec", v) => push_allow_exec(
                self.allow_exec,
                p.val(v, "Expected executable name(s) after `--allow-exec`")?,
            )?,
            ("--allow-exec-interactive", v) => push_allow_exec_with_flag(
                "--allow-exec-interactive",
                self.allow_exec_interactive,
                p.val(
                    v,
                    "Expected executable name(s) after `--allow-exec-interactive`",
                )?,
            )?,
            ("--allow-exec-env", v) => push_allow_exec_env_with_flag(
                "--allow-exec-env",
                self.allow_exec_env,
                p.val(
                    v,
                    "Expected environment variable key(s) after `--allow-exec-env`",
                )?,
            )?,
            ("--allow-exec-env-override", v) => push_allow_exec_env_with_flag(
                "--allow-exec-env-override",
                self.allow_exec_env_override,
                p.val(
                    v,
                    "Expected environment variable key(s) after `--allow-exec-env-override`",
                )?,
            )?,
            ("--allow-env", v) => push_allow_env(
                self.allow_env,
                p.val(
                    v,
                    "Expected environment variable name(s) after `--allow-env`",
                )?,
            )?,
            ("--allow-tcp", v) => push_allow_tcp(
                self.allow_tcp,
                p.val(v, "Expected `HOST:PORT` endpoint(s) after `--allow-tcp`")?,
            )?,
            ("--max-io-bytes", v) => {
                let bytes = p.positive_usize(v, "--max-io-bytes")?;
                if bytes > MAX_CLI_IO_BYTES {
                    return Err(format!(
                        "`--max-io-bytes` must be between 1 and {} bytes",
                        MAX_CLI_IO_BYTES
                    ));
                }
                *self.max_io_bytes = Some(bytes);
            }
            ("--step-budget", v) => *self.step_budget = Some(p.positive_usize(v, "--step-budget")?),
            ("--memory-budget", v) => {
                *self.memory_budget = Some(p.positive_usize(v, "--memory-budget")?);
            }
            ("--exec-timeout-ms", v) => {
                *self.exec_timeout_ms = Some(p.positive_u64(v, "--exec-timeout-ms")?);
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
}

impl RunOpts {
    fn shared_caps(&mut self) -> SharedExecCaps<'_> {
        SharedExecCaps {
            target_noun: " target",
            locked: &mut self.locked,
            offline: &mut self.offline,
            package: &mut self.package,
            bin: &mut self.bin,
            example: &mut self.example,
            forbid_root: &mut self.forbid_root,
            allow_shell: &mut self.allow_shell,
            allow_exec: &mut self.allow_exec,
            allow_exec_interactive: &mut self.allow_exec_interactive,
            allow_exec_env: &mut self.allow_exec_env,
            allow_exec_env_override: &mut self.allow_exec_env_override,
            allow_env: &mut self.allow_env,
            allow_tcp: &mut self.allow_tcp,
            max_io_bytes: &mut self.max_io_bytes,
            step_budget: &mut self.step_budget,
            memory_budget: &mut self.memory_budget,
            exec_timeout_ms: &mut self.exec_timeout_ms,
        }
    }
}

impl BuildOpts {
    fn shared_caps(&mut self) -> SharedExecCaps<'_> {
        SharedExecCaps {
            target_noun: "",
            locked: &mut self.locked,
            offline: &mut self.offline,
            package: &mut self.package,
            bin: &mut self.bin,
            example: &mut self.example,
            forbid_root: &mut self.forbid_root,
            allow_shell: &mut self.allow_shell,
            allow_exec: &mut self.allow_exec,
            allow_exec_interactive: &mut self.allow_exec_interactive,
            allow_exec_env: &mut self.allow_exec_env,
            allow_exec_env_override: &mut self.allow_exec_env_override,
            allow_env: &mut self.allow_env,
            allow_tcp: &mut self.allow_tcp,
            max_io_bytes: &mut self.max_io_bytes,
            step_budget: &mut self.step_budget,
            memory_budget: &mut self.memory_budget,
            exec_timeout_ms: &mut self.exec_timeout_ms,
        }
    }
}

fn parse_debug_grammar(args: &[String]) -> Result<Cli, String> {
    let mut input_file: Option<PathBuf> = None;
    let mut why = false;
    let mut profile = false;
    let mut trace = false;
    let mut json = false;
    let mut dfa_report = false;
    let mut explain_dfa = false;
    let mut verify_dfa = false;
    let mut flamegraph = false;
    let mut sort = ProfileSort::default();
    let mut highlight: Option<String> = None;
    let mut breaks: Vec<String> = Vec::new();
    let mut break_fail = false;
    let mut ignores: Vec<String> = Vec::new();
    let mut max_steps: Option<usize> = None;
    let mut max_depth: Option<usize> = None;
    let mut positionals: Vec<String> = Vec::new();
    let mut p = ArgParser::new("debug-grammar", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--why", None) => why = true,
            ("--profile", None) => profile = true,
            ("--trace", None) => trace = true,
            ("--json", None) => json = true,
            ("--dfa-report", None) => dfa_report = true,
            ("--explain-dfa", None) => explain_dfa = true,
            ("--verify-dfa", None) => verify_dfa = true,
            ("--flamegraph", None) => flamegraph = true,
            ("--break-fail", None) => break_fail = true,
            ("--sort", v) => {
                let raw = p
                    .val(
                        v,
                        "`--sort` requires a key (`steps`, `alloc`, `backtracks`, or `calls`)",
                    )?
                    .trim();
                sort = ProfileSort::parse(raw)?;
            }
            ("--highlight", v) => {
                let rule = p.val(v, "`--highlight` requires a token rule name")?.trim();
                if rule.is_empty() {
                    return Err(format!(
                        "`{}` requires a non-empty token rule name",
                        flag_label("--highlight", v)
                    ));
                }
                highlight = Some(rule.to_string());
            }
            ("--break", v) => {
                let spec = p.val(
                    v,
                    "`--break` requires a rule name or conditional breakpoint spec",
                )?;
                if spec.trim().is_empty() {
                    return Err(format!(
                        "`{}` requires a non-empty breakpoint spec",
                        flag_label("--break", v)
                    ));
                }
                breaks.push(spec.to_string());
            }
            ("--ignore", v) => {
                let rule = p.val(v, "`--ignore` requires a rule name")?.trim();
                if rule.is_empty() {
                    return Err(format!(
                        "`{}` requires a non-empty rule name",
                        flag_label("--ignore", v)
                    ));
                }
                ignores.push(rule.to_string());
            }
            ("--max-steps", v) => {
                let raw = p.val(v, "`--max-steps` requires a positive integer")?;
                let label = flag_label("--max-steps", v);
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid `{}` value `{}`", label, raw))?;
                if parsed == 0 || parsed > 50_000_000 {
                    return Err(format!("`{}` must be between 1 and 50000000", label));
                }
                max_steps = Some(parsed);
            }
            ("--max-depth", v) => {
                let raw = p.val(v, "`--max-depth` requires a positive integer")?;
                let label = flag_label("--max-depth", v);
                let parsed = raw
                    .parse::<usize>()
                    .map_err(|_| format!("Invalid `{}` value `{}`", label, raw))?;
                if parsed == 0 || parsed > 4096 {
                    return Err(format!("`{}` must be between 1 and 4096", label));
                }
                max_depth = Some(parsed);
            }
            ("--input-file", v) => {
                let path = p.val(
                    v,
                    "`--input-file` requires a file path (or `-` for stdin)",
                )?;
                if v.is_some() && path.is_empty() {
                    return Err(
                        "`--input-file=` requires a non-empty path (or `-` for stdin)".to_string(),
                    );
                }
                input_file = Some(PathBuf::from(path));
            }
            ("--", None) => positionals.extend(p.rest().iter().cloned()),
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => positionals.push(arg.to_string()),
        }
    }

    if positionals.len() < 3 || positionals.len() > 4 {
        return Err(
            "Usage: `kk debug-grammar [--input-file PATH|-] [--why] [--profile] [--sort KEY] [--trace] [--flamegraph] [--dfa-report] [--explain-dfa] [--verify-dfa] [--highlight RULE] [--json] [--break SPEC] [--break-fail] [--ignore RULE] [--max-steps N] [--max-depth N] <file.kk> <grammar-expr> <start-rule> [input]`"
                .to_string(),
        );
    }
    if positionals.len() == 4 && input_file.is_some() {
        return Err(
            "Provide either positional `<input>` or `--input-file <path>`, not both".to_string(),
        );
    }
    let static_only = dfa_report
        && !why
        && !profile
        && !trace
        && !explain_dfa
        && !verify_dfa
        && !flamegraph
        && highlight.is_none();
    if positionals.len() == 3 && input_file.is_none() && !static_only {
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
        dfa_report,
        explain_dfa,
        verify_dfa,
        flamegraph,
        sort,
        highlight,
        breaks,
        break_fail,
        ignores,
        max_steps,
        max_depth,
    }))
}

fn parse_new(args: &[String]) -> Result<Cli, String> {
    let mut lib = false;
    let mut name: Option<String> = None;
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("new", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--lib", None) => lib = true,
            ("--name", v) => {
                let val = p.val(v, "Expected a package name after `--name` for `kk new`")?;
                if val.trim().is_empty() {
                    return Err(format!(
                        "Package name for `{}` cannot be empty",
                        flag_label("--name", v)
                    ));
                }
                name = Some(val.to_string());
            }
            ("--", None) => p.take_single_rest(&mut path, false)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => p.set_path(&mut path, arg, false)?,
        }
    }
    Ok(Cli::New(NewOpts {
        path: resolve_default_path(path)?,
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
    let mut p = ArgParser::new("init", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--lib", None) => lib = true,
            ("--name", v) => {
                name = Some(p.nonempty(
                    v,
                    "--name",
                    "Expected a package name after `--name` for `kk init`",
                )?);
            }
            ("--", None) => p.take_single_rest(&mut path, false)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => p.set_path(&mut path, arg, false)?,
        }
    }
    Ok(Cli::Init(InitOpts {
        path: resolve_default_path(path)?,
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
    let mut allow_effects: Vec<String> = Vec::new();
    let mut allow_macros = false;
    let mut accept_effect_changes = false;
    let mut dev = false;
    let mut package: Option<String> = None;
    let mut offline = false;
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("add", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--dev", None) => dev = true,
            ("--offline", None) => offline = true,
            ("--allow-macros", None) => allow_macros = true,
            ("--accept-effect-changes", None) => accept_effect_changes = true,
            ("--allow-effect", v) => {
                let eff = p.nonempty(
                    v,
                    "--allow-effect",
                    "Expected effect name after `--allow-effect` for `kk add`",
                )?;
                if !crate::manifest::is_valid_effect_name(&eff) {
                    return Err(format!(
                        "Invalid effect name `{}` for `--allow-effect` on `kk add`",
                        eff
                    ));
                }
                if !allow_effects.iter().any(|e| e == &eff) {
                    allow_effects.push(eff);
                }
            }
            ("--path", v) => {
                dep_path = Some(p.nonempty(
                    v,
                    "--path",
                    "Expected directory path after `--path` for `kk add`",
                )?);
            }
            ("--git", v) => {
                git = Some(p.nonempty(v, "--git", "Expected git URL after `--git` for `kk add`")?);
            }
            ("--rev", v) => {
                rev = Some(p.nonempty(
                    v,
                    "--rev",
                    "Expected 40-hex commit SHA after `--rev` for `kk add`",
                )?);
            }
            ("--ref", v) => {
                git_ref = Some(p.nonempty(
                    v,
                    "--ref",
                    "Expected git ref name after `--ref` for `kk add`",
                )?);
            }
            ("-p" | "--package", v) => package = Some(p.package(v)?),
            ("--", None) => {
                for pos in p.rest() {
                    if dep_name.is_none() {
                        dep_name = Some(parse_nonempty_flag_value("add", "NAME", pos)?);
                    } else {
                        p.set_path(&mut path, pos, false)?;
                    }
                }
            }
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => {
                if dep_name.is_none() {
                    dep_name = Some(parse_nonempty_flag_value("add", "NAME", arg)?);
                } else {
                    p.set_path(&mut path, arg, false)?;
                }
            }
        }
    }

    let dep_name = dep_name.ok_or_else(|| {
        "Usage: `kk add <name> (--path <dir> | --git <url> [--rev <sha> | --ref <ref>]) [--allow-effect <NAME>]... [--allow-macros] [--accept-effect-changes] [--dev] [-p <pkg>] [PATH]`"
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
    allow_effects.sort();
    Ok(Cli::Add(AddOpts {
        dep_name,
        dep_path,
        git,
        rev,
        git_ref,
        allow_effects,
        allow_macros,
        accept_effect_changes,
        dev,
        package,
        offline,
        path: resolve_default_path(path)?,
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
    let mut accept_effect_changes = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut positionals: Vec<String> = Vec::new();
    let mut p = ArgParser::new("update", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--offline", None) => offline = true,
            ("--accept-effect-changes", None) => accept_effect_changes = true,
            ("--cache-dir", v) => p.parse_dir_no_parent(v, "--cache-dir", &mut cache_dir)?,
            ("--dep", v) => {
                dep = Some(p.nonempty(
                    v,
                    "--dep",
                    "Expected dependency name after `--dep` for `kk update`",
                )?);
            }
            ("--ref", v) => {
                git_ref = Some(p.nonempty(
                    v,
                    "--ref",
                    "Expected git ref name after `--ref` for `kk update`",
                )?);
            }
            ("-p" | "--package", v) => package = Some(p.package(v)?),
            ("--", None) => positionals.extend(p.rest().iter().cloned()),
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => positionals.push(arg.to_string()),
        }
    }

    let path_str = match positionals.len() {
        0 => None,
        1 => {
            let pos = positionals.remove(0);
            if dep.is_some() || looks_like_filesystem_path(&pos) {
                Some(pos)
            } else {
                dep = Some(pos);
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
        _ => return Err("Too many positional arguments for `kk update`".to_string()),
    };

    Ok(Cli::Update(UpdateOpts {
        dep,
        git_ref,
        package,
        offline,
        accept_effect_changes,
        cache_dir,
        path: resolve_default_path(path_str)?,
    }))
}

fn parse_tree(args: &[String]) -> Result<Cli, String> {
    let mut package: Option<String> = None;
    let mut dev = false;
    let mut locked = false;
    let mut offline = false;
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("tree", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--dev", None) => dev = true,
            ("--locked", None) => locked = true,
            ("--offline", None) => offline = true,
            ("-p" | "--package", v) => package = Some(p.package(v)?),
            ("--", None) => p.take_single_rest(&mut path, false)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => p.set_path(&mut path, arg, false)?,
        }
    }
    Ok(Cli::Tree(TreeOpts {
        path: resolve_default_path(path)?,
        package,
        dev,
        locked,
        offline,
    }))
}

fn parse_clean(args: &[String]) -> Result<Cli, String> {
    let mut deps = false;
    let mut all = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut no_cache = false;
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("clean", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--deps", None) => deps = true,
            ("--all", None) => all = true,
            ("--no-cache", None) => no_cache = true,
            ("--cache-dir", v) => p.parse_dir_no_parent(v, "--cache-dir", &mut cache_dir)?,
            ("--", None) => p.take_single_rest(&mut path, false)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => p.set_path(&mut path, arg, false)?,
        }
    }
    if cache_dir.is_some() && no_cache {
        return Err("Cannot combine `--cache-dir` with `--no-cache` on `kk clean`".to_string());
    }
    Ok(Cli::Clean(CleanOpts {
        path: resolve_default_path(path)?,
        deps,
        all,
        cache_dir,
        no_cache,
    }))
}

fn parse_fetch(args: &[String]) -> Result<Cli, String> {
    let mut locked = false;
    let mut offline = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("fetch", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--locked", None) => locked = true,
            ("--offline", None) => offline = true,
            ("--cache-dir", v) => p.parse_dir_no_parent(v, "--cache-dir", &mut cache_dir)?,
            ("--", None) => p.take_single_rest(&mut path, true)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => p.set_path(&mut path, arg, true)?,
        }
    }
    Ok(Cli::Fetch(FetchOpts {
        path: resolve_default_path(path)?,
        locked,
        offline,
        cache_dir,
    }))
}

fn parse_lock(args: &[String]) -> Result<Cli, String> {
    let mut offline = false;
    let mut accept_effect_changes = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("lock", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--offline", None) => offline = true,
            ("--accept-effect-changes", None) => accept_effect_changes = true,
            ("--cache-dir", v) => p.parse_dir_no_parent(v, "--cache-dir", &mut cache_dir)?,
            ("--", None) => p.take_single_rest(&mut path, true)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => p.set_path(&mut path, arg, true)?,
        }
    }
    Ok(Cli::Lock(LockOpts {
        path: resolve_default_path(path)?,
        offline,
        accept_effect_changes,
        cache_dir,
    }))
}

fn parse_test(args: &[String]) -> Result<Cli, String> {
    let mut opts = TestOpts::default();
    let mut positionals: Vec<String> = Vec::new();
    let mut p = ArgParser::new("test", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--locked", None) => opts.locked = true,
            ("--offline", None) => opts.offline = true,
            ("--json", None) => opts.json = true,
            ("--no-cache", None) => opts.no_cache = true,
            ("--cache-dir", v) => p.parse_dir_no_parent(v, "--cache-dir", &mut opts.cache_dir)?,
            ("--step-budget", v) => {
                opts.step_budget = Some(p.positive_usize(v, "--step-budget")?);
            }
            ("--max-frames", v) => {
                opts.max_frames = Some(p.positive_usize(v, "--max-frames")?);
            }
            ("-p" | "--package", v) => opts.package = Some(p.package(v)?),
            ("-k" | "--filter", v) => {
                opts.filter = Some(p.nonempty(
                    v,
                    "--filter",
                    "Expected pattern after `--filter` for `kk test`",
                )?);
            }
            ("--", None) => positionals.extend(p.rest().iter().cloned()),
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => positionals.push(arg.to_string()),
        }
    }

    if opts.cache_dir.is_some() && opts.no_cache {
        return Err("Cannot combine `--cache-dir` with `--no-cache` on `kk test`".to_string());
    }

    let path_str = match positionals.len() {
        0 => None,
        1 => {
            let arg = positionals.remove(0);
            if opts.filter.is_some() || looks_like_filesystem_path(&arg) {
                Some(arg)
            } else {
                opts.filter = Some(arg);
                None
            }
        }
        2 => {
            if opts.filter.is_some() {
                return Err("Unexpected extra positional arguments for `kk test`".to_string());
            }
            let pos_path = positionals.remove(0);
            opts.filter = Some(positionals.remove(0));
            Some(pos_path)
        }
        _ => return Err("Too many positional arguments for `kk test`".to_string()),
    };

    opts.path = resolve_default_path(path_str)?;
    Ok(Cli::Test(opts))
}

fn parse_check(args: &[String]) -> Result<Cli, String> {
    let mut opts = CheckOpts::default();
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("check", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--json", None) => opts.json = true,
            ("--strict-effects", None) => opts.strict_effects = true,
            ("--tests", None) => opts.tests = true,
            ("--locked", None) => opts.locked = true,
            ("--offline", None) => opts.offline = true,
            ("--no-cache", None) => opts.no_cache = true,
            ("--cache-dir", v) => p.parse_dir_no_parent(v, "--cache-dir", &mut opts.cache_dir)?,
            ("--in-package", v) => {
                p.parse_dir_no_parent(v, "--in-package", &mut opts.in_package)?;
            }
            ("-p" | "--package", v) => opts.package = Some(p.package(v)?),
            ("--", None) => p.take_single_rest(&mut path, false)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => p.set_path(&mut path, arg, false)?,
        }
    }
    if opts.cache_dir.is_some() && opts.no_cache {
        return Err("Cannot combine `--cache-dir` with `--no-cache` on `kk check`".to_string());
    }
    opts.path = resolve_default_path(path)?;
    Ok(Cli::Check(opts))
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

pub(crate) fn parse_named_dir(flag: &str, raw: &str) -> Result<(Option<String>, PathBuf), String> {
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
                    "Expected a non-empty path after `{}=` in `{}`",
                    prefix, flag
                ));
            }
            return Ok((Some(prefix.to_string()), PathBuf::from(rest)));
        }
    }
    Ok((None, PathBuf::from(raw)))
}

fn push_allow_exec(dst: &mut Vec<String>, raw: &str) -> Result<(), String> {
    push_allow_exec_with_flag("--allow-exec", dst, raw)
}

fn push_allow_exec_with_flag(flag: &str, dst: &mut Vec<String>, raw: &str) -> Result<(), String> {
    if raw.is_empty() {
        return Err(format!("Expected at least one executable name for `{}`", flag));
    }
    if raw.bytes().any(|b| b == 0) {
        return Err(format!("Executable entry in `{}` contains NUL byte", flag));
    }
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            return Err(format!("Empty executable entry in `{}`", flag));
        }
        kikkoscript::host::validate_exec_program_spec(trimmed)
            .map_err(|err| format!("Invalid `{}` entry `{}`: {}", flag, trimmed, err))?;
        dst.push(trimmed.to_string());
    }
    Ok(())
}

fn push_allow_exec_env_with_flag(
    flag: &str,
    dst: &mut Vec<String>,
    raw: &str,
) -> Result<(), String> {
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
        validate_exec_env_key(trimmed)?;
        dst.push(trimmed.to_string());
    }
    Ok(())
}

fn push_allow_env(dst: &mut Vec<String>, raw: &str) -> Result<(), String> {
    if raw.is_empty() {
        return Err("Expected at least one value for `--allow-env`".to_string());
    }
    if raw.bytes().any(|b| b == 0) {
        return Err("Entry in `--allow-env` contains NUL byte".to_string());
    }
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            return Err("Empty entry in `--allow-env`".to_string());
        }
        validate_env_key(trimmed)?;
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

fn parse_positive_u64(flag: &str, raw: &str) -> Result<u64, String> {
    let val: u64 = raw
        .parse()
        .map_err(|_| format!("Expected positive integer for `{}`, got `{}`", flag, raw))?;
    if val == 0 || i64::try_from(val).is_err() {
        return Err(format!(
            "Value for `{}` must be between 1 and {}",
            flag,
            i64::MAX
        ));
    }
    Ok(val)
}

fn parse_run(args: &[String]) -> Result<Cli, String> {
    let mut opts = RunOpts::default();
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("run", args);
    while let Some(arg) = p.next() {
        let (flag, inline) = split_long_flag(arg);
        if opts.shared_caps().try_parse(&mut p, flag, inline)? {
            continue;
        }
        match (flag, inline) {
            ("--", None) => {
                for tail in p.rest() {
                    if path.is_none() {
                        if tail.bytes().any(|b| b == 0) {
                            return Err("Script path for `kk run` contains NUL byte".to_string());
                        }
                        path = Some(tail.clone());
                    } else {
                        opts.script_args.push(tail.clone());
                    }
                }
            }
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--sandbox", None) => opts.sandbox = true,
            ("--forbid-shell", None) => opts.forbid_shell = true,
            ("--forbid-net", None) => opts.forbid_net = true,
            ("--allow-csprng", None) => opts.allow_csprng = true,
            ("--allow-uid", None) => opts.allow_uid = true,
            ("--allow-clock", None) => opts.allow_clock = true,
            ("--allow-stdin", None) => opts.allow_stdin = true,
            ("--allow-term", None) => opts.allow_term = true,
            ("--allow-pid", None) => opts.allow_pid = true,
            ("--allow-cwd", None) => opts.allow_cwd = true,
            ("--allow-which", None) => opts.allow_which = true,
            ("--allow-par", None) => opts.allow_par = true,
            ("--max-par-threads", v) => {
                opts.max_par_threads = Some(p.positive_usize(v, "--max-par-threads")?);
            }
            ("--max-frames", v) => opts.max_frames = Some(p.positive_usize(v, "--max-frames")?),
            ("--ro-dir", v) => opts.ro_dirs.push(parse_named_dir(
                "--ro-dir",
                p.val(v, "Expected `[NAME=]PATH` after `--ro-dir`")?,
            )?),
            ("--rw-dir", v) => opts.rw_dirs.push(parse_named_dir(
                "--rw-dir",
                p.val(v, "Expected `[NAME=]PATH` after `--rw-dir`")?,
            )?),
            ("--allow-mktemp", v) => {
                if opts.allow_mktemp.is_some() {
                    return Err("Duplicate `--allow-mktemp` flag on `kk run`".to_string());
                }
                let val = p.val(v, "Expected a base directory path after `--allow-mktemp`")?;
                if val.is_empty() || val.bytes().any(|b| b == 0) {
                    return Err(format!(
                        "Expected a valid non-empty base directory path after `{}`",
                        flag_label("--allow-mktemp", v)
                    ));
                }
                opts.allow_mktemp = Some(PathBuf::from(val));
            }
            ("--no-cache", None) => opts.no_cache = true,
            ("--cache-dir", v) => p.parse_dir_no_parent(v, "--cache-dir", &mut opts.cache_dir)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => {
                if arg.bytes().any(|b| b == 0) {
                    return Err("Script path for `kk run` contains NUL byte".to_string());
                }
                p.set_path(&mut path, arg, false)?;
            }
        }
    }
    for (conflict, a, b) in [
        (opts.sandbox && opts.allow_shell, "--sandbox", "--allow-shell"),
        (
            opts.sandbox && !opts.allow_exec.is_empty(),
            "--sandbox",
            "--allow-exec",
        ),
        (
            opts.sandbox && !opts.allow_exec_interactive.is_empty(),
            "--sandbox",
            "--allow-exec-interactive",
        ),
        (
            opts.sandbox && !opts.allow_exec_env.is_empty(),
            "--sandbox",
            "--allow-exec-env",
        ),
        (
            opts.sandbox && !opts.allow_exec_env_override.is_empty(),
            "--sandbox",
            "--allow-exec-env-override",
        ),
        (
            opts.sandbox && !opts.rw_dirs.is_empty(),
            "--sandbox",
            "--rw-dir",
        ),
        (
            opts.sandbox && opts.allow_mktemp.is_some(),
            "--sandbox",
            "--allow-mktemp",
        ),
        (
            opts.sandbox && !opts.allow_tcp.is_empty(),
            "--sandbox",
            "--allow-tcp",
        ),
        (
            opts.sandbox && !opts.allow_env.is_empty(),
            "--sandbox",
            "--allow-env",
        ),
        (opts.sandbox && opts.allow_term, "--sandbox", "--allow-term"),
        (
            opts.sandbox && opts.allow_csprng,
            "--sandbox",
            "--allow-csprng",
        ),
        (opts.sandbox && opts.allow_uid, "--sandbox", "--allow-uid"),
        (opts.sandbox && opts.allow_pid, "--sandbox", "--allow-pid"),
        (opts.sandbox && opts.allow_cwd, "--sandbox", "--allow-cwd"),
        (
            opts.sandbox && opts.allow_which,
            "--sandbox",
            "--allow-which",
        ),
        (
            opts.sandbox && opts.allow_clock,
            "--sandbox",
            "--allow-clock",
        ),
        (opts.sandbox && opts.allow_par, "--sandbox", "--allow-par"),
        (
            opts.sandbox && opts.max_par_threads.is_some(),
            "--sandbox",
            "--max-par-threads",
        ),
        (
            opts.sandbox && opts.exec_timeout_ms.is_some(),
            "--sandbox",
            "--exec-timeout-ms",
        ),
        (
            opts.sandbox && opts.cache_dir.is_some(),
            "--sandbox",
            "--cache-dir",
        ),
        (
            opts.forbid_shell && opts.allow_shell,
            "--forbid-shell",
            "--allow-shell",
        ),
        (
            opts.allow_shell && !opts.allow_exec.is_empty(),
            "--allow-shell",
            "--allow-exec",
        ),
        (
            opts.allow_shell && !opts.allow_exec_interactive.is_empty(),
            "--allow-shell",
            "--allow-exec-interactive",
        ),
        (
            opts.forbid_net && !opts.allow_tcp.is_empty(),
            "--forbid-net",
            "--allow-tcp",
        ),
        (opts.bin.is_some() && opts.example.is_some(), "--bin", "--example"),
        (
            opts.cache_dir.is_some() && opts.no_cache,
            "--cache-dir",
            "--no-cache",
        ),
    ] {
        if conflict {
            return Err(format!("Cannot combine `{}` with `{}` on `kk run`", a, b));
        }
    }
    if opts.sandbox {
        if let Some(bytes) = opts.max_io_bytes {
            if bytes > kikkoscript::SANDBOX_MAX_READ_BYTES {
                return Err(format!(
                    "`--max-io-bytes` ({}) cannot exceed sandbox ceiling ({} bytes) under `--sandbox`",
                    bytes,
                    kikkoscript::SANDBOX_MAX_READ_BYTES
                ));
            }
        }
        if let Some(steps) = opts.step_budget {
            if steps > crate::run::CLI_SANDBOX_STEPS {
                return Err(format!(
                    "`--step-budget` ({}) cannot exceed sandbox ceiling ({}) under `--sandbox`",
                    steps,
                    crate::run::CLI_SANDBOX_STEPS
                ));
            }
        }
        if let Some(mem) = opts.memory_budget {
            if mem > kikkoscript::SANDBOX_MEMORY_BUDGET {
                return Err(format!(
                    "`--memory-budget` ({}) cannot exceed sandbox ceiling ({} bytes) under `--sandbox`",
                    mem,
                    kikkoscript::SANDBOX_MEMORY_BUDGET
                ));
            }
        }
        if let Some(frames) = opts.max_frames {
            if frames > kikkoscript::SANDBOX_MAX_FRAMES {
                return Err(format!(
                    "`--max-frames` ({}) cannot exceed sandbox ceiling ({}) under `--sandbox`",
                    frames,
                    kikkoscript::SANDBOX_MAX_FRAMES
                ));
            }
        }
    }
    opts.path = resolve_default_path(path)?;
    Ok(Cli::Run(opts))
}

fn parse_build(args: &[String]) -> Result<Cli, String> {
    let mut opts = BuildOpts::default();
    let mut mode: Option<BuildMode> = None;
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("build", args);
    while let Some(arg) = p.next() {
        let (flag, inline) = split_long_flag(arg);
        if opts.shared_caps().try_parse(&mut p, flag, inline)? {
            continue;
        }
        match (flag, inline) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("--bytecode", None) => match mode {
                Some(BuildMode::Bytecode) => {
                    return Err("Duplicate --bytecode flag on `kk build`".to_string());
                }
                Some(BuildMode::EmitRust) => {
                    return Err(
                        "Cannot combine --bytecode with --emit-rust on `kk build`".to_string(),
                    );
                }
                None | Some(BuildMode::Standalone) => mode = Some(BuildMode::Bytecode),
            },
            ("--emit-rust", None) => match mode {
                Some(BuildMode::EmitRust) => {
                    return Err("Duplicate --emit-rust flag on `kk build`".to_string());
                }
                Some(BuildMode::Bytecode) => {
                    return Err(
                        "Cannot combine --bytecode with --emit-rust on `kk build`".to_string(),
                    );
                }
                None | Some(BuildMode::Standalone) => mode = Some(BuildMode::EmitRust),
            },
            ("--no-typecheck", None) => opts.no_typecheck = true,
            ("--allow-clock", None) => opts.allow_clock = Some(true),
            ("--no-clock", None) => opts.allow_clock = Some(false),
            ("--allow-mktemp", None) => opts.allow_mktemp = Some(true),
            ("--no-mktemp", None) => opts.allow_mktemp = Some(false),
            ("--allow-term", None) => opts.allow_term = true,
            ("--allow-ro-dir", None) => opts.allow_ro_dir = true,
            ("--allow-rw-dir", None) => opts.allow_rw_dir = true,
            ("--allow-par", None) => opts.allow_par = true,
            ("--max-par-threads", v) => {
                opts.max_par_threads = Some(p.positive_usize(v, "--max-par-threads")?);
            }
            ("--max-frames", v) => {
                opts.max_frames = Some(p.positive_usize(v, "--max-frames")?);
            }
            ("--no-cache", None) => opts.no_cache = true,
            ("--cache-dir", v) => p.parse_dir_no_parent(v, "--cache-dir", &mut opts.cache_dir)?,
            ("--trust-manifest-caps", None) => opts.trust_manifest_caps = true,
            ("--profile", v) => {
                let val = p.val(
                    v,
                    "Expected profile (`pure`, `sandbox`, `cli`, or `script`) after `--profile`",
                )?;
                opts.profile = Some(parse_build_profile(val)?);
            }
            ("-o" | "--output", v) => {
                let val = p.val(
                    v,
                    "Expected an output path after `-o` / `--output` for `kk build`",
                )?;
                if val.is_empty() || val.bytes().any(|b| b == 0) {
                    let scope = if v.is_some() { "`--output=`" } else { "`kk build`" };
                    return Err(format!(
                        "Output path for {} cannot be empty or contain NUL",
                        scope
                    ));
                }
                opts.output = Some(PathBuf::from(val));
            }
            ("--", None) => {
                for pos in p.rest() {
                    if pos.bytes().any(|b| b == 0) {
                        return Err("Target path for `kk build` contains NUL byte".to_string());
                    }
                    p.set_path(&mut path, pos, false)?;
                }
            }
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => {
                if arg.bytes().any(|b| b == 0) {
                    return Err("Target path for `kk build` contains NUL byte".to_string());
                }
                p.set_path(&mut path, arg, false)?;
            }
        }
    }
    if opts.bin.is_some() && opts.example.is_some() {
        return Err("Cannot combine `--bin` with `--example` on `kk build`".to_string());
    }
    if opts.profile == Some(BuildProfile::Pure) {
        for (conflict, flag) in [
            (opts.trust_manifest_caps, "--trust-manifest-caps"),
            (opts.allow_shell, "--allow-shell"),
            (!opts.allow_exec.is_empty(), "--allow-exec"),
            (
                !opts.allow_exec_interactive.is_empty(),
                "--allow-exec-interactive",
            ),
            (!opts.allow_exec_env.is_empty(), "--allow-exec-env"),
            (
                !opts.allow_exec_env_override.is_empty(),
                "--allow-exec-env-override",
            ),
            (!opts.allow_env.is_empty(), "--allow-env"),
            (!opts.allow_tcp.is_empty(), "--allow-tcp"),
            (opts.allow_clock == Some(true), "--allow-clock"),
            (opts.allow_mktemp == Some(true), "--allow-mktemp"),
            (opts.allow_term, "--allow-term"),
            (opts.allow_ro_dir, "--allow-ro-dir"),
            (opts.allow_rw_dir, "--allow-rw-dir"),
            (opts.allow_par, "--allow-par"),
            (opts.max_par_threads.is_some(), "--max-par-threads"),
            (opts.exec_timeout_ms.is_some(), "--exec-timeout-ms"),
        ] {
            if conflict {
                return Err(format!(
                    "Cannot combine `--profile pure` with `{}` on `kk build`",
                    flag
                ));
            }
        }
    }
    if opts.cache_dir.is_some() && opts.no_cache {
        return Err("Cannot combine `--cache-dir` with `--no-cache` on `kk build`".to_string());
    }
    if opts.allow_shell && !opts.allow_exec.is_empty() {
        return Err("Cannot combine `--allow-shell` with `--allow-exec` on `kk build`".to_string());
    }
    if opts.allow_shell && !opts.allow_exec_interactive.is_empty() {
        return Err(
            "Cannot combine `--allow-shell` with `--allow-exec-interactive` on `kk build`"
                .to_string(),
        );
    }
    opts.mode = mode.unwrap_or(BuildMode::Standalone);
    opts.path = resolve_default_path(path)?;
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
            other => return Err(format!("Unexpected argument `{}` for `kk repl`", other)),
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
    let mut p = ArgParser::new("fmt", args);
    while let Some(arg) = p.next() {
        match arg {
            "-h" | "--help" => return Ok(Cli::Help),
            "--check" => check = true,
            "--" => p.take_single_rest(&mut path, false)?,
            s if s.starts_with('-') => return p.unknown(s),
            pos => p.set_path(&mut path, pos, false)?,
        }
    }
    Ok(Cli::Fmt(FmtOpts {
        check,
        path: resolve_default_path(path)?,
    }))
}

fn parse_doc(args: &[String]) -> Result<Cli, String> {
    let mut output: Option<PathBuf> = None;
    let mut package: Option<String> = None;
    let mut path: Option<String> = None;
    let mut p = ArgParser::new("doc", args);
    while let Some(arg) = p.next() {
        match split_long_flag(arg) {
            ("-h" | "--help", None) => return Ok(Cli::Help),
            ("-o" | "--output", v) => {
                let val = p.val(
                    v,
                    "Expected a file path after `-o` / `--output` for `kk doc`",
                )?;
                if val.is_empty() || val.bytes().any(|b| b == 0) {
                    return Err(format!(
                        "Output path for `{}` on `kk doc` cannot be empty or contain NUL",
                        flag_label("--output", v)
                    ));
                }
                output = Some(PathBuf::from(val));
            }
            ("-p" | "--package", v) => package = Some(p.package(v)?),
            ("--", None) => p.take_single_rest(&mut path, false)?,
            _ if arg.starts_with('-') => return p.unknown(arg),
            _ => p.set_path(&mut path, arg, false)?,
        }
    }
    Ok(Cli::Doc(DocOpts {
        path: resolve_default_path(path)?,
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
                cache_dir: None,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["lock", "--offline", "pkg"])).unwrap(),
            Cli::Lock(LockOpts {
                path: PathBuf::from("pkg"),
                offline: true,
                accept_effect_changes: false,
                cache_dir: None,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["lock", "--accept-effect-changes", "pkg"])).unwrap(),
            Cli::Lock(LockOpts {
                path: PathBuf::from("pkg"),
                offline: false,
                accept_effect_changes: true,
                cache_dir: None,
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
            Cli::parse_args(&s(&[
                "add",
                "util",
                "--path",
                "../util",
                "--allow-effect",
                "Read-Env",
                "--allow-effect=Clock-Now",
                "--allow-macros",
                "--accept-effect-changes",
                "--dev",
                "-p",
                "app",
                "ws"
            ]))
            .unwrap(),
            Cli::Add(AddOpts {
                dep_name: "util".to_string(),
                dep_path: Some("../util".to_string()),
                git: None,
                rev: None,
                git_ref: None,
                allow_effects: vec!["Clock-Now".to_string(), "Read-Env".to_string()],
                allow_macros: true,
                accept_effect_changes: true,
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
                allow_effects: Vec::new(),
                allow_macros: false,
                accept_effect_changes: false,
                dev: false,
                package: None,
                offline: false,
                path: package_dir(OsStr::new(".")).unwrap(),
            })
        );
        assert!(Cli::parse_args(&s(&["add", "x", "--path", "a", "--allow-effect", "bad_name"])).is_err());
        assert!(Cli::parse_args(&s(&["add", "x", "--path", "a", "--git", "https://e.org/a.git"])).is_err());
        assert!(Cli::parse_args(&s(&["add", "x", "--git", "https://e.org/a.git", "--rev", "abc", "--ref", "main"])).is_err());
        assert_eq!(
            Cli::parse_args(&s(&[
                "update",
                "util",
                "--ref=v2",
                "--accept-effect-changes",
                "-p",
                "app",
                "./ws"
            ]))
            .unwrap(),
            Cli::Update(UpdateOpts {
                dep: Some("util".to_string()),
                git_ref: Some("v2".to_string()),
                package: Some("app".to_string()),
                offline: false,
                accept_effect_changes: true,
                cache_dir: None,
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
                ..CleanOpts::default()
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
                ..TestOpts::default()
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
                ..TestOpts::default()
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
            Cli::parse_args(&s(&["run", "--cache-dir", "/tmp/kk-cache", "."])).unwrap(),
            Cli::Run(RunOpts {
                path: package_dir(OsStr::new(".")).unwrap(),
                cache_dir: Some(PathBuf::from("/tmp/kk-cache")),
                ..RunOpts::default()
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["run", "--cache-dir=/tmp/kk-cache2", "app.kk"])).unwrap(),
            Cli::Run(RunOpts {
                path: PathBuf::from("app.kk"),
                cache_dir: Some(PathBuf::from("/tmp/kk-cache2")),
                ..RunOpts::default()
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["run", "--no-cache", "app.kk"])).unwrap(),
            Cli::Run(RunOpts {
                path: PathBuf::from("app.kk"),
                no_cache: true,
                ..RunOpts::default()
            })
        );
        assert!(Cli::parse_args(&s(&["run", "--cache-dir=/tmp/c", "--no-cache", "."])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--no-cache", "--cache-dir", "/tmp/c", "."])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--cache-dir=", "."])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--cache-dir", "", "."])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--cache-dir", "/tmp/a\0b", "."])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--cache-dir", "../escape", "."])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--cache-dir=/tmp/a/../b", "."])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--cache-dir=/tmp/a", "--cache-dir=/tmp/b", "."])).is_err());
        assert!(Cli::parse_args(&s(&["run", "--cache-dir"])).is_err());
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
                ..CleanOpts::default()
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
                accept_effect_changes: false,
                cache_dir: None,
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
        assert!(Cli::parse_args(&s(&["doc", "-o", ""])).is_err());
        assert!(Cli::parse_args(&s(&["doc", "--output", ""])).is_err());
        assert!(Cli::parse_args(&s(&["doc", "--output="])).is_err());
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
                ..CheckOpts::default()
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
                dfa_report: false,
                explain_dfa: false,
                verify_dfa: false,
                flamegraph: false,
                sort: ProfileSort::Backtracks,
                highlight: None,
                breaks: vec!["paren if fail".to_string(), "expr @ 4".to_string()],
                break_fail: true,
                ignores: vec!["ws".to_string()],
                max_steps: Some(500_000),
                max_depth: None,
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&[
                "debug-grammar",
                "--dfa-report",
                "--explain-dfa",
                "--verify-dfa",
                "--flamegraph",
                "--profile",
                "--sort=steps",
                "--highlight",
                "tok",
                "--max-depth",
                "512",
                "--json",
                "g.kk",
                "Lang",
                "top",
                "abc",
            ]))
            .unwrap(),
            Cli::DebugGrammar(DebugGrammarOpts {
                path: PathBuf::from("g.kk"),
                grammar_expr: "Lang".to_string(),
                start_rule: "top".to_string(),
                input: Some("abc".to_string()),
                input_file: None,
                why: false,
                profile: true,
                trace: false,
                json: true,
                dfa_report: true,
                explain_dfa: true,
                verify_dfa: true,
                flamegraph: true,
                sort: ProfileSort::Steps,
                highlight: Some("tok".to_string()),
                breaks: Vec::new(),
                break_fail: false,
                ignores: Vec::new(),
                max_steps: None,
                max_depth: Some(512),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["debug-grammar", "--dfa-report", "g.kk", "Lang", "top"]))
                .unwrap(),
            Cli::DebugGrammar(DebugGrammarOpts {
                path: PathBuf::from("g.kk"),
                grammar_expr: "Lang".to_string(),
                start_rule: "top".to_string(),
                input: None,
                input_file: None,
                why: false,
                profile: false,
                trace: false,
                json: false,
                dfa_report: true,
                explain_dfa: false,
                verify_dfa: false,
                flamegraph: false,
                sort: ProfileSort::Backtracks,
                highlight: None,
                breaks: Vec::new(),
                break_fail: false,
                ignores: Vec::new(),
                max_steps: None,
                max_depth: None,
            })
        );
        assert!(Cli::parse_args(&s(&["debug-grammar", "--sort", "alloc", "--profile", "g.kk", "G", "top", "x"])).is_ok());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--sort=calls", "--profile", "g.kk", "G", "top", "x"])).is_ok());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--sort=bogus", "g.kk", "G", "top", "x"])).is_err());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--highlight=", "g.kk", "G", "top", "x"])).is_err());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--explain-dfa", "g.kk", "G", "top"])).is_err());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--max-steps=0", "g.kk", "G", "top", "x"])).is_err());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--max-depth=1", "g.kk", "G", "top", "x"])).is_ok());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--max-depth=4096", "g.kk", "G", "top", "x"])).is_ok());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--max-depth=0", "g.kk", "G", "top", "x"])).is_err());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--max-depth=4097", "g.kk", "G", "top", "x"])).is_err());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--max-depth=abc", "g.kk", "G", "top", "x"])).is_err());
        assert!(Cli::parse_args(&s(&["debug-grammar", "--break", "", "g.kk", "G", "top", "x"])).is_err());
    }

    #[test]
    fn sandbox_rejects_privileged_flags_and_allows_ro_dir() {
        // `--ro-dir` remains permitted under `--sandbox`.
        let ro_ok = Cli::parse_args(&s(&[
            "run",
            "--sandbox",
            "--ro-dir=repo=.",
            "--max-io-bytes=65536",
            "app.kk",
        ]))
        .expect("--sandbox with --ro-dir and --max-io-bytes must succeed");
        assert_eq!(
            ro_ok,
            Cli::Run(RunOpts {
                path: PathBuf::from("app.kk"),
                sandbox: true,
                ro_dirs: vec![(Some("repo".to_string()), PathBuf::from("."))],
                max_io_bytes: Some(65_536),
                ..RunOpts::default()
            })
        );

        let forbidden_cases: &[(&[&str], &str)] = &[
            (&["run", "--sandbox", "--allow-shell", "app.kk"], "--allow-shell"),
            (&["run", "--sandbox", "--allow-exec=cat", "app.kk"], "--allow-exec"),
            (
                &["run", "--sandbox", "--allow-exec-interactive=less", "app.kk"],
                "--allow-exec-interactive",
            ),
            (
                &["run", "--sandbox", "--allow-exec-env=LC_ALL", "app.kk"],
                "--allow-exec-env",
            ),
            (
                &[
                    "run",
                    "--sandbox",
                    "--allow-exec-env-override=CARGO_TARGET_DIR",
                    "app.kk",
                ],
                "--allow-exec-env-override",
            ),
            (&["run", "--sandbox", "--rw-dir=out=/tmp", "app.kk"], "--rw-dir"),
            (&["run", "--sandbox", "--allow-mktemp=/tmp", "app.kk"], "--allow-mktemp"),
            (
                &["run", "--sandbox", "--allow-tcp=127.0.0.1:443", "app.kk"],
                "--allow-tcp",
            ),
            (&["run", "--sandbox", "--allow-env=HOME", "app.kk"], "--allow-env"),
            (&["run", "--sandbox", "--allow-term", "app.kk"], "--allow-term"),
            (&["run", "--sandbox", "--allow-csprng", "app.kk"], "--allow-csprng"),
            (&["run", "--sandbox", "--allow-uid", "app.kk"], "--allow-uid"),
            (&["run", "--sandbox", "--allow-pid", "app.kk"], "--allow-pid"),
            (&["run", "--sandbox", "--allow-cwd", "app.kk"], "--allow-cwd"),
            (&["run", "--sandbox", "--allow-which", "app.kk"], "--allow-which"),
            (&["run", "--sandbox", "--allow-clock", "app.kk"], "--allow-clock"),
            (&["run", "--sandbox", "--allow-par", "app.kk"], "--allow-par"),
        ];
        for (argv, expected_flag) in forbidden_cases {
            let err = Cli::parse_args(&s(argv))
                .expect_err(&format!("--sandbox with {} must be rejected", expected_flag));
            assert!(
                err.contains("--sandbox") && err.contains(expected_flag),
                "unexpected error for {:?}: {}",
                argv,
                err
            );
        }

        // Sandbox budgets cannot be escalated above sandbox ceilings, while exact ceilings pass.
        let over_io = format!("--max-io-bytes={}", kikkoscript::SANDBOX_MAX_READ_BYTES + 1);
        let over_steps = format!("--step-budget={}", crate::run::CLI_SANDBOX_STEPS + 1);
        let over_mem = format!("--memory-budget={}", kikkoscript::SANDBOX_MEMORY_BUDGET + 1);
        let over_frames = format!("--max-frames={}", kikkoscript::SANDBOX_MAX_FRAMES + 1);
        for over_flag in [&over_io, &over_steps, &over_mem, &over_frames] {
            let err = Cli::parse_args(&s(&["run", "--sandbox", over_flag, "app.kk"]))
                .expect_err(&format!("--sandbox with {} must be rejected", over_flag));
            assert!(
                err.contains("sandbox ceiling"),
                "expected sandbox ceiling error for {}, got: {}",
                over_flag,
                err
            );
        }
        let exact_io = format!("--max-io-bytes={}", kikkoscript::SANDBOX_MAX_READ_BYTES);
        let exact_steps = format!("--step-budget={}", crate::run::CLI_SANDBOX_STEPS);
        let exact_mem = format!("--memory-budget={}", kikkoscript::SANDBOX_MEMORY_BUDGET);
        let exact_frames = format!("--max-frames={}", kikkoscript::SANDBOX_MAX_FRAMES);
        assert!(Cli::parse_args(&s(&[
            "run",
            "--sandbox",
            &exact_io,
            &exact_steps,
            &exact_mem,
            &exact_frames,
            "app.kk",
        ]))
        .is_ok());

        // Upper cap on `--max-io-bytes` (256 MiB) applies to both `kk run` and `kk build`.
        assert!(Cli::parse_args(&s(&["run", "--max-io-bytes=0", "app.kk"])).is_err());
        let max_ok = format!("--max-io-bytes={}", MAX_CLI_IO_BYTES);
        let max_over = format!("--max-io-bytes={}", MAX_CLI_IO_BYTES + 1);
        assert!(Cli::parse_args(&s(&["run", &max_ok, "app.kk"])).is_ok());
        assert!(Cli::parse_args(&s(&["build", &max_ok, "app.kk"])).is_ok());
        assert!(Cli::parse_args(&s(&["run", &max_over, "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&["build", &max_over, "app.kk"])).is_err());

        // Unified `validate_exec_env_key` rejects dangerous keys on both `kk run` and `kk build`.
        for bad in [
            "LD_PRELOAD",
            "DYLD_INSERT_LIBRARIES",
            "BASH_FUNC_pwn",
            "BASH_ENV",
            "ENV",
            "IFS",
            "PROMPT_COMMAND",
            "SHELLOPTS",
            "BASHOPTS",
            "PS4",
            "CDPATH",
            "GLOBIGNORE",
            "PERL5OPT",
            "PERL5LIB",
            "PYTHONSTARTUP",
            "PYTHONPATH",
            "RUBYOPT",
            "NODE_OPTIONS",
            "OPENSSL_CONF",
            "RES_OPTIONS",
            "JAVA_TOOL_OPTIONS",
            "_JAVA_OPTIONS",
            "RUSTC_WRAPPER",
            "MAKEFLAGS",
            "ZDOTDIR",
            "SSH_ASKPASS",
            "LESSOPEN",
            "LESSCLOSE",
            "node_options",
            "GCONV_PATH",
            "LOCPATH",
            "HOSTALIASES",
            "RESOLV_HOST_CONF",
            "GIT_SSH_COMMAND",
            "CARGO_BUILD_RUSTC_WRAPPER",
            "GLIBC_TUNABLES",
            "KK_CACHE_DIR",
            "FOO=BAR",
            "BAD KEY",
        ] {
            let flag = format!("--allow-exec-env={}", bad);
            assert!(
                Cli::parse_args(&s(&["run", &flag, "app.kk"])).is_err(),
                "kk run {} must be rejected",
                flag
            );
            assert!(
                Cli::parse_args(&s(&["build", &flag, "app.kk"])).is_err(),
                "kk build {} must be rejected",
                flag
            );
            let ov_flag = format!("--allow-exec-env-override={}", bad);
            assert!(
                Cli::parse_args(&s(&["run", &ov_flag, "app.kk"])).is_err(),
                "kk run {} must be rejected",
                ov_flag
            );
            assert!(
                Cli::parse_args(&s(&["build", &ov_flag, "app.kk"])).is_err(),
                "kk build {} must be rejected",
                ov_flag
            );
        }
        // Tier 2 operational and allowed benign keys are permitted in `--allow-exec-env`.
        assert!(Cli::parse_args(&s(&[
            "run",
            "--allow-exec-env=PATH,HOME,TERM,LC_ALL,LANG,TMPDIR,USER,XDG_CONFIG_HOME,CARGO_TARGET_DIR,NIX_CONFIG,KIKKO_ONLY",
            "app.kk",
        ]))
        .is_ok());

        // Relative executable paths and invalid specs are rejected upfront in `--allow-exec` and `--allow-exec-interactive`.
        for bad_prog in ["./tool", "../tool", "bin/helper", "/usr/../bin/sh", "echo\nbad", "."] {
            assert!(
                Cli::parse_args(&s(&["run", &format!("--allow-exec={}", bad_prog), "app.kk"])).is_err(),
                "kk run --allow-exec={} must be rejected",
                bad_prog
            );
            assert!(
                Cli::parse_args(&s(&["build", &format!("--allow-exec={}", bad_prog), "app.kk"])).is_err(),
                "kk build --allow-exec={} must be rejected",
                bad_prog
            );
            assert!(
                Cli::parse_args(&s(&[
                    "run",
                    &format!("--allow-exec-interactive={}", bad_prog),
                    "app.kk",
                ]))
                .is_err(),
                "kk run --allow-exec-interactive={} must be rejected",
                bad_prog
            );
        }

        // Verify `parse_named_dir` empty-path error has no stray quote typo.
        let empty_dir_err = parse_named_dir("--ro-dir", "repo=").unwrap_err();
        assert!(
            empty_dir_err.contains("`repo=`") && !empty_dir_err.contains("`repo='`"),
            "unexpected empty path error: {}",
            empty_dir_err
        );
    }

    #[test]
    fn build_parses_capability_parity_flags_and_mode_duplicate_diagnostics() {
        let parsed = Cli::parse_args(&s(&[
            "build",
            "--forbid-root",
            "--allow-term",
            "--allow-ro-dir",
            "--allow-rw-dir",
            "--allow-exec=git,nix",
            "--allow-exec-interactive=less",
            "--allow-exec-env=PATH,LC_ALL",
            "--allow-exec-env-override=CARGO_TARGET_DIR,PATH",
            "--max-io-bytes=8388608",
            "app.kk",
        ]))
        .expect("build capability parity flags must parse");
        assert_eq!(
            parsed,
            Cli::Build(BuildOpts {
                path: PathBuf::from("app.kk"),
                forbid_root: true,
                allow_term: true,
                allow_ro_dir: true,
                allow_rw_dir: true,
                allow_exec: vec!["git".to_string(), "nix".to_string()],
                allow_exec_interactive: vec!["less".to_string()],
                allow_exec_env: vec!["PATH".to_string(), "LC_ALL".to_string()],
                allow_exec_env_override: vec!["CARGO_TARGET_DIR".to_string(), "PATH".to_string()],
                max_io_bytes: Some(8_388_608),
                ..BuildOpts::default()
            })
        );

        // Duplicate mode flags report dedicated duplicate diagnostics; mixing reports conflict.
        let dup_bc = Cli::parse_args(&s(&["build", "--bytecode", "--bytecode", "app.kk"]))
            .expect_err("duplicate --bytecode must fail");
        assert!(
            dup_bc.contains("Duplicate --bytecode flag"),
            "unexpected duplicate --bytecode error: {}",
            dup_bc
        );
        let dup_rs = Cli::parse_args(&s(&["build", "--emit-rust", "--emit-rust", "app.kk"]))
            .expect_err("duplicate --emit-rust must fail");
        assert!(
            dup_rs.contains("Duplicate --emit-rust flag"),
            "unexpected duplicate --emit-rust error: {}",
            dup_rs
        );
        let mix_a = Cli::parse_args(&s(&["build", "--bytecode", "--emit-rust", "app.kk"]))
            .expect_err("mixing --bytecode and --emit-rust must fail");
        assert!(
            mix_a.contains("Cannot combine --bytecode with --emit-rust"),
            "unexpected mixed error: {}",
            mix_a
        );
        let mix_b = Cli::parse_args(&s(&["build", "--emit-rust", "--bytecode", "app.kk"]))
            .expect_err("mixing --emit-rust and --bytecode must fail");
        assert!(
            mix_b.contains("Cannot combine --bytecode with --emit-rust"),
            "unexpected mixed error: {}",
            mix_b
        );

        // `--profile=pure` allows `--forbid-root` & `--max-io-bytes`, rejects opt-in caps.
        assert!(Cli::parse_args(&s(&[
            "build",
            "--profile=pure",
            "--forbid-root",
            "--max-io-bytes=4096",
            "app.kk"
        ]))
        .is_ok());
        for flag in [
            "--allow-term",
            "--allow-ro-dir",
            "--allow-rw-dir",
            "--allow-exec-interactive=less",
            "--allow-exec-env=LC_ALL",
            "--allow-exec-env-override=CARGO_TARGET_DIR",
        ] {
            assert!(
                Cli::parse_args(&s(&["build", "--profile=pure", flag, "app.kk"])).is_err(),
                "`--profile=pure {}` must fail",
                flag
            );
        }
        assert!(Cli::parse_args(&s(&["build", "--max-io-bytes=0", "app.kk"])).is_err());
        assert!(Cli::parse_args(&s(&[
            "build",
            "--allow-shell",
            "--allow-exec-interactive=less",
            "app.kk"
        ]))
        .is_err());

        // `--sandbox` rejects `--cache-dir` cleanly in `parse_run`.
        let sb_cache = Cli::parse_args(&s(&[
            "run",
            "--sandbox",
            "--cache-dir",
            "/tmp/kk-cache",
            "app.kk",
        ]))
        .expect_err("--sandbox with --cache-dir must fail");
        assert!(
            sb_cache.contains("Cannot combine `--sandbox` with `--cache-dir`"),
            "unexpected error: {}",
            sb_cache
        );
    }

    #[test]
    fn parse_fetch_lock_and_update_cache_dir_flags() {
        assert_eq!(
            Cli::parse_args(&s(&[
                "fetch",
                "--locked",
                "--cache-dir",
                "/tmp/kk-fetch-cache",
                "pkg"
            ]))
            .unwrap(),
            Cli::Fetch(FetchOpts {
                path: PathBuf::from("pkg"),
                locked: true,
                offline: false,
                cache_dir: Some(PathBuf::from("/tmp/kk-fetch-cache")),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["fetch", "--cache-dir=/tmp/kk-fetch-eq", "pkg"])).unwrap(),
            Cli::Fetch(FetchOpts {
                path: PathBuf::from("pkg"),
                locked: false,
                offline: false,
                cache_dir: Some(PathBuf::from("/tmp/kk-fetch-eq")),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&["lock", "--offline", "--cache-dir=/tmp/kk-lock", "pkg"]))
                .unwrap(),
            Cli::Lock(LockOpts {
                path: PathBuf::from("pkg"),
                offline: true,
                accept_effect_changes: false,
                cache_dir: Some(PathBuf::from("/tmp/kk-lock")),
            })
        );
        assert_eq!(
            Cli::parse_args(&s(&[
                "update",
                "util",
                "--cache-dir",
                "/tmp/kk-update",
                "./ws"
            ]))
            .unwrap(),
            Cli::Update(UpdateOpts {
                dep: Some("util".to_string()),
                git_ref: None,
                package: None,
                offline: false,
                accept_effect_changes: false,
                cache_dir: Some(PathBuf::from("/tmp/kk-update")),
                path: PathBuf::from("./ws"),
            })
        );
        for cmd in ["fetch", "lock", "update"] {
            assert!(
                Cli::parse_args(&s(&[cmd, "--cache-dir", "../escape"])).is_err(),
                "`kk {} --cache-dir ../escape` must fail",
                cmd
            );
            assert!(
                Cli::parse_args(&s(&[cmd, "--cache-dir="])).is_err(),
                "`kk {} --cache-dir=` must fail",
                cmd
            );
            assert!(
                Cli::parse_args(&s(&[cmd, "--cache-dir", "/tmp/a", "--cache-dir", "/tmp/b"]))
                    .is_err(),
                "duplicate `--cache-dir` on `kk {}` must fail",
                cmd
            );
        }
        for cmd in ["run", "build"] {
            for bad in ["FOO=BAR", "A\nB", "A\rB", "A\0B"] {
                assert!(
                    Cli::parse_args(&s(&[cmd, "--allow-env", bad, "app.kk"])).is_err(),
                    "`kk {} --allow-env {:?}` must be rejected at parse time",
                    cmd,
                    bad
                );
            }
        }
    }
}
