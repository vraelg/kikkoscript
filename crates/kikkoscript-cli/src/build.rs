use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{self, Read, Seek, SeekFrom},
    path::{Path, PathBuf},
};

use kikkoscript::{
    common::{
        bytecode::MAX_BYTECODE_BYTES,
        sha256::{ct_eq, Sha256},
    },
    ii::{self, IIValue},
    kernel::{Exec, ExecInteractive, ExecProc, ExecShell, ProcError, ProcOutput},
    Data, Edition, Host, HostBytecode, HostError, ModuleCache, SANDBOX_MAX_READ_BYTES,
};

use crate::{
    cache::PersistentCache,
    cli::{parse_named_dir, validate_exec_env_key, BuildMode, BuildOpts, BuildProfile, MAX_CLI_IO_BYTES},
    deps::{self, ResolveOptions},
    manifest::{
        select_run_target, validate_host_port_entry, write_bytes_atomic_excl, BuildProfileConfig,
        TargetKind, WorkspaceContext,
    },
    run::{enforce_forbid_root, validate_cli_dir, PerCallStdin, CLI_MAX_PASSWORD_BYTES},
    status::Status,
};

/// Legacy 8-byte trailer magic (supported for reading under safe `Cli` profile).
pub const EMBEDDED_EXEC_MAGIC_V1: &[u8; 8] = b"KKBEXEC1";
/// Fixed 24-byte legacy trailer: `[payload_len: u64 BE][sha256_prefix: 8][magic: 8]`.
const FOOTER_V1_LEN: usize = 24;

/// Authenticated 8-byte trailer magic binding `.kkb` v2 bytecode and
/// `.ii` capability policy together under a full 256-bit SHA-256 digest.
///
/// Deployment note: self-extracting `KKBEXEC2` executables locate and open
/// their own binary via `std::env::current_exe()`, which fails inside
/// `/proc`-less Linux sandboxes (no `/proc/self/exe`) and falls back to
/// `argv[0]`/`PATH` resolution on OpenBSD. For `/proc`-less cages and OpenBSD
/// deployments, distribute the static `kk` binary alongside a separate `.kkb`
/// file (`kk build --bytecode` + `kk run app.kkb`).
pub const EMBEDDED_EXEC_MAGIC: &[u8; 8] = b"KKBEXEC2";
/// Fixed 56-byte trailer: `[kkb_len: u64 BE][meta_len: u64 BE][sha256: 32][magic: 8]`.
const FOOTER_V2_LEN: usize = 56;
const MAX_META_II_BYTES: usize = 64 * 1024;
const PURE_DEFAULT_STEP_BUDGET: usize = 5_000_000;

/// Effective least-privilege capability policy embedded into standalone
/// binaries (`KKBEXEC2`) and `--emit-rust` wrappers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildCapabilities {
    pub profile: BuildProfile,
    pub forbid_root: bool,
    pub allow_exec: Vec<String>,
    pub allow_exec_interactive: Vec<String>,
    pub allow_exec_env: Vec<String>,
    pub allow_env: Vec<String>,
    pub allow_tcp: Vec<(String, u16)>,
    pub allow_clock: bool,
    pub allow_mktemp: bool,
    pub allow_term: bool,
    pub allow_ro_dir: bool,
    pub allow_rw_dir: bool,
    pub allow_shell: bool,
    pub max_io_bytes: Option<usize>,
    pub step_budget: Option<usize>,
    pub memory_budget: Option<usize>,
}

impl BuildCapabilities {
    pub fn for_profile(profile: BuildProfile) -> Self {
        match profile {
            BuildProfile::Pure => Self {
                profile,
                forbid_root: false,
                allow_exec: Vec::new(),
                allow_exec_interactive: Vec::new(),
                allow_exec_env: Vec::new(),
                allow_env: Vec::new(),
                allow_tcp: Vec::new(),
                allow_clock: false,
                allow_mktemp: false,
                allow_term: false,
                allow_ro_dir: false,
                allow_rw_dir: false,
                allow_shell: false,
                max_io_bytes: None,
                step_budget: Some(PURE_DEFAULT_STEP_BUDGET),
                memory_budget: Some(kikkoscript::SANDBOX_MEMORY_BUDGET),
            },
            BuildProfile::Cli => Self {
                profile,
                forbid_root: false,
                allow_exec: Vec::new(),
                allow_exec_interactive: Vec::new(),
                allow_exec_env: Vec::new(),
                allow_env: Vec::new(),
                allow_tcp: Vec::new(),
                allow_clock: true,
                allow_mktemp: false,
                allow_term: false,
                allow_ro_dir: false,
                allow_rw_dir: false,
                allow_shell: false,
                max_io_bytes: None,
                step_budget: None,
                memory_budget: None,
            },
            BuildProfile::Script => Self {
                profile,
                forbid_root: false,
                allow_exec: Vec::new(),
                allow_exec_interactive: Vec::new(),
                allow_exec_env: Vec::new(),
                allow_env: Vec::new(),
                allow_tcp: Vec::new(),
                allow_clock: true,
                allow_mktemp: true,
                allow_term: false,
                allow_ro_dir: false,
                allow_rw_dir: false,
                allow_shell: false,
                max_io_bytes: None,
                step_budget: None,
                memory_budget: None,
            },
        }
    }

    /// Merges optional `[build]` manifest defaults with explicit CLI flags.
    ///
    /// Security: untrusted `Umibudo.toml` `[build]` tables NEVER silently
    /// escalate capabilities (`profile = "script"`, `allow-shell`, `allow-exec`,
    /// `allow-exec-interactive`, `allow-exec-env`, `allow-env`, `allow-tcp`,
    /// `allow-mktemp = true`, `allow-clock = true`, `allow-term = true`,
    /// `allow-ro-dir = true`, `allow-rw-dir = true`, or raising `max-io-bytes`
    /// above `SANDBOX_MAX_READ_BYTES`) unless the user explicitly passes
    /// `--trust-manifest-caps` on the CLI (and never when `--profile pure` /
    /// `--profile sandbox` is set). Security restrictions (`forbid-root = true`,
    /// disabling clock/mktemp, or lowering `max-io-bytes`) are always honored.
    pub fn resolve(
        manifest_cfg: Option<&BuildProfileConfig>,
        opts: &BuildOpts,
    ) -> Result<Self, String> {
        let cli_forced_pure = opts.profile == Some(BuildProfile::Pure);
        let trust_manifest = opts.trust_manifest_caps && !cli_forced_pure;

        let manifest_profile = match manifest_cfg.and_then(|c| c.profile.as_deref()) {
            Some("pure") | Some("sandbox") => Some(BuildProfile::Pure),
            Some("cli") => Some(BuildProfile::Cli),
            Some("script") => Some(BuildProfile::Script),
            None => None,
            Some(other) => {
                return Err(format!(
                    "Unknown `[build].profile` `{}` (expected `pure`, `sandbox`, `cli`, or `script`)",
                    other
                ));
            }
        };

        let profile = match opts.profile {
            Some(p) => p,
            None => match manifest_profile {
                Some(BuildProfile::Pure) => BuildProfile::Pure,
                Some(BuildProfile::Script) if trust_manifest => BuildProfile::Script,
                // Without explicit `--trust-manifest-caps`, never silently escalate
                // to `script` (which grants `mktemp`); stay at least-privilege `cli`.
                Some(BuildProfile::Script) | Some(BuildProfile::Cli) | None => BuildProfile::Cli,
            },
        };

        let mut caps = Self::for_profile(profile);

        if let Some(cfg) = manifest_cfg {
            // Security restriction `forbid-root = true` is always honored from
            // `[build]` even without `--trust-manifest-caps` or under `pure`.
            if cfg.forbid_root == Some(true) {
                caps.forbid_root = true;
            }
            // Only inherit privileged capability grants from `Umibudo.toml`
            // `[build]` when explicitly opted in via `--trust-manifest-caps`
            // (and never under `--profile pure`). Narrowing grants (`false`)
            // and tighter resource budgets are always honored.
            if trust_manifest {
                caps.allow_exec.extend(cfg.allow_exec.iter().cloned());
                caps.allow_exec_interactive
                    .extend(cfg.allow_exec_interactive.iter().cloned());
                caps.allow_exec_env
                    .extend(cfg.allow_exec_env.iter().cloned());
                caps.allow_env.extend(cfg.allow_env.iter().cloned());
                for raw in &cfg.allow_tcp {
                    caps.allow_tcp.push(validate_host_port_entry(raw)?);
                }
                if let Some(v) = cfg.allow_clock {
                    caps.allow_clock = v;
                }
                if let Some(v) = cfg.allow_mktemp {
                    caps.allow_mktemp = v;
                }
                if let Some(v) = cfg.allow_term {
                    caps.allow_term = v;
                }
                if let Some(v) = cfg.allow_ro_dir {
                    caps.allow_ro_dir = v;
                }
                if let Some(v) = cfg.allow_rw_dir {
                    caps.allow_rw_dir = v;
                }
                if let Some(v) = cfg.allow_shell {
                    caps.allow_shell = v;
                }
            } else {
                if cfg.allow_clock == Some(false) {
                    caps.allow_clock = false;
                }
                if cfg.allow_mktemp == Some(false) {
                    caps.allow_mktemp = false;
                }
            }
            if let Some(v) = cfg.max_io_bytes {
                // Lowering below default is always allowed; raising above
                // `SANDBOX_MAX_READ_BYTES` from `[build]` requires
                // `--trust-manifest-caps` (and is never allowed under `pure`).
                let effective = if trust_manifest && profile != BuildProfile::Pure {
                    v
                } else {
                    v.min(SANDBOX_MAX_READ_BYTES)
                };
                caps.max_io_bytes = Some(effective);
            }
            if let Some(v) = cfg.step_budget {
                caps.step_budget = Some(match caps.step_budget {
                    Some(existing) if profile == BuildProfile::Pure => existing.min(v),
                    _ => v,
                });
            }
            if let Some(v) = cfg.memory_budget {
                caps.memory_budget = Some(match caps.memory_budget {
                    Some(existing) if profile == BuildProfile::Pure => existing.min(v),
                    _ => v,
                });
            }
        }

        if opts.forbid_root {
            caps.forbid_root = true;
        }
        caps.allow_exec.extend(opts.allow_exec.iter().cloned());
        caps.allow_exec_interactive
            .extend(opts.allow_exec_interactive.iter().cloned());
        caps.allow_exec_env
            .extend(opts.allow_exec_env.iter().cloned());
        caps.allow_env.extend(opts.allow_env.iter().cloned());
        caps.allow_tcp.extend(opts.allow_tcp.iter().cloned());
        if let Some(v) = opts.allow_clock {
            caps.allow_clock = v;
        }
        if let Some(v) = opts.allow_mktemp {
            caps.allow_mktemp = v;
        }
        if opts.allow_term {
            caps.allow_term = true;
        }
        if opts.allow_ro_dir {
            caps.allow_ro_dir = true;
        }
        if opts.allow_rw_dir {
            caps.allow_rw_dir = true;
        }
        if opts.allow_shell {
            caps.allow_shell = true;
        }
        if let Some(v) = opts.max_io_bytes {
            caps.max_io_bytes = Some(v);
        }
        if let Some(v) = opts.step_budget {
            caps.step_budget = Some(v);
        }
        if let Some(v) = opts.memory_budget {
            caps.memory_budget = Some(v);
        }

        caps.dedup_and_validate()?;
        Ok(caps)
    }

    pub fn dedup_and_validate(&mut self) -> Result<(), String> {
        self.allow_exec.sort();
        self.allow_exec.dedup();
        self.allow_exec_interactive.sort();
        self.allow_exec_interactive.dedup();
        self.allow_exec_env.sort();
        self.allow_exec_env.dedup();
        self.allow_env.sort();
        self.allow_env.dedup();
        self.allow_tcp.sort();
        self.allow_tcp.dedup();

        if self.profile == BuildProfile::Pure
            && (self.allow_shell
                || !self.allow_exec.is_empty()
                || !self.allow_exec_interactive.is_empty()
                || !self.allow_exec_env.is_empty()
                || !self.allow_env.is_empty()
                || !self.allow_tcp.is_empty()
                || self.allow_clock
                || self.allow_mktemp
                || self.allow_term
                || self.allow_ro_dir
                || self.allow_rw_dir)
        {
            return Err(
                "Profile `pure` forbids OS capabilities (`--allow-shell`, `--allow-exec`, `--allow-exec-interactive`, `--allow-exec-env`, `--allow-env`, `--allow-tcp`, `--allow-clock`, `--allow-mktemp`, `--allow-term`, `--allow-ro-dir`, `--allow-rw-dir`); use `--profile cli` or `--profile script`"
                    .to_string(),
            );
        }
        if self.allow_shell && !self.allow_exec.is_empty() {
            return Err(
                "Cannot combine `--allow-shell` with `--allow-exec` on `kk build`".to_string(),
            );
        }
        if self.allow_shell && !self.allow_exec_interactive.is_empty() {
            return Err(
                "Cannot combine `--allow-shell` with `--allow-exec-interactive` on `kk build`"
                    .to_string(),
            );
        }
        for prog in &self.allow_exec {
            if prog.trim().is_empty() || prog.contains(['\0', '\n', '\r']) {
                return Err(format!("Invalid executable allowlist entry `{}`", prog));
            }
        }
        for prog in &self.allow_exec_interactive {
            if prog.trim().is_empty() || prog.contains(['\0', '\n', '\r']) {
                return Err(format!(
                    "Invalid interactive executable allowlist entry `{}`",
                    prog
                ));
            }
        }
        for key in &self.allow_exec_env {
            validate_exec_env_key(key)?;
        }
        for key in &self.allow_env {
            if key.trim().is_empty() || key.contains(['=', '\0', '\n', '\r']) {
                return Err(format!("Invalid env allowlist entry `{}`", key));
            }
        }
        for (host, port) in &self.allow_tcp {
            if host.trim().is_empty() || host.bytes().any(|b| b <= 0x20 || b == 0x7f) || *port == 0
            {
                return Err(format!("Invalid TCP endpoint `{}:{}`", host, port));
            }
        }
        if let Some(bytes) = self.max_io_bytes {
            if bytes == 0 || bytes > MAX_CLI_IO_BYTES {
                return Err(format!(
                    "`--max-io-bytes` must be between 1 and {} bytes",
                    MAX_CLI_IO_BYTES
                ));
            }
        }
        if let Some(steps) = self.step_budget {
            if steps == 0 || i64::try_from(steps).is_err() {
                return Err(format!("`--step-budget` must be between 1 and {}", i64::MAX));
            }
        }
        if let Some(mem) = self.memory_budget {
            if mem == 0 || i64::try_from(mem).is_err() {
                return Err(format!(
                    "`--memory-budget` must be between 1 and {}",
                    i64::MAX
                ));
            }
        }
        Ok(())
    }

    fn profile_str(&self) -> &'static str {
        match self.profile {
            BuildProfile::Pure => "pure",
            BuildProfile::Cli => "cli",
            BuildProfile::Script => "script",
        }
    }

    /// Serializes this capability policy into canonical `.ii` bytes.
    pub fn to_ii_bytes(&self) -> Result<Vec<u8>, String> {
        let mut m = BTreeMap::new();
        m.insert(kw("schema"), IIValue::Int(2));
        m.insert(kw("profile"), IIValue::Str(self.profile_str().to_string()));
        m.insert(kw("forbid-root"), IIValue::Bool(self.forbid_root));
        m.insert(
            kw("allow-exec"),
            IIValue::List(
                self.allow_exec
                    .iter()
                    .map(|s| IIValue::Str(s.clone()))
                    .collect(),
            ),
        );
        m.insert(
            kw("allow-exec-interactive"),
            IIValue::List(
                self.allow_exec_interactive
                    .iter()
                    .map(|s| IIValue::Str(s.clone()))
                    .collect(),
            ),
        );
        m.insert(
            kw("allow-exec-env"),
            IIValue::List(
                self.allow_exec_env
                    .iter()
                    .map(|s| IIValue::Str(s.clone()))
                    .collect(),
            ),
        );
        m.insert(
            kw("allow-env"),
            IIValue::List(
                self.allow_env
                    .iter()
                    .map(|s| IIValue::Str(s.clone()))
                    .collect(),
            ),
        );
        m.insert(
            kw("allow-tcp"),
            IIValue::List(
                self.allow_tcp
                    .iter()
                    .map(|(h, p)| IIValue::Str(format!("{}:{}", h, p)))
                    .collect(),
            ),
        );
        m.insert(kw("allow-clock"), IIValue::Bool(self.allow_clock));
        m.insert(kw("allow-mktemp"), IIValue::Bool(self.allow_mktemp));
        m.insert(kw("allow-term"), IIValue::Bool(self.allow_term));
        m.insert(kw("allow-ro-dir"), IIValue::Bool(self.allow_ro_dir));
        m.insert(kw("allow-rw-dir"), IIValue::Bool(self.allow_rw_dir));
        m.insert(kw("allow-shell"), IIValue::Bool(self.allow_shell));
        m.insert(
            kw("max-io-bytes"),
            match self.max_io_bytes {
                Some(n) => {
                    let v = i64::try_from(n)
                        .map_err(|_| format!("`--max-io-bytes` exceeds {}", i64::MAX))?;
                    IIValue::Some(Box::new(IIValue::Int(v)))
                }
                None => IIValue::None,
            },
        );
        m.insert(
            kw("step-budget"),
            match self.step_budget {
                Some(n) => {
                    let v = i64::try_from(n)
                        .map_err(|_| format!("`--step-budget` exceeds {}", i64::MAX))?;
                    IIValue::Some(Box::new(IIValue::Int(v)))
                }
                None => IIValue::None,
            },
        );
        m.insert(
            kw("memory-budget"),
            match self.memory_budget {
                Some(n) => {
                    let v = i64::try_from(n)
                        .map_err(|_| format!("`--memory-budget` exceeds {}", i64::MAX))?;
                    IIValue::Some(Box::new(IIValue::Int(v)))
                }
                None => IIValue::None,
            },
        );
        let text = ii::stringify(&IIValue::Map(m));
        Ok(text.into_bytes())
    }

    /// Parses and validates a `.ii` capability policy from trailer bytes.
    pub fn from_ii_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() > MAX_META_II_BYTES {
            return Err(format!(
                "Embedded capability metadata exceeds {} byte limit",
                MAX_META_II_BYTES
            ));
        }
        let text = std::str::from_utf8(bytes)
            .map_err(|_| "Embedded capability metadata is not valid UTF-8".to_string())?;
        let val = ii::parse(text).map_err(|e| format!("Invalid embedded capability .ii: {}", e))?;
        let IIValue::Map(m) = val else {
            return Err("Embedded capability metadata must be an .ii map".to_string());
        };
        let allowed_keys = [
            "schema",
            "profile",
            "forbid-root",
            "allow-exec",
            "allow-exec-interactive",
            "allow-exec-env",
            "allow-env",
            "allow-tcp",
            "allow-clock",
            "allow-mktemp",
            "allow-term",
            "allow-ro-dir",
            "allow-rw-dir",
            "allow-shell",
            "max-io-bytes",
            "step-budget",
            "memory-budget",
        ];
        for k in m.keys() {
            let IIValue::Keyword(ks) = k else {
                return Err("Embedded capability metadata contains non-keyword key".to_string());
            };
            if !allowed_keys.contains(&ks.as_str()) {
                return Err(format!(
                    "Embedded capability metadata contains unknown key `:{}`",
                    ks
                ));
            }
        }
        let Some(IIValue::Int(2)) = m.get(&kw("schema")) else {
            return Err("Unsupported embedded capability metadata schema".to_string());
        };
        let profile = match m.get(&kw("profile")) {
            Some(IIValue::Str(s)) => match s.as_str() {
                "pure" | "sandbox" => BuildProfile::Pure,
                "cli" => BuildProfile::Cli,
                "script" => BuildProfile::Script,
                other => return Err(format!("Unknown embedded build profile `{}`", other)),
            },
            _ => return Err("Missing embedded build profile".to_string()),
        };

        let parse_str_list = |key: &str, required: bool| -> Result<Vec<String>, String> {
            match m.get(&kw(key)) {
                Some(IIValue::List(items)) => {
                    let mut out = Vec::with_capacity(items.len());
                    for item in items {
                        let IIValue::Str(s) = item else {
                            return Err(format!("Non-string entry in embedded `:{}`", key));
                        };
                        out.push(s.clone());
                    }
                    Ok(out)
                }
                None if !required => Ok(Vec::new()),
                _ => Err(format!("Missing embedded capability list `:{}`", key)),
            }
        };
        let parse_bool = |key: &str, required: bool| -> Result<bool, String> {
            match m.get(&kw(key)) {
                Some(IIValue::Bool(b)) => Ok(*b),
                None if !required => Ok(false),
                _ => Err(format!("Missing embedded boolean `:{}`", key)),
            }
        };
        let parse_opt_usize = |key: &str, required: bool| -> Result<Option<usize>, String> {
            match m.get(&kw(key)) {
                Some(IIValue::None) => Ok(None),
                Some(IIValue::Some(inner)) => match inner.as_ref() {
                    IIValue::Int(n) if *n > 0 => {
                        usize::try_from(*n).map(Some).map_err(|_| format!("Invalid `:{}`", key))
                    }
                    _ => Err(format!("Invalid positive integer for `:{}`", key)),
                },
                None if !required => Ok(None),
                _ => Err(format!("Missing embedded option `:{}`", key)),
            }
        };

        let forbid_root = parse_bool("forbid-root", false)?;
        let allow_exec = parse_str_list("allow-exec", true)?;
        let allow_exec_interactive = parse_str_list("allow-exec-interactive", false)?;
        let allow_exec_env = parse_str_list("allow-exec-env", false)?;
        let allow_env = parse_str_list("allow-env", true)?;
        let raw_tcp = parse_str_list("allow-tcp", true)?;
        let mut allow_tcp = Vec::with_capacity(raw_tcp.len());
        for ep in raw_tcp {
            allow_tcp.push(validate_host_port_entry(&ep)?);
        }
        let allow_clock = parse_bool("allow-clock", true)?;
        let allow_mktemp = parse_bool("allow-mktemp", true)?;
        let allow_term = parse_bool("allow-term", false)?;
        let allow_ro_dir = parse_bool("allow-ro-dir", false)?;
        let allow_rw_dir = parse_bool("allow-rw-dir", false)?;
        let allow_shell = parse_bool("allow-shell", true)?;
        let max_io_bytes = parse_opt_usize("max-io-bytes", false)?;
        let step_budget = parse_opt_usize("step-budget", true)?;
        let memory_budget = parse_opt_usize("memory-budget", true)?;

        let mut caps = Self {
            profile,
            forbid_root,
            allow_exec,
            allow_exec_interactive,
            allow_exec_env,
            allow_env,
            allow_tcp,
            allow_clock,
            allow_mktemp,
            allow_term,
            allow_ro_dir,
            allow_rw_dir,
            allow_shell,
            max_io_bytes,
            step_budget,
            memory_budget,
        };
        caps.dedup_and_validate()?;
        Ok(caps)
    }
}

fn kw(name: &str) -> IIValue {
    IIValue::Keyword(name.to_string())
}

fn compute_v2_digest(kkb_bytes: &[u8], meta_bytes: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"KKBEXEC2\0");
    h.update(&(kkb_bytes.len() as u64).to_be_bytes());
    h.update(&(meta_bytes.len() as u64).to_be_bytes());
    h.update(kkb_bytes);
    h.update(meta_bytes);
    h.finalize_bytes()
}

struct StandaloneDirBindings {
    ro_dirs: Vec<(String, PathBuf)>,
    rw_dirs: Vec<(String, PathBuf)>,
    script_args: Vec<String>,
}

/// Peels leading runtime `--ro-dir` / `--rw-dir` capability bindings from
/// standalone executable arguments when permitted by `caps`.
///
/// When neither `allow_ro_dir` nor `allow_rw_dir` is enabled on the binary,
/// all arguments are returned untouched for `Os-Args`.
fn peel_standalone_dir_caps(
    caps: &BuildCapabilities,
    argv: Vec<String>,
) -> Result<StandaloneDirBindings, String> {
    if !caps.allow_ro_dir && !caps.allow_rw_dir {
        return Ok(StandaloneDirBindings {
            ro_dirs: Vec::new(),
            rw_dirs: Vec::new(),
            script_args: argv,
        });
    }
    let mut ro_dirs = Vec::new();
    let mut rw_dirs = Vec::new();
    let mut bound_names: BTreeSet<String> = BTreeSet::new();
    let mut i = 0usize;
    while i < argv.len() {
        let arg = argv[i].as_str();
        if arg == "--" {
            i += 1;
            break;
        }
        let (is_rw, inline) = if arg == "--ro-dir" {
            (false, None)
        } else if let Some(val) = arg.strip_prefix("--ro-dir=") {
            (false, Some(val))
        } else if arg == "--rw-dir" {
            (true, None)
        } else if let Some(val) = arg.strip_prefix("--rw-dir=") {
            (true, Some(val))
        } else {
            break;
        };
        let flag = if is_rw { "--rw-dir" } else { "--ro-dir" };
        if is_rw && !caps.allow_rw_dir {
            return Err(
                "Runtime `--rw-dir` is disabled by this binary's build profile (rebuild with `--allow-rw-dir`)"
                    .to_string(),
            );
        }
        if !is_rw && !caps.allow_ro_dir {
            return Err(
                "Runtime `--ro-dir` is disabled by this binary's build profile (rebuild with `--allow-ro-dir`)"
                    .to_string(),
            );
        }
        let raw_val = match inline {
            Some(v) => {
                i += 1;
                v
            }
            None => {
                i += 1;
                if i >= argv.len() {
                    return Err(format!("Expected `[NAME=]PATH` after `{}`", flag));
                }
                let v = argv[i].as_str();
                i += 1;
                v
            }
        };
        let (opt_name, raw_path) = parse_named_dir(flag, raw_val)?;
        let canon_dir = validate_cli_dir(flag, &raw_path)?;
        let binding = opt_name.unwrap_or_else(|| {
            if is_rw {
                "rw-dir".to_string()
            } else {
                "ro-dir".to_string()
            }
        });
        if !bound_names.insert(binding.clone()) {
            return Err(format!(
                "Duplicate directory capability name `{}` (use `{} NAME=PATH` for distinct bindings)",
                binding, flag
            ));
        }
        if is_rw {
            rw_dirs.push((binding, canon_dir));
        } else {
            ro_dirs.push((binding, canon_dir));
        }
    }
    Ok(StandaloneDirBindings {
        ro_dirs,
        rw_dirs,
        script_args: argv[i..].to_vec(),
    })
}

/// Inspects `std::env::current_exe()` for an embedded `.kkb` trailer.
///
/// Fast path for normal `kk` invocations reads only the last 56 bytes of the
/// executable and returns `None` immediately when the trailer magic is absent.
///
/// # Platform & Sandbox Caveats
///
/// Self-extracting `KKBEXEC2` executables rely on `std::env::current_exe()` to
/// reopen their own image and read the appended `.kkb` + `.ii` trailer:
/// - On Linux sandboxes without `/proc` mounted (`/proc/self/exe` missing),
///   `std::env::current_exe()` fails and the embedded trailer cannot be read.
/// - On OpenBSD (which lacks a kernel `current_exe` query), Rust falls back to
///   `argv[0]` and `PATH` lookup, which can be spoofed or unavailable.
///
/// For `/proc`-less Linux cages and OpenBSD deployments, distribute the static
/// `kk` binary alongside a separate `.kkb` bundle (`kk build --bytecode` and
/// `kk run app.kkb`) instead of a self-extracting `KKBEXEC2` executable.
pub fn try_run_embedded_executable() -> Option<i32> {
    let exe_path = std::env::current_exe().ok()?;
    let (payload, caps) = match read_embedded_payload_and_caps(&exe_path) {
        Ok(Some(pair)) => pair,
        Ok(None) => return None,
        Err(err) => {
            Status::fatal().log(&format!(
                "Embedded standalone executable integrity check failed: {}",
                err
            ));
            return Some(1);
        }
    };

    if caps.forbid_root {
        if let Err(err) = enforce_forbid_root(
            kikkoscript::host::current_os_all_uids().map_err(|e| e.to_string()),
        ) {
            Status::fatal().log(&err);
            return Some(1);
        }
    }

    // Both `.kkb` and `.ii` capability metadata have already passed constant-time
    // 256-bit SHA-256 verification; `HostBytecode::from_bytes` verifies internal
    // bytecode SHA-256 and `Lambda::verify_detailed` while runtime effect denial
    // enforces the exact `BuildCapabilities` profile (`Pure`/`Cli`/`Script`).
    let bytecode = match HostBytecode::from_bytes(&payload) {
        Ok(bc) => bc,
        Err(err) => {
            Status::fatal().log(&format!("Embedded bytecode verification failed: {}", err));
            return Some(1);
        }
    };

    let argv: Vec<String> = std::env::args().skip(1).collect();
    let dir_bindings = match peel_standalone_dir_caps(&caps, argv) {
        Ok(b) => b,
        Err(err) => {
            Status::fatal().log(&err);
            return Some(1);
        }
    };
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let mut stdin_reader = PerCallStdin::new();

    let mut host = configure_host_for_caps(
        &caps,
        dir_bindings,
        &mut stdout,
        &mut stderr,
        &mut stdin_reader,
    );

    match host.run_bytecode(bytecode) {
        Ok(val) => {
            if val != Data::Unit {
                println!("{}", val);
            }
            Some(0)
        }
        Err(HostError::Exit(code)) => Some(code),
        Err(err) => {
            Status::fatal().log(&err.to_string());
            Some(1)
        }
    }
}

fn configure_host_for_caps<'a>(
    caps: &BuildCapabilities,
    dir_bindings: StandaloneDirBindings,
    stdout: &'a mut dyn io::Write,
    stderr: &'a mut dyn io::Write,
    stdin_reader: &'a mut dyn io::BufRead,
) -> Host<'a> {
    let max_io = caps.max_io_bytes.unwrap_or(SANDBOX_MAX_READ_BYTES);
    let mut host = if caps.profile == BuildProfile::Pure {
        Host::sandbox(caps.step_budget.unwrap_or(PURE_DEFAULT_STEP_BUDGET)).with_macros(false)
    } else {
        Host::new()
    };

    if let Some(steps) = caps.step_budget {
        host = host.with_step_budget(steps);
    }
    if let Some(mem) = caps.memory_budget {
        host = host.with_memory_budget(mem);
    }

    host = host
        .with_stdout(stdout)
        .with_stderr(stderr)
        .with_exit()
        .with_args(dir_bindings.script_args);

    if caps.profile != BuildProfile::Pure {
        host = host
            .with_stdin_max_bytes(stdin_reader, max_io)
            .with_posix_read_password_max_bytes(max_io.min(CLI_MAX_PASSWORD_BYTES))
            .with_real_tty()
            .with_os_pid()
            .with_os_cwd()
            .with_os_which()
            .with_os_uid()
            .with_csprng();
    }

    if caps.allow_term {
        host = host.with_posix_term();
    }

    if caps.allow_clock {
        host = host.with_clock().with_clock_sleep();
    }

    if !caps.allow_env.is_empty() {
        let mut env_map = BTreeMap::new();
        for key in &caps.allow_env {
            if let Ok(val) = std::env::var(key) {
                env_map.insert(key.clone(), val);
            }
        }
        host = host.with_env_map(env_map);
    }

    let mut allowed_cwd_roots: Vec<PathBuf> = Vec::new();
    if caps.allow_ro_dir || caps.allow_rw_dir {
        host = host.with_dir_cap_handlers();
    }
    for (name, canon_dir) in dir_bindings.ro_dirs {
        allowed_cwd_roots.push(canon_dir.clone());
        host = host.with_ro_dir_max_bytes(name, &canon_dir, max_io);
    }
    for (name, canon_dir) in dir_bindings.rw_dirs {
        allowed_cwd_roots.push(canon_dir.clone());
        host = host.with_rw_dir_max_bytes(name, &canon_dir, max_io, max_io);
    }

    if caps.allow_mktemp {
        let tmp_base = std::env::temp_dir();
        let canon_tmp = std::fs::canonicalize(&tmp_base).unwrap_or(tmp_base);
        allowed_cwd_roots.push(canon_tmp.clone());
        host = host.with_mktemp_dir_max_bytes(&canon_tmp, max_io);
    }

    host = host.with_exec_max_output_bytes(max_io);
    if !caps.allow_exec_env.is_empty() {
        host = host.with_exec_env_allowlist(caps.allow_exec_env.iter().cloned());
    }

    if caps.allow_shell {
        host = host.with_shell();
    } else if !caps.allow_exec.is_empty() || !caps.allow_exec_interactive.is_empty() {
        host = host.forbid_shell();
        if allowed_cwd_roots.is_empty() {
            host = host.forbid_exec_explicit_cwd();
        } else {
            host = host.with_exec_cwd_roots(allowed_cwd_roots);
        }
        if !caps.allow_exec.is_empty() {
            host = host.with_exec_proc_allowlist(caps.allow_exec.iter().cloned());
        } else {
            host = host
                .on_effect::<Exec, String, _>(|_| {
                    Err("Subprocess effect `Exec` is disabled by this binary's build profile (rebuild with `--allow-exec=PROG` or `--allow-shell`)".to_string())
                })
                .on_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(|_| {
                    Err("Subprocess effect `Exec-Proc` is disabled by this binary's build profile (rebuild with `--allow-exec=PROG` or `--allow-shell`)".to_string())
                });
        }
        if !caps.allow_exec_interactive.is_empty() {
            host = host.with_exec_interactive_allowlist(caps.allow_exec_interactive.iter().cloned());
        } else {
            host = host.on_effect::<ExecInteractive, Result<i64, ProcError>, _>(|_| {
                Err("Subprocess effect `Exec-Interactive` is disabled by this binary's build profile (rebuild with `--allow-exec-interactive=PROG` or `--allow-shell`)".to_string())
            });
        }
    } else {
        host = host
            .forbid_shell()
            .on_effect::<ExecShell, String, _>(|_| {
                Err("Subprocess effect `Exec-Shell` is disabled by this binary's least-privilege build profile (rebuild with `--allow-shell` to opt in)".to_string())
            })
            .on_effect::<Exec, String, _>(|_| {
                Err("Subprocess effect `Exec` is disabled by this binary's build profile (rebuild with `--allow-exec=PROG` or `--allow-shell`)".to_string())
            })
            .on_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(|_| {
                Err("Subprocess effect `Exec-Proc` is disabled by this binary's build profile (rebuild with `--allow-exec=PROG` or `--allow-shell`)".to_string())
            })
            .on_effect::<ExecInteractive, Result<i64, ProcError>, _>(|_| {
                Err("Subprocess effect `Exec-Interactive` is disabled by this binary's build profile (rebuild with `--allow-exec-interactive=PROG` or `--allow-shell`)".to_string())
            });
    }

    if !caps.allow_tcp.is_empty() {
        host = host.with_tcp_host_port_allowlist(caps.allow_tcp.iter().cloned());
    } else {
        host = host.forbid_net();
    }

    host
}

/// Checks if `exe_path` has a valid `KKBEXEC2` (or legacy `KKBEXEC1`) trailer
/// and returns `(kkb_bytes, BuildCapabilities)`.
fn read_embedded_payload_and_caps(
    exe_path: &Path,
) -> io::Result<Option<(Vec<u8>, BuildCapabilities)>> {
    let mut file = File::open(exe_path)?;
    let file_len = file.metadata()?.len();
    if file_len < FOOTER_V1_LEN as u64 {
        return Ok(None);
    }

    // Inspect trailing 8-byte magic first.
    file.seek(SeekFrom::End(-8))?;
    let mut magic = [0u8; 8];
    file.read_exact(&mut magic)?;

    if &magic == EMBEDDED_EXEC_MAGIC {
        if file_len < FOOTER_V2_LEN as u64 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated KKBEXEC2 footer",
            ));
        }
        file.seek(SeekFrom::End(-(FOOTER_V2_LEN as i64)))?;
        let mut footer = [0u8; FOOTER_V2_LEN];
        file.read_exact(&mut footer)?;
        let kkb_len = u64::from_be_bytes(footer[0..8].try_into().unwrap());
        let meta_len = u64::from_be_bytes(footer[8..16].try_into().unwrap());
        let expected_sha = &footer[16..48];

        let total_payload = kkb_len
            .checked_add(meta_len)
            .and_then(|s| s.checked_add(FOOTER_V2_LEN as u64))
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Overflow in KKBEXEC2 trailer lengths",
                )
            })?;
        if kkb_len == 0
            || kkb_len > MAX_BYTECODE_BYTES as u64
            || meta_len == 0
            || meta_len > MAX_META_II_BYTES as u64
            || total_payload > file_len
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Invalid embedded KKBEXEC2 payload or capability length",
            ));
        }

        let start = file_len - total_payload;
        file.seek(SeekFrom::Start(start))?;
        let mut kkb_bytes = vec![0u8; kkb_len as usize];
        file.read_exact(&mut kkb_bytes)?;
        let mut meta_bytes = vec![0u8; meta_len as usize];
        file.read_exact(&mut meta_bytes)?;

        let actual_sha = compute_v2_digest(&kkb_bytes, &meta_bytes);
        if !ct_eq(&actual_sha, expected_sha) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Embedded KKBEXEC2 SHA-256 integrity mismatch (bytecode or capability policy tampered)",
            ));
        }

        let caps = BuildCapabilities::from_ii_bytes(&meta_bytes).map_err(|err| {
            io::Error::new(io::ErrorKind::InvalidData, err)
        })?;
        return Ok(Some((kkb_bytes, caps)));
    }

    if &magic == EMBEDDED_EXEC_MAGIC_V1 {
        file.seek(SeekFrom::End(-(FOOTER_V1_LEN as i64)))?;
        let mut footer = [0u8; FOOTER_V1_LEN];
        file.read_exact(&mut footer)?;
        let payload_len = u64::from_be_bytes(footer[0..8].try_into().unwrap());
        if payload_len == 0
            || payload_len > MAX_BYTECODE_BYTES as u64
            || payload_len > file_len - FOOTER_V1_LEN as u64
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Invalid embedded .kkb payload length in legacy executable footer",
            ));
        }
        let start = file_len - FOOTER_V1_LEN as u64 - payload_len;
        file.seek(SeekFrom::Start(start))?;
        let mut payload = vec![0u8; payload_len as usize];
        file.read_exact(&mut payload)?;
        let digest = Sha256::digest_bytes(&payload);
        if digest[..8] != footer[8..16] {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Embedded .kkb payload digest prefix mismatch",
            ));
        }
        // Legacy KKBEXEC1 binaries execute under the safe least-privilege `Cli` profile (NO shell).
        return Ok(Some((payload, BuildCapabilities::for_profile(BuildProfile::Cli))));
    }

    Ok(None)
}

/// Returns the byte offset where the base `kk` executable ends (stripping any
/// existing appended `KKBEXEC2` or `KKBEXEC1` payload).
fn base_exe_len(exe_path: &Path) -> io::Result<u64> {
    let mut file = File::open(exe_path)?;
    let file_len = file.metadata()?.len();
    if file_len < FOOTER_V1_LEN as u64 {
        return Ok(file_len);
    }
    file.seek(SeekFrom::End(-8))?;
    let mut magic = [0u8; 8];
    file.read_exact(&mut magic)?;

    if &magic == EMBEDDED_EXEC_MAGIC && file_len >= FOOTER_V2_LEN as u64 {
        file.seek(SeekFrom::End(-(FOOTER_V2_LEN as i64)))?;
        let mut footer = [0u8; FOOTER_V2_LEN];
        file.read_exact(&mut footer)?;
        let kkb_len = u64::from_be_bytes(footer[0..8].try_into().unwrap());
        let meta_len = u64::from_be_bytes(footer[8..16].try_into().unwrap());
        if let Some(total) = kkb_len
            .checked_add(meta_len)
            .and_then(|s| s.checked_add(FOOTER_V2_LEN as u64))
        {
            if kkb_len > 0 && meta_len > 0 && total <= file_len {
                return Ok(file_len - total);
            }
        }
    } else if &magic == EMBEDDED_EXEC_MAGIC_V1 {
        file.seek(SeekFrom::End(-(FOOTER_V1_LEN as i64)))?;
        let mut footer = [0u8; FOOTER_V1_LEN];
        file.read_exact(&mut footer)?;
        let payload_len = u64::from_be_bytes(footer[0..8].try_into().unwrap());
        if payload_len > 0 && payload_len <= file_len - FOOTER_V1_LEN as u64 {
            return Ok(file_len - FOOTER_V1_LEN as u64 - payload_len);
        }
    }
    Ok(file_len)
}

fn compile_target(opts: &BuildOpts) -> Result<(HostBytecode, String, BuildCapabilities), String> {
    let is_file = crate::manifest::classify_cli_target_path(&opts.path)?;
    let typecheck = !opts.no_typecheck;
    if is_file {
        if opts.package.is_some() || opts.bin.is_some() || opts.example.is_some() {
            return Err(
                "`-p` / `--bin` / `--example` can only be used when building an Umibudo package or workspace"
                    .to_string(),
            );
        }
        let caps = BuildCapabilities::resolve(None, opts)?;
        let allow_macros = caps.profile != BuildProfile::Pure;
        let host = Host::new()
            .with_typecheck(typecheck)
            .with_macros(allow_macros);
        let source = crate::manifest::read_source_nofollow_bounded(&opts.path)?;
        let bc = host.compile_bytecode(source).map_err(|e| e.to_string())?;
        let stem = opts
            .path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("app")
            .to_string();
        Ok((bc, stem, caps))
    } else {
        let ws_ctx = WorkspaceContext::discover(&opts.path)?;
        let member = ws_ctx.select_single_package(opts.package.as_deref(), "kk build")?;
        let target = select_run_target(
            &member.root,
            &member.manifest,
            opts.bin.as_deref(),
            opts.example.as_deref(),
        )?;
        let caps = BuildCapabilities::resolve(member.manifest.build.as_ref(), opts)?;
        let allow_macros = caps.profile != BuildProfile::Pure;
        let edition = match member.manifest.pkg()?.edition.as_deref() {
            Some(ed) => Edition::parse(ed).map_err(|e| e.to_string())?,
            None => Edition::default(),
        };
        let resolve_opts = ResolveOptions {
            lock_root: ws_ctx.lock_root.clone(),
            allow_fetch: !opts.offline,
            locked: opts.locked,
            verify_lock_if_present: true,
            include_dev: target.kind == TargetKind::Example,
        };
        let module = deps::load_target_module(&ws_ctx, &member, Some(&target), &resolve_opts)?;

        let cache = PersistentCache::new(ws_ctx.lock_root.clone());
        let fp = format!(
            "build:typecheck={};macros={}",
            typecheck, allow_macros
        );
        let key = PersistentCache::compute_module_tree_key(
            &module,
            edition,
            allow_macros,
            fp.as_bytes(),
        );
        if caps.profile != BuildProfile::Pure {
            if let Some(cached_bc) = cache.load_bytecode(key, false) {
                return Ok((cached_bc, target.name, caps));
            }
        }

        let host = Host::new()
            .with_typecheck(typecheck)
            .with_macros(allow_macros)
            .with_edition(edition);
        let mut mod_cache = ModuleCache::new();
        let bc = host
            .compile_module_bytecode_with_cache(&module, &mut mod_cache)
            .map_err(|e| e.to_string())?;
        if caps.profile != BuildProfile::Pure {
            let _ = cache.store_bytecode(key, &bc);
            let _ = cache.store_module_interfaces(&mod_cache);
        }

        let name = if target.name.is_empty() {
            "app".to_string()
        } else {
            target.name
        };
        Ok((bc, name, caps))
    }
}

fn default_output_path(stem: &str, mode: BuildMode) -> PathBuf {
    match mode {
        BuildMode::Standalone => PathBuf::from(stem),
        BuildMode::Bytecode => PathBuf::from(format!("{}.kkb", stem)),
        BuildMode::EmitRust => PathBuf::from(format!("{}.rs", stem)),
    }
}

fn write_file_atomic(dest: &Path, bytes: &[u8], executable: bool) -> Result<(), String> {
    write_bytes_atomic_excl(dest, bytes, executable)
}

fn rust_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        for esc in ch.escape_default() {
            out.push(esc);
        }
    }
    out.push('"');
    out
}

fn render_rust_wrapper(kkb_bytes: &[u8], caps: &BuildCapabilities) -> String {
    let mut out = String::with_capacity(kkb_bytes.len() * 5 + 4096);
    let max_io = caps.max_io_bytes.unwrap_or(SANDBOX_MAX_READ_BYTES);
    let has_dir_caps = caps.allow_ro_dir || caps.allow_rw_dir;
    let has_exec = !caps.allow_exec.is_empty() || !caps.allow_exec_interactive.is_empty();
    let needs_stdin = caps.profile != BuildProfile::Pure;

    out.push_str(&format!(
        "// Generated by `kk build --emit-rust` (profile: {}). Verified .kkb v2 bytecode bundle.\n",
        caps.profile_str()
    ));
    out.push_str("#![forbid(unsafe_code)]\n\n");

    let mut std_imports: Vec<&str> = Vec::new();
    if !caps.allow_env.is_empty() {
        std_imports.push("collections::BTreeMap");
    }
    if has_dir_caps {
        std_imports.push("collections::BTreeSet");
        std_imports.push("fs");
        std_imports.push("path::{Component, Path, PathBuf}");
    }
    if needs_stdin {
        std_imports.push("io::{self, IsTerminal as _, Read as _}");
    } else {
        std_imports.push("io");
    }
    if std_imports.len() == 1 {
        out.push_str(&format!("use std::{};\n", std_imports[0]));
    } else {
        out.push_str(&format!("use std::{{{}}};\n", std_imports.join(", ")));
    }
    out.push_str("use kikkoscript::{Data, Host, HostBytecode, HostError};\n\n");

    if needs_stdin {
        out.push_str(
            r#"struct PerCallStdin {
    buf: Vec<u8>,
    pos: usize,
    filled: usize,
}

impl PerCallStdin {
    fn new() -> Self {
        Self {
            buf: Vec::new(),
            pos: 0,
            filled: 0,
        }
    }
}

impl io::Read for PerCallStdin {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if self.pos < self.filled {
            let avail = &self.buf[self.pos..self.filled];
            let n = avail.len().min(out.len());
            out[..n].copy_from_slice(&avail[..n]);
            self.pos += n;
            if self.pos == self.filled {
                self.pos = 0;
                self.filled = 0;
            }
            return Ok(n);
        }
        io::stdin().read(out)
    }
}

impl io::BufRead for PerCallStdin {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.pos >= self.filled {
            let mut stdin = io::stdin();
            // Read 1 byte per syscall on interactive TTYs so `Read-Line` stops
            // at the exact `\n` without trapping unread type-ahead bytes inside
            // `PerCallStdin::buf` where `PosixTermDriver` (which shares
            // `std::io::stdin()`) or an `Exec-Interactive` child could not read
            // them.
            let chunk_len = if stdin.is_terminal() { 1 } else { 8192 };
            if self.buf.len() < chunk_len {
                self.buf.resize(chunk_len, 0);
            }
            self.pos = 0;
            self.filled = 0;
            let n = stdin.read(&mut self.buf[..chunk_len])?;
            self.filled = n;
        }
        Ok(&self.buf[self.pos..self.filled])
    }

    fn consume(&mut self, amt: usize) {
        self.pos = self.pos.saturating_add(amt).min(self.filled);
        if self.pos == self.filled {
            self.pos = 0;
            self.filled = 0;
        }
    }
}

"#,
        );
    }

    if has_dir_caps {
        out.push_str(&format!(
            r#"const ALLOW_RO_DIR: bool = {allow_ro};
const ALLOW_RW_DIR: bool = {allow_rw};

fn validate_dir_cap(flag: &str, raw: &Path) -> Result<PathBuf, String> {{
    if raw.as_os_str().is_empty() {{
        return Err(format!("Invalid directory '' for `{{}}`: path cannot be empty", flag));
    }}
    if raw.as_os_str().to_string_lossy().as_bytes().contains(&0) {{
        return Err(format!("Invalid directory '{{}}' for `{{}}`: path contains NUL byte", raw.display(), flag));
    }}
    for comp in raw.components() {{
        if matches!(comp, Component::ParentDir) {{
            return Err(format!("Invalid directory '{{}}' for `{{}}`: parent traversal (`..`) is forbidden", raw.display(), flag));
        }}
    }}
    let mut clean = PathBuf::new();
    for comp in raw.components() {{
        clean.push(comp);
    }}
    if clean.as_os_str().is_empty() {{
        clean.push(".");
    }}
    let check_target = if !clean.is_absolute() {{
        let cwd = std::env::current_dir()
            .map_err(|e| format!("Invalid directory '{{}}' for `{{}}`: {{}}", raw.display(), flag, e))?;
        let mut cur = fs::canonicalize(&cwd)
            .map_err(|e| format!("Invalid directory '{{}}' for `{{}}`: {{}}", raw.display(), flag, e))?;
        for comp in clean.components() {{
            match comp {{
                Component::CurDir => {{}}
                Component::Normal(seg) => {{
                    cur.push(seg);
                    let cm = fs::symlink_metadata(&cur)
                        .map_err(|e| format!("Invalid directory '{{}}' for `{{}}`: {{}}", raw.display(), flag, e))?;
                    if cm.file_type().is_symlink() {{
                        return Err(format!("Invalid directory '{{}}' for `{{}}`: symlink component '{{}}' is forbidden", raw.display(), flag, cur.display()));
                    }}
                }}
                _ => {{
                    return Err(format!("Invalid directory '{{}}' for `{{}}`: disallowed path component", raw.display(), flag));
                }}
            }}
        }}
        cur
    }} else {{
        clean
    }};
    let meta = fs::symlink_metadata(&check_target)
        .map_err(|e| format!("Invalid directory '{{}}' for `{{}}`: {{}}", raw.display(), flag, e))?;
    if meta.file_type().is_symlink() {{
        return Err(format!("Invalid directory '{{}}' for `{{}}`: path cannot be a symlink", raw.display(), flag));
    }}
    if !meta.is_dir() {{
        return Err(format!("Invalid directory '{{}}' for `{{}}`: path is not a directory", raw.display(), flag));
    }}
    let canon = fs::canonicalize(&check_target)
        .map_err(|e| format!("Invalid directory '{{}}' for `{{}}`: {{}}", raw.display(), flag, e))?;
    let canon_meta = fs::symlink_metadata(&canon)
        .map_err(|e| format!("Invalid directory '{{}}' for `{{}}`: {{}}", raw.display(), flag, e))?;
    if canon_meta.file_type().is_symlink() || !canon_meta.is_dir() {{
        return Err(format!("Invalid directory '{{}}' for `{{}}`: canonical target is not a directory", raw.display(), flag));
    }}
    Ok(canon)
}}

fn peel_dir_caps(
    argv: Vec<String>,
) -> Result<(Vec<(String, PathBuf)>, Vec<(String, PathBuf)>, Vec<String>), String> {{
    let mut ro = Vec::new();
    let mut rw = Vec::new();
    let mut names = BTreeSet::new();
    let mut i = 0usize;
    while i < argv.len() {{
        let arg = argv[i].as_str();
        if arg == "--" {{
            i += 1;
            break;
        }}
        let (is_rw, inline) = if arg == "--ro-dir" {{
            (false, None)
        }} else if let Some(v) = arg.strip_prefix("--ro-dir=") {{
            (false, Some(v))
        }} else if arg == "--rw-dir" {{
            (true, None)
        }} else if let Some(v) = arg.strip_prefix("--rw-dir=") {{
            (true, Some(v))
        }} else {{
            break;
        }};
        let flag = if is_rw {{ "--rw-dir" }} else {{ "--ro-dir" }};
        if is_rw && !ALLOW_RW_DIR {{
            return Err("Runtime `--rw-dir` is disabled by this binary's build profile".to_string());
        }}
        if !is_rw && !ALLOW_RO_DIR {{
            return Err("Runtime `--ro-dir` is disabled by this binary's build profile".to_string());
        }}
        let raw_val = match inline {{
            Some(v) => {{
                i += 1;
                v
            }}
            None => {{
                i += 1;
                if i >= argv.len() {{
                    return Err(format!("Expected `[NAME=]PATH` after `{{}}`", flag));
                }}
                let v = argv[i].as_str();
                i += 1;
                v
            }}
        }};
        if raw_val.is_empty() || raw_val.bytes().any(|b| b == 0) {{
            return Err(format!("Invalid directory value for `{{}}`", flag));
        }}
        let (binding, raw_path) = match raw_val.find('=') {{
            Some(eq) if !raw_val[..eq].contains('/') && !raw_val[..eq].contains('\\') => {{
                let name = &raw_val[..eq];
                let rest = &raw_val[eq + 1..];
                let valid = name.as_bytes().first().is_some_and(|b| b.is_ascii_lowercase())
                    && name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-');
                if !valid || rest.is_empty() {{
                    return Err(format!("Invalid capability binding `{{}}` for `{{}}`", raw_val, flag));
                }}
                (name.to_string(), PathBuf::from(rest))
            }}
            _ => (if is_rw {{ "rw-dir" }} else {{ "ro-dir" }}.to_string(), PathBuf::from(raw_val)),
        }};
        if !names.insert(binding.clone()) {{
            return Err(format!("Duplicate directory capability name `{{}}`", binding));
        }}
        let canon = validate_dir_cap(flag, &raw_path)?;
        if is_rw {{
            rw.push((binding, canon));
        }} else {{
            ro.push((binding, canon));
        }}
    }}
    Ok((ro, rw, argv[i..].to_vec()))
}}

"#,
            allow_ro = caps.allow_ro_dir,
            allow_rw = caps.allow_rw_dir,
        ));
    }

    out.push_str("const EMBEDDED_KKB: &[u8] = &[\n");
    for chunk in kkb_bytes.chunks(16) {
        out.push_str("    ");
        for b in chunk {
            use std::fmt::Write as _;
            let _ = write!(out, "0x{:02x}, ", b);
        }
        out.push('\n');
    }
    out.push_str("];\n\n");

    out.push_str("fn main() {\n");
    if caps.forbid_root {
        out.push_str(
            r#"    match kikkoscript::host::current_os_all_uids() {
        Ok(uids) if !uids.contains(&0) => {}
        Ok(_) => {
            eprintln!("Fatal: Refusing to execute as root (real, effective, saved, or filesystem UID is 0 under `--forbid-root`)");
            std::process::exit(1);
        }
        Err(err) => {
            eprintln!("Fatal: Unable to verify non-root identity for `--forbid-root`: {}", err);
            std::process::exit(1);
        }
    }
"#,
        );
    }
    out.push_str("    let bytecode = HostBytecode::from_bytes(EMBEDDED_KKB)\n");
    out.push_str("        .expect(\"embedded KikkoScript .kkb bytecode must verify\");\n");
    out.push_str("    let raw_args: Vec<String> = std::env::args().skip(1).collect();\n");
    if has_dir_caps {
        out.push_str(
            r#"    let (ro_dirs, rw_dirs, args) = match peel_dir_caps(raw_args) {
        Ok(parsed) => parsed,
        Err(err) => {
            eprintln!("Fatal: {}", err);
            std::process::exit(1);
        }
    };
"#,
        );
    } else {
        out.push_str("    let args = raw_args;\n");
    }
    if !caps.allow_env.is_empty() {
        out.push_str("    let mut env_map = BTreeMap::new();\n");
        for key in &caps.allow_env {
            let lit = rust_string_literal(key);
            out.push_str(&format!(
                "    if let Ok(v) = std::env::var({lit}) {{ env_map.insert({lit}.to_string(), v); }}\n"
            ));
        }
    }
    out.push_str("    let mut stdout = io::stdout();\n");
    out.push_str("    let mut stderr = io::stderr();\n");
    if needs_stdin {
        out.push_str("    let mut stdin_reader = PerCallStdin::new();\n");
    }
    if caps.profile == BuildProfile::Pure {
        let steps = caps.step_budget.unwrap_or(PURE_DEFAULT_STEP_BUDGET);
        out.push_str(&format!(
            "    let mut host = Host::sandbox({}).with_macros(false)\n",
            steps
        ));
    } else {
        out.push_str("    let mut host = Host::new()\n");
        if let Some(steps) = caps.step_budget {
            out.push_str(&format!("        .with_step_budget({})\n", steps));
        }
    }
    if let Some(mem) = caps.memory_budget {
        out.push_str(&format!("        .with_memory_budget({})\n", mem));
    }
    out.push_str("        .with_stdout(&mut stdout)\n");
    out.push_str("        .with_stderr(&mut stderr)\n");
    out.push_str("        .with_exit()\n");
    out.push_str("        .with_args(args)\n");
    if needs_stdin {
        out.push_str(&format!(
            "        .with_stdin_max_bytes(&mut stdin_reader, {})\n",
            max_io
        ));
        out.push_str(&format!(
            "        .with_posix_read_password_max_bytes({})\n",
            max_io.min(CLI_MAX_PASSWORD_BYTES)
        ));
        out.push_str("        .with_real_tty()\n");
        out.push_str("        .with_os_pid()\n");
        out.push_str("        .with_os_cwd()\n");
        out.push_str("        .with_os_which()\n");
        out.push_str("        .with_os_uid()\n");
        out.push_str("        .with_csprng()\n");
    }
    if caps.allow_term {
        out.push_str("        .with_posix_term()\n");
    }
    if caps.allow_clock {
        out.push_str("        .with_clock()\n");
        out.push_str("        .with_clock_sleep()\n");
    }
    if !caps.allow_env.is_empty() {
        out.push_str("        .with_env_map(env_map)\n");
    }
    if caps.allow_mktemp {
        out.push_str(&format!(
            "        .with_mktemp_dir_max_bytes(std::env::temp_dir(), {})\n",
            max_io
        ));
    }
    if caps.max_io_bytes.is_some() || caps.allow_shell || has_exec {
        out.push_str(&format!(
            "        .with_exec_max_output_bytes({})\n",
            max_io
        ));
    }
    if !caps.allow_exec_env.is_empty() {
        let items: Vec<String> = caps
            .allow_exec_env
            .iter()
            .map(|s| rust_string_literal(s))
            .collect();
        out.push_str(&format!(
            "        .with_exec_env_allowlist([{}])\n",
            items.join(", ")
        ));
    }
    if !caps.allow_tcp.is_empty() {
        let items: Vec<String> = caps
            .allow_tcp
            .iter()
            .map(|(h, p)| format!("({}.to_string(), {}u16)", rust_string_literal(h), p))
            .collect();
        out.push_str(&format!(
            "        .with_tcp_host_port_allowlist([{}]);\n",
            items.join(", ")
        ));
    } else {
        out.push_str("        .forbid_net();\n");
    }

    if has_dir_caps {
        out.push_str("    host = host.with_dir_cap_handlers();\n");
        if has_exec {
            out.push_str("    let mut cwd_roots: Vec<PathBuf> = Vec::new();\n");
            out.push_str(&format!(
                "    for (name, dir) in ro_dirs {{\n        cwd_roots.push(dir.clone());\n        host = host.with_ro_dir_max_bytes(name, &dir, {});\n    }}\n",
                max_io
            ));
            out.push_str(&format!(
                "    for (name, dir) in rw_dirs {{\n        cwd_roots.push(dir.clone());\n        host = host.with_rw_dir_max_bytes(name, &dir, {}, {});\n    }}\n",
                max_io, max_io
            ));
            if caps.allow_mktemp {
                out.push_str("    cwd_roots.push(std::env::temp_dir());\n");
            }
        } else {
            out.push_str(&format!(
                "    for (name, dir) in ro_dirs {{\n        host = host.with_ro_dir_max_bytes(name, &dir, {});\n    }}\n",
                max_io
            ));
            out.push_str(&format!(
                "    for (name, dir) in rw_dirs {{\n        host = host.with_rw_dir_max_bytes(name, &dir, {}, {});\n    }}\n",
                max_io, max_io
            ));
        }
    }

    if caps.allow_shell {
        out.push_str("    host = host.with_shell();\n");
    } else if has_exec {
        out.push_str("    host = host.forbid_shell();\n");
        if has_dir_caps {
            out.push_str(
                "    host = if cwd_roots.is_empty() {\n        host.forbid_exec_explicit_cwd()\n    } else {\n        host.with_exec_cwd_roots(cwd_roots)\n    };\n",
            );
        } else if caps.allow_mktemp {
            out.push_str("    host = host.with_exec_cwd_roots([std::env::temp_dir()]);\n");
        } else {
            out.push_str("    host = host.forbid_exec_explicit_cwd();\n");
        }
        if !caps.allow_exec.is_empty() {
            let items: Vec<String> = caps
                .allow_exec
                .iter()
                .map(|s| rust_string_literal(s))
                .collect();
            out.push_str(&format!(
                "    host = host.with_exec_proc_allowlist([{}]);\n",
                items.join(", ")
            ));
        }
        if !caps.allow_exec_interactive.is_empty() {
            let items: Vec<String> = caps
                .allow_exec_interactive
                .iter()
                .map(|s| rust_string_literal(s))
                .collect();
            out.push_str(&format!(
                "    host = host.with_exec_interactive_allowlist([{}]);\n",
                items.join(", ")
            ));
        }
    } else {
        out.push_str("    host = host.forbid_shell();\n");
    }

    out.push_str("    match host.run_bytecode(bytecode) {\n");
    out.push_str("        Ok(val) => {\n");
    out.push_str("            if val != Data::Unit {\n");
    out.push_str("                println!(\"{}\", val);\n");
    out.push_str("            }\n");
    out.push_str("        }\n");
    out.push_str("        Err(HostError::Exit(code)) => std::process::exit(code),\n");
    out.push_str("        Err(err) => {\n");
    out.push_str("            eprintln!(\"Fatal: {}\", err);\n");
    out.push_str("            std::process::exit(1);\n");
    out.push_str("        }\n");
    out.push_str("    }\n");
    out.push_str("}\n");
    out
}

/// Builds a verified `.kkb` bytecode artifact, standalone least-privilege
/// self-executing binary (`KKBEXEC2`), or embeddable Rust wrapper from a `.kk`
/// file or Umibudo package / workspace member.
pub fn build(opts: BuildOpts) -> Result<(), String> {
    let (bytecode, stem, caps) = compile_target(&opts)?;
    let kkb_bytes = bytecode.to_bytes().map_err(|e| e.to_string())?;
    let output_path = opts
        .output
        .unwrap_or_else(|| default_output_path(&stem, opts.mode));

    match opts.mode {
        BuildMode::Bytecode => write_file_atomic(&output_path, &kkb_bytes, false),
        BuildMode::EmitRust => {
            let src = render_rust_wrapper(&kkb_bytes, &caps);
            write_file_atomic(&output_path, src.as_bytes(), false)
        }
        BuildMode::Standalone => {
            let meta_bytes = caps.to_ii_bytes()?;
            if meta_bytes.len() > MAX_META_II_BYTES {
                return Err("Serialized build capability policy exceeds 64 KiB limit".to_string());
            }
            let exe_path = std::env::current_exe()
                .map_err(|e| format!("Unable to locate current `kk` executable: {}", e))?;
            let base_len = base_exe_len(&exe_path)
                .map_err(|e| format!("Unable to inspect `kk` executable: {}", e))?;
            let base_file = File::open(&exe_path)
                .map_err(|e| format!("Unable to read `kk` executable: {}", e))?;
            let base_len_usize = usize::try_from(base_len).map_err(|_| {
                "Base `kk` executable size exceeds addressable memory".to_string()
            })?;
            let total_len = base_len_usize
                .checked_add(kkb_bytes.len())
                .and_then(|n| n.checked_add(meta_bytes.len()))
                .and_then(|n| n.checked_add(FOOTER_V2_LEN))
                .ok_or_else(|| {
                    "Standalone executable size overflows addressable memory".to_string()
                })?;
            let mut bundle = Vec::with_capacity(total_len);
            base_file
                .take(base_len)
                .read_to_end(&mut bundle)
                .map_err(|e| format!("Unable to copy `kk` runtime bytes: {}", e))?;

            let digest = compute_v2_digest(&kkb_bytes, &meta_bytes);
            bundle.extend_from_slice(&kkb_bytes);
            bundle.extend_from_slice(&meta_bytes);
            bundle.extend_from_slice(&(kkb_bytes.len() as u64).to_be_bytes());
            bundle.extend_from_slice(&(meta_bytes.len() as u64).to_be_bytes());
            bundle.extend_from_slice(&digest);
            bundle.extend_from_slice(EMBEDDED_EXEC_MAGIC);

            write_file_atomic(&output_path, &bundle, true)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn temp_dir(label: &str) -> PathBuf {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "kk_cli_build_{}_{}_{}",
            label,
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn build_bytecode_emit_rust_and_standalone_round_trip() {
        let dir = temp_dir("modes");
        let script = dir.join("hello.kk");
        fs::write(
            &script,
            r#"#!/usr/bin/env kk run
use std.io.{ println, exit }
use std.os.{ args }

println ("args=" ~ (str-join "," (args ())))
exit 5
"#,
        )
        .unwrap();

        // 1. `--bytecode` produces verified deterministic `.kkb` runnable via `kk run`.
        let kkb_out = dir.join("hello.kkb");
        build(BuildOpts {
            path: script.clone(),
            output: Some(kkb_out.clone()),
            mode: BuildMode::Bytecode,
            ..BuildOpts::default()
        })
        .expect("build --bytecode must succeed");
        let kkb_bytes = fs::read(&kkb_out).unwrap();
        assert!(kikkoscript::common::bytecode::has_bytecode_magic(&kkb_bytes));

        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let outcome = crate::run::run_with_streams(
            crate::cli::RunOpts {
                path: kkb_out.clone(),
                script_args: vec!["one".to_string(), "two".to_string()],
                ..crate::cli::RunOpts::default()
            },
            &mut stdout,
            &mut stderr,
            None,
        )
        .expect("running .kkb file via kk run must succeed");
        assert_eq!(outcome, crate::run::RunOutcome::Exit(5));
        assert_eq!(String::from_utf8(stdout).unwrap(), "args=one,two\n");

        // 2. `--emit-rust` defaults to least-privilege `cli` profile with ZERO `.with_shell()`.
        let rs_out = dir.join("hello.rs");
        build(BuildOpts {
            path: script.clone(),
            output: Some(rs_out.clone()),
            mode: BuildMode::EmitRust,
            ..BuildOpts::default()
        })
        .expect("build --emit-rust must succeed");
        let rs_text = fs::read_to_string(&rs_out).unwrap();
        assert!(rs_text.contains("const EMBEDDED_KKB: &[u8]"));
        assert!(rs_text.contains("HostBytecode::from_bytes(EMBEDDED_KKB)"));
        assert!(
            !rs_text.contains(".with_shell()"),
            "default --emit-rust must NOT emit ambient .with_shell():\n{}",
            rs_text
        );
        assert!(
            !rs_text.contains("std::env::vars()"),
            "default --emit-rust must NOT emit ambient env collection:\n{}",
            rs_text
        );
        assert!(
            !rs_text.contains(".with_posix_term()"),
            "default --emit-rust must NOT attach .with_posix_term() unless --allow-term is set:\n{}",
            rs_text
        );
        assert!(
            !rs_text.contains("stdin.lock()"),
            "default --emit-rust must NOT hold stdin.lock() across VM execution:\n{}",
            rs_text
        );
        assert!(rs_text.contains("struct PerCallStdin"));
        assert!(rs_text.contains(".forbid_shell()"));
        assert!(rs_text.contains(".forbid_net()"));

        // 3. Standalone binary embeds an authenticated `KKBEXEC2` trailer that decodes identically
        // and rejects any 1-byte tamper of capability metadata.
        let bin_out = dir.join("hello-bin");
        build(BuildOpts {
            path: script,
            output: Some(bin_out.clone()),
            mode: BuildMode::Standalone,
            ..BuildOpts::default()
        })
        .expect("build standalone must succeed");
        let (extracted, caps) = read_embedded_payload_and_caps(&bin_out)
            .expect("read trailer")
            .expect("standalone binary must contain KKBEXEC2 trailer");
        assert_eq!(extracted, kkb_bytes);
        assert_eq!(caps.profile, BuildProfile::Cli);
        assert!(!caps.allow_shell);
        assert!(caps.allow_env.is_empty());

        // Flip 1 bit in the embedded capability `.ii` metadata -> SHA-256 must fail closed.
        let mut tampered = fs::read(&bin_out).unwrap();
        let meta_pos = tampered.len() - FOOTER_V2_LEN - 2;
        tampered[meta_pos] ^= 0x01;
        let bad_bin = dir.join("hello-bin-tampered");
        fs::write(&bad_bin, &tampered).unwrap();
        let tamper_err = read_embedded_payload_and_caps(&bad_bin)
            .expect_err("tampered KKBEXEC2 capability policy must fail SHA-256");
        assert!(
            tamper_err.to_string().contains("SHA-256"),
            "got: {}",
            tamper_err
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn build_capabilities_resolve_trust_boundaries_ii_roundtrip_and_exec_env_validation() {
        let cfg = BuildProfileConfig {
            profile: Some("script".to_string()),
            forbid_root: Some(true),
            allow_exec: vec!["git".to_string()],
            allow_exec_interactive: vec!["less".to_string()],
            allow_exec_env: vec!["PATH".to_string(), "HOME".to_string(), "LC_ALL".to_string()],
            allow_env: vec!["USER".to_string()],
            allow_tcp: vec!["127.0.0.1:443".to_string()],
            allow_clock: Some(true),
            allow_mktemp: Some(true),
            allow_term: Some(true),
            allow_ro_dir: Some(true),
            allow_rw_dir: Some(true),
            allow_shell: Some(false),
            max_io_bytes: Some(16 * 1024 * 1024),
            step_budget: Some(2_000_000),
            memory_budget: Some(32 * 1024 * 1024),
        };

        // Without `--trust-manifest-caps`: security restrictions (`forbid-root`) ARE honored,
        // `max-io-bytes` above default is clamped to `SANDBOX_MAX_READ_BYTES`, and all opt-in
        // capabilities (including `allow-term`, `allow-ro-dir`, `allow-rw-dir`, `allow-exec-*`)
        // are ignored.
        let untrusted = BuildCapabilities::resolve(Some(&cfg), &BuildOpts::default())
            .expect("untrusted resolve must succeed");
        assert_eq!(untrusted.profile, BuildProfile::Cli);
        assert!(untrusted.forbid_root);
        assert!(!untrusted.allow_term);
        assert!(!untrusted.allow_ro_dir);
        assert!(!untrusted.allow_rw_dir);
        assert!(!untrusted.allow_mktemp);
        assert!(untrusted.allow_exec.is_empty());
        assert!(untrusted.allow_exec_interactive.is_empty());
        assert!(untrusted.allow_exec_env.is_empty());
        assert_eq!(untrusted.max_io_bytes, Some(SANDBOX_MAX_READ_BYTES));

        // Lowering `max-io-bytes` below default from manifest IS honored without `--trust-manifest-caps`.
        let lower_cfg = BuildProfileConfig {
            max_io_bytes: Some(4096),
            ..BuildProfileConfig::default()
        };
        let lowered = BuildCapabilities::resolve(Some(&lower_cfg), &BuildOpts::default())
            .expect("lowering max-io-bytes without trust must succeed");
        assert_eq!(lowered.max_io_bytes, Some(4096));

        // With `--trust-manifest-caps`: all manifest capabilities apply and `.ii` round-trips identically.
        let trusted = BuildCapabilities::resolve(
            Some(&cfg),
            &BuildOpts {
                trust_manifest_caps: true,
                ..BuildOpts::default()
            },
        )
        .expect("trusted resolve must succeed");
        assert_eq!(trusted.profile, BuildProfile::Script);
        assert!(trusted.forbid_root);
        assert!(trusted.allow_term);
        assert!(trusted.allow_ro_dir);
        assert!(trusted.allow_rw_dir);
        assert_eq!(trusted.allow_exec, vec!["git".to_string()]);
        assert_eq!(trusted.allow_exec_interactive, vec!["less".to_string()]);
        assert_eq!(
            trusted.allow_exec_env,
            vec!["HOME".to_string(), "LC_ALL".to_string(), "PATH".to_string()]
        );
        assert_eq!(trusted.max_io_bytes, Some(16 * 1024 * 1024));

        let ii_bytes = trusted.to_ii_bytes().expect("serialize caps");
        let decoded = BuildCapabilities::from_ii_bytes(&ii_bytes).expect("decode caps");
        assert_eq!(decoded, trusted);

        // `from_ii_bytes` rejects payloads exceeding `MAX_META_II_BYTES` upfront.
        let oversized_ii = vec![b' '; MAX_META_II_BYTES + 1];
        assert!(
            BuildCapabilities::from_ii_bytes(&oversized_ii).is_err(),
            "from_ii_bytes must reject oversized payloads"
        );

        // `max-io-bytes` above `MAX_CLI_IO_BYTES` is rejected by `BuildCapabilities::resolve`.
        assert!(
            BuildCapabilities::resolve(
                None,
                &BuildOpts {
                    max_io_bytes: Some(MAX_CLI_IO_BYTES + 1),
                    ..BuildOpts::default()
                },
            )
            .is_err()
        );

        // Forbidden injection keys in `--allow-exec-env` are rejected.
        for bad_key in [
            "LD_PRELOAD",
            "ld_library_path",
            "DYLD_INSERT_LIBRARIES",
            "BASH_FUNC_foo",
            "BASH_ENV",
            "ENV",
            "IFS",
            "PROMPT_COMMAND",
            "GCONV_PATH",
            "LOCPATH",
            "HOSTALIASES",
            "RESOLV_HOST_CONF",
            "NIX_CONFIG",
            "NIX_SSL_CERT_FILE",
            "FOO=BAR",
            "BAD\0KEY",
        ] {
            let res = BuildCapabilities::resolve(
                None,
                &BuildOpts {
                    allow_exec_env: vec![bad_key.to_string()],
                    ..BuildOpts::default()
                },
            );
            assert!(
                res.is_err(),
                "expected forbidden --allow-exec-env key `{}` to fail",
                bad_key
            );
        }
    }

    #[test]
    fn peel_standalone_dir_caps_respects_flags_separator_and_validation() {
        let dir = temp_dir("peel");
        let ro = dir.join("ro");
        let rw = dir.join("rw");
        fs::create_dir_all(&ro).unwrap();
        fs::create_dir_all(&rw).unwrap();

        // 1. When neither allow_ro_dir nor allow_rw_dir is set, argv passes through untouched.
        let cli_caps = BuildCapabilities::for_profile(BuildProfile::Cli);
        let raw = vec![
            "--ro-dir".to_string(),
            format!("repo={}", ro.display()),
            "arg1".to_string(),
        ];
        let untouched = peel_standalone_dir_caps(&cli_caps, raw.clone()).unwrap();
        assert!(untouched.ro_dirs.is_empty());
        assert!(untouched.rw_dirs.is_empty());
        assert_eq!(untouched.script_args, raw);

        // 2. With allow_ro_dir only: `--ro-dir` peels, `--rw-dir` is rejected, `--` stops peeling.
        let mut ro_only = BuildCapabilities::for_profile(BuildProfile::Cli);
        ro_only.allow_ro_dir = true;
        let peeled = peel_standalone_dir_caps(
            &ro_only,
            vec![
                format!("--ro-dir=repo={}", ro.display()),
                "--".to_string(),
                "--ro-dir".to_string(),
                "literal-arg".to_string(),
            ],
        )
        .unwrap();
        assert_eq!(peeled.ro_dirs.len(), 1);
        assert_eq!(peeled.ro_dirs[0].0, "repo");
        assert_eq!(peeled.ro_dirs[0].1, fs::canonicalize(&ro).unwrap());
        assert_eq!(
            peeled.script_args,
            vec!["--ro-dir".to_string(), "literal-arg".to_string()]
        );
        let rw_err = peel_standalone_dir_caps(
            &ro_only,
            vec![format!("--rw-dir=out={}", rw.display())],
        )
        .err()
        .expect("--rw-dir must be rejected when allow_rw_dir is false");
        assert!(rw_err.contains("Runtime `--rw-dir` is disabled"));

        // 3. With both enabled: leading `--ro-dir` and `--rw-dir` peel until first non-dir-cap arg.
        let mut both = ro_only;
        both.allow_rw_dir = true;
        let both_peeled = peel_standalone_dir_caps(
            &both,
            vec![
                "--ro-dir".to_string(),
                format!("repo={}", ro.display()),
                format!("--rw-dir=out={}", rw.display()),
                "verify".to_string(),
                "--ro-dir".to_string(),
                "passed-to-script".to_string(),
            ],
        )
        .unwrap();
        assert_eq!(both_peeled.ro_dirs.len(), 1);
        assert_eq!(both_peeled.rw_dirs.len(), 1);
        assert_eq!(
            both_peeled.script_args,
            vec![
                "verify".to_string(),
                "--ro-dir".to_string(),
                "passed-to-script".to_string(),
            ]
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn dir_cap_enabled_host_registers_handlers_with_zero_runtime_dir_args_and_emits_tty_and_rel_checks() {
        let mut caps = BuildCapabilities::for_profile(BuildProfile::Cli);
        caps.allow_ro_dir = true;

        let empty_bindings = StandaloneDirBindings {
            ro_dirs: Vec::new(),
            rw_dirs: Vec::new(),
            script_args: Vec::new(),
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        let mut stdin = io::Cursor::new(Vec::<u8>::new());
        let mut host = configure_host_for_caps(&caps, empty_bindings, &mut out, &mut err, &mut stdin);

        let res: (Vec<String>, bool) = host
            .eval_str_as(
                r#"
use std.os.{ dir-caps, dir-cap }
caps = dir-caps ()
missing-ok = match dir-cap "repo" do
    | Err msg -> str-contains "Unknown directory capability" msg
    | Ok _ -> false
end
(caps, missing-ok)
"#,
            )
            .expect("dir-caps/dir-cap with zero runtime bindings must not crash with Unhandled effect");
        assert_eq!(res, (Vec::new(), true));

        // Verify `render_rust_wrapper` emits unconditional `with_dir_cap_handlers()`,
        // explicit `with_posix_read_password_max_bytes`, 1-byte TTY reads in
        // `PerCallStdin::fill_buf`, and relative intermediate symlink checks,
        // while `Pure` profile omits stdin and POSIX password prompting.
        let rendered = render_rust_wrapper(&[0x00], &caps);
        assert!(rendered.contains("host = host.with_dir_cap_handlers();"));
        assert!(rendered.contains(".with_posix_read_password_max_bytes(4096)"));
        assert!(rendered.contains("if stdin.is_terminal() { 1 } else { 8192 }"));
        assert!(rendered.contains("if !clean.is_absolute()"));
        assert!(rendered.contains("cm.file_type().is_symlink()"));

        let pure_rendered =
            render_rust_wrapper(&[0x00], &BuildCapabilities::for_profile(BuildProfile::Pure));
        assert!(!pure_rendered.contains(".with_stdin_max_bytes"));
        assert!(!pure_rendered.contains(".with_posix_read_password_max_bytes"));
    }
}
