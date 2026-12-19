use std::{
    collections::BTreeMap,
    fs::File,
    io::{self, Read, Seek, SeekFrom},
    path::{Path, PathBuf},
};

use kikkoscript::{
    common::{bytecode::MAX_BYTECODE_BYTES, sha256::Sha256},
    ii::{self, IIValue},
    kernel::{Exec, ExecInteractive, ExecProc, ExecShell, ProcError, ProcOutput},
    Data, Edition, Host, HostBytecode, HostError, ModuleCache,
};

use crate::{
    cache::PersistentCache,
    cli::{BuildMode, BuildOpts, BuildProfile},
    deps::{self, ResolveOptions},
    manifest::{
        select_run_target, validate_host_port_entry, write_bytes_atomic_excl, BuildProfileConfig,
        TargetKind, WorkspaceContext,
    },
    status::Status,
};

/// Legacy 8-byte trailer magic (supported for reading under safe `Cli` profile).
pub const EMBEDDED_EXEC_MAGIC_V1: &[u8; 8] = b"KKBEXEC1";
/// Fixed 24-byte legacy trailer: `[payload_len: u64 BE][sha256_prefix: 8][magic: 8]`.
const FOOTER_V1_LEN: usize = 24;

/// Wave 5 authenticated 8-byte trailer magic binding `.kkb` v2 bytecode and
/// `.ii` capability policy together under a full 256-bit SHA-256 digest.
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
    pub allow_exec: Vec<String>,
    pub allow_env: Vec<String>,
    pub allow_tcp: Vec<(String, u16)>,
    pub allow_clock: bool,
    pub allow_mktemp: bool,
    pub allow_shell: bool,
    pub step_budget: Option<usize>,
    pub memory_budget: Option<usize>,
}

impl BuildCapabilities {
    pub fn for_profile(profile: BuildProfile) -> Self {
        match profile {
            BuildProfile::Pure => Self {
                profile,
                allow_exec: Vec::new(),
                allow_env: Vec::new(),
                allow_tcp: Vec::new(),
                allow_clock: false,
                allow_mktemp: false,
                allow_shell: false,
                step_budget: Some(PURE_DEFAULT_STEP_BUDGET),
                memory_budget: Some(kikkoscript::SANDBOX_MEMORY_BUDGET),
            },
            BuildProfile::Cli => Self {
                profile,
                allow_exec: Vec::new(),
                allow_env: Vec::new(),
                allow_tcp: Vec::new(),
                allow_clock: true,
                allow_mktemp: false,
                allow_shell: false,
                step_budget: None,
                memory_budget: None,
            },
            BuildProfile::Script => Self {
                profile,
                allow_exec: Vec::new(),
                allow_env: Vec::new(),
                allow_tcp: Vec::new(),
                allow_clock: true,
                allow_mktemp: true,
                allow_shell: false,
                step_budget: None,
                memory_budget: None,
            },
        }
    }

    /// Merges optional `[build]` manifest defaults with explicit CLI flags.
    ///
    /// Security: untrusted `Umibudo.toml` `[build]` tables NEVER silently
    /// escalate capabilities (`profile = "script"`, `allow-shell`, `allow-exec`,
    /// `allow-env`, `allow-tcp`, `allow-mktemp = true`, or `allow-clock = true`
    /// over `pure`) unless the user explicitly passes `--trust-manifest-caps`
    /// on the CLI (and never when `--profile pure` / `--profile sandbox` is set).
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
            // Only inherit privileged capability grants from `Umibudo.toml`
            // `[build]` when explicitly opted in via `--trust-manifest-caps`
            // (and never under `--profile pure`). Narrowing grants (`false`)
            // and tighter resource budgets are always honored.
            if trust_manifest {
                caps.allow_exec.extend(cfg.allow_exec.iter().cloned());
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

        caps.allow_exec.extend(opts.allow_exec.iter().cloned());
        caps.allow_env.extend(opts.allow_env.iter().cloned());
        caps.allow_tcp.extend(opts.allow_tcp.iter().cloned());
        if let Some(v) = opts.allow_clock {
            caps.allow_clock = v;
        }
        if let Some(v) = opts.allow_mktemp {
            caps.allow_mktemp = v;
        }
        if opts.allow_shell {
            caps.allow_shell = true;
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
        self.allow_env.sort();
        self.allow_env.dedup();
        self.allow_tcp.sort();
        self.allow_tcp.dedup();

        if self.profile == BuildProfile::Pure
            && (self.allow_shell
                || !self.allow_exec.is_empty()
                || !self.allow_env.is_empty()
                || !self.allow_tcp.is_empty()
                || self.allow_clock
                || self.allow_mktemp)
        {
            return Err(
                "Profile `pure` forbids OS capabilities (`--allow-shell`, `--allow-exec`, `--allow-env`, `--allow-tcp`, `--allow-clock`, `--allow-mktemp`); use `--profile cli` or `--profile script`"
                    .to_string(),
            );
        }
        if self.allow_shell && !self.allow_exec.is_empty() {
            return Err(
                "Cannot combine `--allow-shell` with `--allow-exec` on `kk build`".to_string(),
            );
        }
        for prog in &self.allow_exec {
            if prog.trim().is_empty() || prog.contains(['\0', '\n', '\r']) {
                return Err(format!("Invalid executable allowlist entry `{}`", prog));
            }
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
        m.insert(kw("allow-shell"), IIValue::Bool(self.allow_shell));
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
        let text = std::str::from_utf8(bytes)
            .map_err(|_| "Embedded capability metadata is not valid UTF-8".to_string())?;
        let val = ii::parse(text).map_err(|e| format!("Invalid embedded capability .ii: {}", e))?;
        let IIValue::Map(m) = val else {
            return Err("Embedded capability metadata must be an .ii map".to_string());
        };
        let allowed_keys = [
            "schema",
            "profile",
            "allow-exec",
            "allow-env",
            "allow-tcp",
            "allow-clock",
            "allow-mktemp",
            "allow-shell",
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

        let parse_str_list = |key: &str| -> Result<Vec<String>, String> {
            let Some(IIValue::List(items)) = m.get(&kw(key)) else {
                return Err(format!("Missing embedded capability list `:{}`", key));
            };
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                let IIValue::Str(s) = item else {
                    return Err(format!("Non-string entry in embedded `:{}`", key));
                };
                out.push(s.clone());
            }
            Ok(out)
        };
        let parse_bool = |key: &str| -> Result<bool, String> {
            match m.get(&kw(key)) {
                Some(IIValue::Bool(b)) => Ok(*b),
                _ => Err(format!("Missing embedded boolean `:{}`", key)),
            }
        };
        let parse_opt_usize = |key: &str| -> Result<Option<usize>, String> {
            match m.get(&kw(key)) {
                Some(IIValue::None) => Ok(None),
                Some(IIValue::Some(inner)) => match inner.as_ref() {
                    IIValue::Int(n) if *n > 0 => {
                        usize::try_from(*n).map(Some).map_err(|_| format!("Invalid `:{}`", key))
                    }
                    _ => Err(format!("Invalid positive integer for `:{}`", key)),
                },
                _ => Err(format!("Missing embedded option `:{}`", key)),
            }
        };

        let allow_exec = parse_str_list("allow-exec")?;
        let allow_env = parse_str_list("allow-env")?;
        let raw_tcp = parse_str_list("allow-tcp")?;
        let mut allow_tcp = Vec::with_capacity(raw_tcp.len());
        for ep in raw_tcp {
            allow_tcp.push(validate_host_port_entry(&ep)?);
        }
        let allow_clock = parse_bool("allow-clock")?;
        let allow_mktemp = parse_bool("allow-mktemp")?;
        let allow_shell = parse_bool("allow-shell")?;
        let step_budget = parse_opt_usize("step-budget")?;
        let memory_budget = parse_opt_usize("memory-budget")?;

        let mut caps = Self {
            profile,
            allow_exec,
            allow_env,
            allow_tcp,
            allow_clock,
            allow_mktemp,
            allow_shell,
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

fn ct_eq_32(a: &[u8], b: &[u8]) -> bool {
    if a.len() != 32 || b.len() != 32 {
        return false;
    }
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// Inspects `std::env::current_exe()` for an embedded `.kkb` trailer.
///
/// Fast path for normal `kk` invocations reads only the last 56 bytes of the
/// executable and returns `None` immediately when the trailer magic is absent.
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
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let stdin = io::stdin();
    let mut stdin_lock = stdin.lock();

    let mut host = configure_host_for_caps(
        &caps,
        argv,
        &mut stdout,
        &mut stderr,
        &mut stdin_lock,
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
    argv: Vec<String>,
    stdout: &'a mut dyn io::Write,
    stderr: &'a mut dyn io::Write,
    stdin_lock: &'a mut dyn io::BufRead,
) -> Host<'a> {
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
        .with_io(stdout)
        .with_stderr(stderr)
        .with_exit()
        .with_args(argv);

    if caps.profile != BuildProfile::Pure {
        host = host
            .with_stdin(stdin_lock)
            .with_real_tty()
            .with_os_pid()
            .with_os_cwd()
            .with_os_which()
            .with_os_uid()
            .with_csprng()
            .with_posix_term();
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

    if caps.allow_mktemp {
        host = host.with_mktemp_dir(std::env::temp_dir());
    }

    if caps.allow_shell {
        host = host.with_shell();
    } else if !caps.allow_exec.is_empty() {
        let cwd_roots: Vec<PathBuf> = if caps.allow_mktemp {
            vec![std::env::temp_dir()]
        } else {
            Vec::new()
        };
        host = host
            .with_forbid_shell()
            .with_exec_cwd_roots(cwd_roots)
            .with_exec_proc_allowlist(caps.allow_exec.iter().cloned())
            .on_effect::<ExecInteractive, Result<i64, ProcError>, _>(|_| {
                Err("Subprocess effect `Exec-Interactive` is disabled by this binary's build profile".to_string())
            });
    } else {
        host = host
            .with_forbid_shell()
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
                Err("Subprocess effect `Exec-Interactive` is disabled by this binary's build profile".to_string())
            });
    }

    if !caps.allow_tcp.is_empty() {
        host = host.with_tcp_host_port_allowlist(caps.allow_tcp.iter().cloned());
    } else {
        host = host.with_forbid_net();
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
        if !ct_eq_32(&actual_sha, expected_sha) {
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
    let mut out = String::with_capacity(kkb_bytes.len() * 5 + 2048);
    out.push_str(&format!(
        "// Generated by `kk build --emit-rust` (profile: {}). Verified .kkb v2 bytecode bundle.\n",
        caps.profile_str()
    ));
    out.push_str("#![forbid(unsafe_code)]\n\n");
    if !caps.allow_env.is_empty() {
        out.push_str("use std::{collections::BTreeMap, io};\n");
    } else {
        out.push_str("use std::io;\n");
    }
    out.push_str("use kikkoscript::{Data, Host, HostBytecode, HostError};\n\n");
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
    out.push_str("    let bytecode = HostBytecode::from_bytes(EMBEDDED_KKB)\n");
    out.push_str("        .expect(\"embedded KikkoScript .kkb bytecode must verify\");\n");
    out.push_str("    let args: Vec<String> = std::env::args().skip(1).collect();\n");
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
    if caps.profile != BuildProfile::Pure {
        out.push_str("    let stdin = io::stdin();\n");
        out.push_str("    let mut stdin_lock = stdin.lock();\n");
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
    out.push_str("        .with_io(&mut stdout)\n");
    out.push_str("        .with_stderr(&mut stderr)\n");
    out.push_str("        .with_exit()\n");
    out.push_str("        .with_args(args)\n");
    if caps.profile != BuildProfile::Pure {
        out.push_str("        .with_stdin(&mut stdin_lock)\n");
        out.push_str("        .with_real_tty()\n");
        out.push_str("        .with_os_pid()\n");
        out.push_str("        .with_os_cwd()\n");
        out.push_str("        .with_os_which()\n");
        out.push_str("        .with_os_uid()\n");
        out.push_str("        .with_csprng()\n");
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
        out.push_str("        .with_mktemp_dir(std::env::temp_dir())\n");
    }
    if caps.allow_shell {
        out.push_str("        .with_shell()\n");
    } else if !caps.allow_exec.is_empty() {
        let items: Vec<String> = caps.allow_exec.iter().map(|s| rust_string_literal(s)).collect();
        out.push_str("        .with_forbid_shell()\n");
        if caps.allow_mktemp {
            out.push_str("        .with_exec_cwd_roots([std::env::temp_dir()])\n");
        } else {
            out.push_str("        .with_exec_cwd_roots(std::iter::empty::<std::path::PathBuf>())\n");
        }
        out.push_str(&format!(
            "        .with_exec_proc_allowlist([{}])\n",
            items.join(", ")
        ));
    } else {
        out.push_str("        .with_forbid_shell()\n");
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
        out.push_str("        .with_forbid_net();\n");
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
            let mut bundle = Vec::with_capacity(
                base_len as usize + kkb_bytes.len() + meta_bytes.len() + FOOTER_V2_LEN,
            );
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
        assert!(rs_text.contains(".with_forbid_shell()"));
        assert!(rs_text.contains(".with_forbid_net()"));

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
}
