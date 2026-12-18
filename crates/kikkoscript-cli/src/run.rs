use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::{Component, Path, PathBuf},
};

use kikkoscript::{
    host::{current_os_all_uids, Host, HostError},
    kernel::{Exec, ExecInteractive, ExecProc, ExecShell, ProcError, ProcOutput},
    Data, Edition, ModuleCache,
};

use crate::{
    cache::PersistentCache,
    cli::RunOpts,
    deps::{self, ResolveOptions},
    manifest::{select_run_target, TargetKind, WorkspaceContext},
};

/// Default VM instruction step budget when `kk run --sandbox` is active.
const CLI_SANDBOX_STEPS: usize = 5_000_000;

/// Result of executing a script or package via [`run_with_streams`].
#[derive(Debug, PartialEq)]
pub enum RunOutcome {
    Value(Data),
    Exit(i32),
}

/// Fail-closed `--forbid-root` check rejecting real, effective, saved-set-UID,
/// or filesystem-UID 0, or any failure to inspect the current process UIDs.
fn enforce_forbid_root(uids_res: Result<[i64; 4], String>) -> Result<(), String> {
    let uids = uids_res.map_err(|err| {
        format!(
            "Unable to verify non-root identity for `--forbid-root`: {}",
            err
        )
    })?;
    if uids.contains(&0) {
        return Err(
            "Refusing to execute as root (real, effective, saved, or filesystem UID is 0 under `--forbid-root`)"
                .to_string(),
        );
    }
    Ok(())
}

/// Validates that a CLI capability directory argument exists, is a real
/// directory (not a symlink), and has no symlink components along its path
/// before any script is read or compiled.
fn validate_cli_dir(flag: &str, dir: &Path) -> Result<(), String> {
    let clean_dir = crate::manifest::strip_trailing_slashes(dir);
    let lmeta = fs::symlink_metadata(&clean_dir).map_err(|err| {
        format!(
            "Invalid directory '{}' for `{}`: {}",
            dir.display(),
            flag,
            err
        )
    })?;
    if lmeta.file_type().is_symlink() {
        return Err(format!(
            "Invalid directory '{}' for `{}`: path cannot be a symlink",
            dir.display(),
            flag
        ));
    }
    if !lmeta.is_dir() {
        return Err(format!(
            "Invalid directory '{}' for `{}`: path is not a directory",
            dir.display(),
            flag
        ));
    }
    let abs = if dir.is_absolute() {
        dir.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|err| format!("Unable to resolve current directory for `{}`: {}", flag, err))?
            .join(dir)
    };
    let mut cur = PathBuf::new();
    for comp in abs.components() {
        cur.push(comp);
        if matches!(
            comp,
            Component::RootDir | Component::CurDir | Component::ParentDir
        ) {
            continue;
        }
        let m = fs::symlink_metadata(&cur).map_err(|err| {
            format!(
                "Invalid directory '{}' for `{}`: component '{}' unavailable: {}",
                dir.display(),
                flag,
                cur.display(),
                err
            )
        })?;
        if m.file_type().is_symlink() {
            return Err(format!(
                "Invalid directory '{}' for `{}`: ancestor component '{}' cannot be a symlink",
                dir.display(),
                flag,
                cur.display()
            ));
        }
    }
    Ok(())
}

pub fn run(opts: RunOpts) -> Result<i32, String> {
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let stdin = io::stdin();
    let mut stdin_lock = stdin.lock();
    let stdin_opt: Option<&mut dyn io::BufRead> = if opts.allow_stdin {
        Some(&mut stdin_lock)
    } else {
        None
    };
    match run_with_streams(opts, &mut stdout, &mut stderr, stdin_opt)? {
        RunOutcome::Value(result) => {
            if result != Data::Unit {
                println!("{}", result);
            }
            Ok(0)
        }
        RunOutcome::Exit(code) => Ok(code),
    }
}

#[cfg(test)]
pub fn run_with_writer(opts: RunOpts, writer: &mut dyn io::Write) -> Result<Data, String> {
    let mut stderr = Vec::new();
    match run_with_streams(opts, writer, &mut stderr, None)? {
        RunOutcome::Value(val) => Ok(val),
        RunOutcome::Exit(0) => Ok(Data::Unit),
        RunOutcome::Exit(code) => Err(format!("Process exited with status {}", code)),
    }
}

pub fn run_with_streams<'a>(
    opts: RunOpts,
    writer: &'a mut dyn io::Write,
    err_writer: &'a mut dyn io::Write,
    stdin_reader: Option<&'a mut dyn io::BufRead>,
) -> Result<RunOutcome, String> {
    if opts.forbid_root {
        enforce_forbid_root(current_os_all_uids().map_err(|e| e.to_string()))?;
    }

    let mut host = if opts.sandbox {
        Host::sandbox(CLI_SANDBOX_STEPS).with_macros(false)
    } else {
        Host::new()
    };
    if let Some(budget) = opts.step_budget {
        host = host.with_step_budget(budget);
    }
    if let Some(mem) = opts.memory_budget {
        host = host.with_memory_budget(mem);
    }
    if let Some(frames) = opts.max_frames {
        host = host.with_max_frames(frames);
    }
    host = host
        .with_io(writer)
        .with_stderr(err_writer)
        .with_real_tty()
        .with_exit()
        .with_args(opts.script_args.iter().cloned());

    if let Some(reader) = stdin_reader {
        host = host.with_stdin(reader);
    }
    if opts.allow_term {
        host = host.with_posix_term();
    }
    if !opts.allow_env.is_empty() {
        let mut env_map = BTreeMap::new();
        for key in &opts.allow_env {
            if let Ok(val) = std::env::var(key) {
                env_map.insert(key.clone(), val);
            }
        }
        host = host.with_env_map(env_map);
    }
    if opts.allow_clock {
        host = host.with_clock().with_clock_sleep();
    }
    if opts.allow_pid {
        host = host.with_os_pid();
    }
    if opts.allow_cwd {
        host = host.with_os_cwd();
    }
    if opts.allow_which {
        host = host.with_os_which();
    }
    if let Some(threads) = opts.max_par_threads {
        host = host.with_max_parallel_threads(threads);
    }
    if opts.allow_par {
        host = host.with_par();
    }

    // Validate and register jailed read-only and read-write `Dir-Cap` capabilities
    // (strictly decoupled from ambient `Read-File`/`Read-Bytes` read-root).
    let mut bound_names: BTreeSet<String> = BTreeSet::new();
    let mut allowed_cwd_roots: Vec<PathBuf> = Vec::new();
    for (opt_name, dir_path) in &opts.ro_dirs {
        validate_cli_dir("--ro-dir", dir_path)?;
        let binding = opt_name.clone().unwrap_or_else(|| "ro-dir".to_string());
        if !bound_names.insert(binding.clone()) {
            return Err(format!(
                "Duplicate directory capability name `{}` (use `--ro-dir NAME=PATH` for distinct bindings)",
                binding
            ));
        }
        allowed_cwd_roots.push(dir_path.clone());
        host = host.with_ro_dir(binding, dir_path);
    }
    for (opt_name, dir_path) in &opts.rw_dirs {
        validate_cli_dir("--rw-dir", dir_path)?;
        let binding = opt_name.clone().unwrap_or_else(|| "rw-dir".to_string());
        if !bound_names.insert(binding.clone()) {
            return Err(format!(
                "Duplicate directory capability name `{}` (use `--rw-dir NAME=PATH` for distinct bindings)",
                binding
            ));
        }
        allowed_cwd_roots.push(dir_path.clone());
        host = host.with_rw_dir(binding, dir_path);
    }

    if opts.allow_csprng {
        host = host.with_csprng();
    }
    if opts.allow_uid {
        host = host.with_os_uid();
    }
    if let Some(ref mktemp_base) = opts.allow_mktemp {
        validate_cli_dir("--allow-mktemp", mktemp_base)?;
        allowed_cwd_roots.push(mktemp_base.clone());
        host = host.with_mktemp_dir(mktemp_base);
    }

    // Configure subprocess policy (default-deny; `--allow-exec` allows only
    // shell-free allowlisted programs with cwd confined to granted dir roots).
    if !opts.allow_exec_env.is_empty() {
        host = host.with_exec_env_allowlist(opts.allow_exec_env.iter().cloned());
    }
    if opts.allow_shell {
        host = host.with_shell();
    } else if !opts.allow_exec.is_empty() || !opts.allow_exec_interactive.is_empty() {
        host = host.with_exec_cwd_roots(allowed_cwd_roots);
        if !opts.allow_exec.is_empty() {
            host = host.with_exec_proc_allowlist(opts.allow_exec.iter().cloned());
        } else {
            host = host
                .with_forbid_shell()
                .on_effect::<Exec, String, _>(|_| {
                    Err("Subprocess effect `Exec` is disabled by default in `kk run` (re-run with `--allow-exec=PROG` or `--allow-shell`)".to_string())
                })
                .on_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(|_| {
                    Err("Subprocess effect `Exec-Proc` is disabled by default in `kk run` (re-run with `--allow-exec=PROG` or `--allow-shell`)".to_string())
                });
        }
        if !opts.allow_exec_interactive.is_empty() {
            host = host.with_exec_interactive_allowlist(opts.allow_exec_interactive.iter().cloned());
        } else {
            host = host.on_effect::<ExecInteractive, Result<i64, ProcError>, _>(|_| {
                Err("Subprocess effect `Exec-Interactive` is disabled by default in `kk run` (re-run with `--allow-exec-interactive=PROG` or `--allow-shell`)".to_string())
            });
        }
    } else if opts.forbid_shell {
        host = host.with_forbid_shell();
    } else {
        host = host
            .on_effect::<ExecShell, String, _>(|_| {
                Err("Subprocess effect `Exec-Shell` is disabled by default in `kk run` (re-run with `--allow-exec=PROG` for shell-free execution or `--allow-shell` for shell execution)".to_string())
            })
            .on_effect::<Exec, String, _>(|_| {
                Err("Subprocess effect `Exec` is disabled by default in `kk run` (re-run with `--allow-exec=PROG` or `--allow-shell`)".to_string())
            })
            .on_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(|_| {
                Err("Subprocess effect `Exec-Proc` is disabled by default in `kk run` (re-run with `--allow-exec=PROG` or `--allow-shell`)".to_string())
            })
            .on_effect::<ExecInteractive, Result<i64, ProcError>, _>(|_| {
                Err("Subprocess effect `Exec-Interactive` is disabled by default in `kk run` (re-run with `--allow-exec-interactive=PROG` or `--allow-shell`)".to_string())
            });
    }

    if opts.forbid_net {
        host = host.with_forbid_net();
    } else if !opts.allow_tcp.is_empty() {
        host = host.with_tcp_host_port_allowlist(opts.allow_tcp.iter().cloned());
    }

    if !opts.path.exists() {
        return Err(format!("Path '{}' does not exist", opts.path.display()));
    }

    let allow_fetch = !opts.sandbox && !opts.forbid_net && !opts.offline;
    let eval_res = if opts.path.is_file() {
        if opts.package.is_some() || opts.bin.is_some() || opts.example.is_some() {
            return Err(
                "`-p` / `--bin` / `--example` can only be used when running an Umibudo package or workspace"
                    .to_string(),
            );
        }
        let is_kkb_ext = opts
            .path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("kkb"));
        let mut head = [0u8; 4];
        let has_magic = fs::File::open(&opts.path)
            .and_then(|mut f| {
                use std::io::Read as _;
                f.read_exact(&mut head)
            })
            .is_ok()
            && kikkoscript::common::bytecode::has_bytecode_magic(&head);
        if is_kkb_ext || has_magic {
            let meta = fs::metadata(&opts.path)
                .map_err(|e| format!("Unable to inspect '{}': {}", opts.path.display(), e))?;
            if meta.len() > kikkoscript::common::bytecode::MAX_BYTECODE_BYTES as u64 {
                return Err(format!(
                    "Bytecode file '{}' exceeds maximum limit of {} bytes",
                    opts.path.display(),
                    kikkoscript::common::bytecode::MAX_BYTECODE_BYTES
                ));
            }
            let raw = fs::read(&opts.path)
                .map_err(|e| format!("Unable to read '{}': {}", opts.path.display(), e))?;
            let bc = if opts.sandbox {
                kikkoscript::HostBytecode::from_bytes_untrusted(&raw)
                    .map_err(|e| e.to_string())?
            } else {
                kikkoscript::HostBytecode::from_bytes(&raw).map_err(|e| e.to_string())?
            };
            host.run_bytecode(bc)
        } else {
            host.eval_file(&opts.path)
        }
    } else {
        let ws_ctx = WorkspaceContext::discover(&opts.path)?;
        let member = ws_ctx.select_single_package(opts.package.as_deref(), "kk run")?;
        let target = select_run_target(
            &member.root,
            &member.manifest,
            opts.bin.as_deref(),
            opts.example.as_deref(),
        )?;
        let edition = match member.manifest.pkg()?.edition.as_deref() {
            Some(ed) => Edition::parse(ed).map_err(|e| e.to_string())?,
            None => Edition::default(),
        };
        host = host.with_edition(edition);
        let resolve_opts = ResolveOptions {
            lock_root: ws_ctx.lock_root.clone(),
            allow_fetch,
            locked: opts.locked,
            verify_lock_if_present: true,
            include_dev: target.kind == TargetKind::Example,
        };
        let module = deps::load_target_module(&ws_ctx, &member, Some(&target), &resolve_opts)?;

        // Under `--sandbox`, never read from or write to `.umibudo/cache/`.
        if opts.sandbox {
            let mut mod_cache = ModuleCache::new();
            match host.compile_module_bytecode_with_cache(&module, &mut mod_cache) {
                Ok(bc) => host.run_bytecode(bc),
                Err(err) => Err(err),
            }
        } else {
            // Key persistent bytecode cache by module tree, edition, macro policy,
            // host-bound Dir-Cap global names, registered effect handlers, and
            // explicit forbid flags.
            let mut fp = String::from("run:");
            if opts.forbid_shell {
                fp.push_str("forbid_shell;");
            }
            if opts.forbid_net {
                fp.push_str("forbid_net;");
            }
            for name in &bound_names {
                fp.push_str("dir=");
                fp.push_str(name);
                fp.push(';');
            }
            for eff in host.registered_effect_names() {
                fp.push_str("eff=");
                fp.push_str(&eff);
                fp.push(';');
            }
            let cache = PersistentCache::new(ws_ctx.lock_root.clone());
            let key = PersistentCache::compute_module_tree_key(
                &module,
                edition,
                true,
                fp.as_bytes(),
            );
            if let Some(cached_bc) = cache.load_bytecode(key, false) {
                host.run_bytecode(cached_bc)
            } else {
                let mut mod_cache = ModuleCache::new();
                match host.compile_module_bytecode_with_cache(&module, &mut mod_cache) {
                    Ok(bc) => {
                        let _ = cache.store_bytecode(key, &bc);
                        let _ = cache.store_module_interfaces(&mod_cache);
                        host.run_bytecode(bc)
                    }
                    Err(err) => Err(err),
                }
            }
        }
    };

    match eval_res {
        Ok(val) => Ok(RunOutcome::Value(val)),
        Err(HostError::Exit(code)) => Ok(RunOutcome::Exit(code)),
        Err(e) => Err(e.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        fs,
        path::{Path, PathBuf},
        sync::atomic::{AtomicUsize, Ordering},
    };

    static COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn temp_dir(label: &str) -> PathBuf {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "kk_cli_run_{}_{}_{}",
            label,
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn find_program(names: &[&str]) -> Option<String> {
        for candidate in names {
            if Path::new(candidate).exists() {
                return Some((*candidate).to_string());
            }
        }
        if let Ok(path_var) = std::env::var("PATH") {
            for dir in std::env::split_paths(&path_var) {
                for candidate in names {
                    let p = dir.join(candidate);
                    if p.is_file() {
                        return Some(p.to_string_lossy().into_owned());
                    }
                }
            }
        }
        None
    }

    #[cfg(unix)]
    #[test]
    fn cli_run_enforces_confinement_flags_end_to_end() {
        let cat_bin = find_program(&["cat", "/bin/cat", "/usr/bin/cat"]).expect("cat binary");
        let base = temp_dir("confinement");
        let repo = base.join("repo");
        let out = base.join("out");
        let tmp_base = base.join("tmp");
        fs::create_dir_all(&repo).unwrap();
        fs::create_dir_all(&out).unwrap();
        fs::create_dir_all(&tmp_base).unwrap();
        fs::write(repo.join("input.bin"), [0xffu8, 0x00, 0x42]).unwrap();

        let script_path = base.join("kikko-plan.kk");
        fs::write(
            &script_path,
            format!(
                r#"
use std.os.{{ uid, dir-read-bytes, csprng-bytes, exec-proc, dir-write-bytes-mode, mktemp-dir, dir-lstat, default-proc }}

uid-ok = match (uid ()) do
    Ok u -> u.uid >= 0
    Err _ -> false
end
raw = match (dir-read-bytes repo "input.bin") do
    Ok b -> b
    Err _ -> bytes-empty ()
end
rand = match (csprng-bytes 4) do
    Ok b -> bytes-to-hex b
    Err _ -> ""
end
cat-hash = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{cat}"], stdin = raw }})) do
    Ok p -> sha256-hex p.stdout
    Err _ -> ""
end
wrote = match (dir-write-bytes-mode 420 out "digest.txt" (bytes-from-str cat-hash)) do
    Ok () -> true
    Err _ -> false
end
staged = match (mktemp-dir "stage") do
    Ok s -> match (dir-lstat s.dir ".") do
        Ok st -> st.mode == 448
        Err _ -> false
    end
    Err _ -> false
end
(uid-ok, str-len rand, wrote and staged, cat-hash == sha256-hex raw)
"#,
                cat = cat_bin
            ),
        )
        .unwrap();

        let opts = RunOpts {
            path: script_path.clone(),
            sandbox: false,
            allow_shell: false,
            forbid_root: true,
            forbid_shell: true,
            forbid_net: true,
            allow_exec: vec![cat_bin.clone()],
            ro_dirs: vec![(Some("repo".to_string()), repo.clone())],
            rw_dirs: vec![(Some("out".to_string()), out.clone())],
            allow_csprng: true,
            allow_uid: true,
            allow_mktemp: Some(tmp_base.clone()),
            ..RunOpts::default()
        };

        let mut sink = Vec::new();
        let res = run_with_writer(opts, &mut sink).expect("confined run succeeds");
        assert_eq!(
            res,
            Data::tuple(vec![
                Data::Boolean(true),
                Data::Integer(8),
                Data::Boolean(true),
                Data::Boolean(true),
            ])
        );
        assert!(out.join("digest.txt").is_file());

        // Exec-Shell must fail closed when `--forbid-shell` / `--allow-exec` is active.
        let shell_script = base.join("try-shell.kk");
        fs::write(&shell_script, "use std.os.{ exec-shell }\nexec-shell \"echo nope\"\n").unwrap();
        let err = run_with_writer(
            RunOpts {
                path: shell_script,
                forbid_shell: true,
                allow_exec: vec![cat_bin],
                ..RunOpts::default()
            },
            &mut sink,
        )
        .expect_err("Exec-Shell must be forbidden");
        assert!(
            err.contains("Exec-Shell is explicitly forbidden"),
            "unexpected error: {}",
            err
        );

        // Network must fail closed when `--forbid-net` is active.
        let net_script = base.join("try-net.kk");
        fs::write(
            &net_script,
            "use std.net.{ tcp-open }\ntcp-open \"127.0.0.1\" 80",
        )
        .unwrap();
        let net_err = run_with_writer(
            RunOpts {
                path: net_script,
                forbid_net: true,
                ..RunOpts::default()
            },
            &mut sink,
        )
        .expect_err("Tcp-Open must be forbidden");
        assert!(
            net_err.contains("Network access (Tcp-Open) is explicitly forbidden"),
            "unexpected error: {}",
            net_err
        );

        // Duplicate unnamed `--ro-dir` must be rejected clearly.
        let dup_err = run_with_writer(
            RunOpts {
                path: script_path,
                ro_dirs: vec![(None, repo.clone()), (None, out.clone())],
                ..RunOpts::default()
            },
            &mut sink,
        )
        .expect_err("duplicate unnamed ro-dir must fail");
        assert!(dup_err.contains("Duplicate directory capability name"));

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn forbid_root_rejects_uid0_euid0_suid0_fsuid0_and_uid_lookup_errors() {
        assert!(enforce_forbid_root(Ok([0, 0, 0, 0])).is_err());
        assert!(enforce_forbid_root(Ok([0, 1000, 1000, 1000])).is_err());
        assert!(enforce_forbid_root(Ok([1000, 0, 1000, 1000])).is_err());
        assert!(enforce_forbid_root(Ok([1000, 1000, 0, 1000])).is_err());
        assert!(enforce_forbid_root(Ok([1000, 1000, 1000, 0])).is_err());
        assert!(enforce_forbid_root(Err("procfs unavailable".to_string())).is_err());
        assert!(enforce_forbid_root(Ok([1000, 1000, 1000, 1000])).is_ok());
    }

    #[cfg(unix)]
    #[test]
    fn cli_run_supports_wave6_flags_args_exit_code_and_symlink_dir_rejection() {
        use std::os::unix::fs::symlink;

        let base = temp_dir("wave6");
        let real_dir = base.join("real");
        let nested_dir = real_dir.join("sub");
        fs::create_dir_all(&nested_dir).unwrap();
        let sym_dir = base.join("sym");
        symlink(&real_dir, &sym_dir).unwrap();

        // Direct symlink and ancestor symlink must both be rejected by `validate_cli_dir`.
        assert!(validate_cli_dir("--ro-dir", &sym_dir).is_err());
        assert!(validate_cli_dir("--ro-dir", &sym_dir.join("sub")).is_err());
        assert!(validate_cli_dir("--ro-dir", &nested_dir).is_ok());

        // End-to-end test of script args, allow-clock, allow-pid, allow-cwd, allow-which,
        // allow-stdin, stderr, and clean `Exit(42)` propagation with `defer` cleanup.
        let script = base.join("cli_app.kk");
        fs::write(
            &script,
            r#"#!/usr/bin/env kk run
use std.io.{ println, eprintln, read-line, exit }
use std.os.{ args, pid, cwd, which, clock-now }

defer (eprintln "cleanup-ran")
line = option-or "" (read-line ())
a = args ()
ok = pid () > 0 and is-ok (cwd ()) and is-some (which "sh") and clock-now () > 1700000000000
println "${line}:${str-join "," a}:${ok}"
exit 42
"#,
        )
        .unwrap();

        let opts = RunOpts {
            path: script,
            allow_clock: true,
            allow_pid: true,
            allow_cwd: true,
            allow_which: true,
            allow_stdin: true,
            step_budget: Some(1_000_000),
            script_args: vec!["--mode".to_string(), "fast".to_string()],
            ..RunOpts::default()
        };
        let mut out = Vec::new();
        let mut err_out = Vec::new();
        let mut input = io::Cursor::new(b"hello-stdin\n".to_vec());
        let outcome = run_with_streams(opts, &mut out, &mut err_out, Some(&mut input))
            .expect("script must exit cleanly with status 42");
        assert_eq!(outcome, RunOutcome::Exit(42));
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "hello-stdin:--mode,fast:true\n"
        );
        assert_eq!(String::from_utf8(err_out).unwrap(), "cleanup-ran\n");

        let _ = fs::remove_dir_all(&base);
    }
}
