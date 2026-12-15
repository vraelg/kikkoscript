use std::{
    collections::BTreeSet,
    fs, io,
    path::Path,
};

use kikkoscript::{
    host::{current_os_all_uids, Host},
    kernel::{Exec, ExecProc, ExecShell, ProcError, ProcOutput},
    Data,
};

use crate::{cli::RunOpts, deps, manifest::Manifest};

/// Default VM instruction step budget when `kk run --sandbox` is active.
const CLI_SANDBOX_STEPS: usize = 5_000_000;

/// Fail-closed `--forbid-root` check rejecting real, effective, saved-set-UID,
/// or filesystem-UID 0, or any failure to inspect the current process UIDs.
fn enforce_forbid_root(uids_res: Result<[i64; 4], String>) -> Result<(), String> {
    let uids = uids_res.map_err(|err| {
        format!(
            "Unable to verify non-root identity for `--forbid-root`: {}",
            err
        )
    })?;
    if uids.iter().any(|&u| u == 0) {
        return Err(
            "Refusing to execute as root (real, effective, saved, or filesystem UID is 0 under `--forbid-root`)"
                .to_string(),
        );
    }
    Ok(())
}

/// Validates that a CLI capability directory argument exists and resolves to a
/// real directory before any script is read or compiled.
fn validate_cli_dir(flag: &str, dir: &Path) -> Result<(), String> {
    let meta = fs::metadata(dir).map_err(|err| {
        format!(
            "Invalid directory '{}' for `{}`: {}",
            dir.display(),
            flag,
            err
        )
    })?;
    if !meta.is_dir() {
        return Err(format!(
            "Invalid directory '{}' for `{}`: path is not a directory",
            dir.display(),
            flag
        ));
    }
    Ok(())
}

pub fn run(opts: RunOpts) -> Result<(), String> {
    let mut stdout = io::stdout();
    let result = run_with_writer(opts, &mut stdout)?;
    if result != Data::Unit {
        println!("{}", result);
    }
    Ok(())
}

pub fn run_with_writer(opts: RunOpts, writer: &mut dyn io::Write) -> Result<Data, String> {
    if opts.forbid_root {
        enforce_forbid_root(current_os_all_uids())?;
    }

    let mut host = if opts.sandbox {
        Host::sandbox(CLI_SANDBOX_STEPS).with_macros(false)
    } else {
        Host::new()
    };
    host = host.with_io(writer);

    // Validate and register jailed read-only and read-write `Dir-Cap` capabilities
    // (strictly decoupled from ambient `Read-File`/`Read-Bytes` read-root).
    let mut bound_names: BTreeSet<String> = BTreeSet::new();
    let mut allowed_cwd_roots: Vec<std::path::PathBuf> = Vec::new();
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
    if opts.allow_shell {
        host = host.with_shell();
    } else if !opts.allow_exec.is_empty() {
        host = host
            .with_exec_cwd_roots(allowed_cwd_roots)
            .with_exec_proc_allowlist(opts.allow_exec.iter().cloned());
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
            });
    }

    if opts.forbid_net {
        host = host.with_forbid_net();
    }

    if !opts.path.exists() {
        return Err(format!("Path '{}' does not exist", opts.path.display()));
    }

    let allow_fetch = !opts.sandbox && !opts.forbid_net;
    let result = if opts.path.is_file() {
        host.eval_file(&opts.path).map_err(|e| e.to_string())?
    } else {
        let (manifest, root) = Manifest::package(&opts.path)?;
        if let Some(ref ed) = manifest.package.edition {
            host = host.with_edition(kikkoscript::Edition::parse(ed)?);
        }
        let module = deps::load_package_module(root, &manifest, allow_fetch)?;
        host.eval_module(&module).map_err(|e| e.to_string())?
    };

    Ok(result)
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
    Err _ -> False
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
    Ok () -> True
    Err _ -> False
end
staged = match (mktemp-dir "stage") do
    Ok s -> match (dir-lstat s.dir ".") do
        Ok st -> st.mode == 448
        Err _ -> False
    end
    Err _ -> False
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
        fs::write(&shell_script, "effect Exec-Shell\nExec-Shell \"echo nope\"\n").unwrap();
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
            "effect Tcp-Open\nTcp-Open (Tcp-Target { host = \"127.0.0.1\", port = 80 })",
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
}
