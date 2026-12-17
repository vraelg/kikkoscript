use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::{self, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
};

use kikkoscript::{
    common::{bytecode::MAX_BYTECODE_BYTES, sha256::Sha256},
    Data, Host, HostBytecode, HostError, Source,
};

use crate::{
    cli::{BuildMode, BuildOpts},
    deps,
    manifest::Manifest,
    status::Status,
};

/// 8-byte trailer magic appended to standalone executables built with `kk build`.
pub const EMBEDDED_EXEC_MAGIC: &[u8; 8] = b"KKBEXEC1";
/// Fixed 24-byte trailer: `[payload_len: u64 BE][sha256_prefix: 8][magic: 8]`.
const FOOTER_LEN: usize = 24;

/// Inspects `std::env::current_exe()` for an embedded `.kkb` trailer.
///
/// Fast path for normal `kk` invocations reads only the last 24 bytes of the
/// executable and returns `None` immediately when the trailer magic is absent.
pub fn try_run_embedded_executable() -> Option<i32> {
    let exe_path = std::env::current_exe().ok()?;
    let payload = match read_embedded_payload(&exe_path) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return None,
        Err(err) => {
            Status::fatal().log(&format!(
                "Embedded standalone executable integrity check failed: {}",
                err
            ));
            return Some(1);
        }
    };

    let bytecode = match HostBytecode::from_bytes(&payload) {
        Ok(bc) => bc,
        Err(err) => {
            Status::fatal().log(&format!("Embedded bytecode verification failed: {}", err));
            return Some(1);
        }
    };

    let argv: Vec<String> = std::env::args().skip(1).collect();
    let env_map: BTreeMap<String, String> = std::env::vars().collect();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let stdin = io::stdin();
    let mut stdin_lock = stdin.lock();

    let mut host = Host::new()
        .with_io(&mut stdout)
        .with_stderr(&mut stderr)
        .with_stdin(&mut stdin_lock)
        .with_real_tty()
        .with_exit()
        .with_args(argv)
        .with_env_map(env_map)
        .with_clock()
        .with_clock_sleep()
        .with_os_pid()
        .with_os_cwd()
        .with_os_which()
        .with_os_uid()
        .with_csprng()
        .with_posix_term()
        .with_mktemp_dir(std::env::temp_dir())
        .with_shell();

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

/// Checks if `exe_path` has a valid `KKBEXEC1` appended `.kkb` trailer and
/// returns the embedded `.kkb` byte slice when present.
fn read_embedded_payload(exe_path: &Path) -> io::Result<Option<Vec<u8>>> {
    let mut file = File::open(exe_path)?;
    let file_len = file.metadata()?.len();
    if file_len < FOOTER_LEN as u64 {
        return Ok(None);
    }
    file.seek(SeekFrom::End(-(FOOTER_LEN as i64)))?;
    let mut footer = [0u8; FOOTER_LEN];
    file.read_exact(&mut footer)?;
    if &footer[16..24] != EMBEDDED_EXEC_MAGIC {
        return Ok(None);
    }
    let payload_len = u64::from_be_bytes([
        footer[0], footer[1], footer[2], footer[3], footer[4], footer[5], footer[6], footer[7],
    ]);
    if payload_len == 0
        || payload_len > MAX_BYTECODE_BYTES as u64
        || payload_len > file_len - FOOTER_LEN as u64
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Invalid embedded .kkb payload length in executable footer",
        ));
    }
    let start = file_len - FOOTER_LEN as u64 - payload_len;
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
    Ok(Some(payload))
}

/// Returns the byte offset where the base `kk` executable ends (stripping any
/// existing appended `KKBEXEC1` payload if `kk build` is invoked from a bundle).
fn base_exe_len(exe_path: &Path) -> io::Result<u64> {
    let mut file = File::open(exe_path)?;
    let file_len = file.metadata()?.len();
    if file_len < FOOTER_LEN as u64 {
        return Ok(file_len);
    }
    file.seek(SeekFrom::End(-(FOOTER_LEN as i64)))?;
    let mut footer = [0u8; FOOTER_LEN];
    file.read_exact(&mut footer)?;
    if &footer[16..24] != EMBEDDED_EXEC_MAGIC {
        return Ok(file_len);
    }
    let payload_len = u64::from_be_bytes([
        footer[0], footer[1], footer[2], footer[3], footer[4], footer[5], footer[6], footer[7],
    ]);
    if payload_len > 0 && payload_len <= file_len - FOOTER_LEN as u64 {
        Ok(file_len - FOOTER_LEN as u64 - payload_len)
    } else {
        Ok(file_len)
    }
}

fn compile_target(path: &Path, typecheck: bool) -> Result<(HostBytecode, String), String> {
    if !path.exists() {
        return Err(format!("Path '{}' does not exist", path.display()));
    }
    let mut host = Host::new().with_typecheck(typecheck);
    if path.is_file() {
        let source = Source::path(path)
            .map_err(|e| format!("Unable to read '{}': {}", path.display(), e))?;
        let bc = host.compile_bytecode(source).map_err(|e| e.to_string())?;
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("app")
            .to_string();
        Ok((bc, stem))
    } else {
        let (manifest, root) = Manifest::package(path)?;
        if let Some(ref ed) = manifest.package.edition {
            host = host.with_edition(kikkoscript::Edition::parse(ed).map_err(|e| e.to_string())?);
        }
        let module = deps::load_package_module(root, &manifest, false)?;
        let bc = host
            .compile_module_bytecode(&module)
            .map_err(|e| e.to_string())?;
        let name = if manifest.package.name.is_empty() {
            "app".to_string()
        } else {
            manifest.package.name
        };
        Ok((bc, name))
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
    let parent = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let file_name = dest
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("Invalid output path '{}'", dest.display()))?;
    let tmp = parent.join(format!(
        ".{}.kkbuild.{}.tmp",
        file_name,
        std::process::id()
    ));

    let write_res = (|| -> io::Result<()> {
        let mut f = File::create(&tmp)?;
        f.write_all(bytes)?;
        f.sync_all()?;
        #[cfg(unix)]
        if executable {
            use std::os::unix::fs::PermissionsExt;
            f.set_permissions(fs::Permissions::from_mode(0o755))?;
        }
        #[cfg(not(unix))]
        let _ = executable;
        Ok(())
    })();

    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(format!(
            "Unable to write output '{}': {}",
            dest.display(),
            err
        ));
    }

    fs::rename(&tmp, dest).map_err(|err| {
        let _ = fs::remove_file(&tmp);
        format!("Unable to finalize output '{}': {}", dest.display(), err)
    })
}

fn render_rust_wrapper(kkb_bytes: &[u8]) -> String {
    let mut out = String::with_capacity(kkb_bytes.len() * 5 + 1024);
    out.push_str("// Generated by `kk build --emit-rust`. Verified .kkb v2 bytecode bundle.\n");
    out.push_str("#![forbid(unsafe_code)]\n\n");
    out.push_str("use std::{collections::BTreeMap, io};\n");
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
    out.push_str("    let env_map: BTreeMap<String, String> = std::env::vars().collect();\n");
    out.push_str("    let mut stdout = io::stdout();\n");
    out.push_str("    let mut stderr = io::stderr();\n");
    out.push_str("    let stdin = io::stdin();\n");
    out.push_str("    let mut stdin_lock = stdin.lock();\n");
    out.push_str("    let mut host = Host::new()\n");
    out.push_str("        .with_io(&mut stdout)\n");
    out.push_str("        .with_stderr(&mut stderr)\n");
    out.push_str("        .with_stdin(&mut stdin_lock)\n");
    out.push_str("        .with_real_tty()\n");
    out.push_str("        .with_exit()\n");
    out.push_str("        .with_args(args)\n");
    out.push_str("        .with_env_map(env_map)\n");
    out.push_str("        .with_clock()\n");
    out.push_str("        .with_clock_sleep()\n");
    out.push_str("        .with_os_pid()\n");
    out.push_str("        .with_os_cwd()\n");
    out.push_str("        .with_os_which()\n");
    out.push_str("        .with_os_uid()\n");
    out.push_str("        .with_csprng()\n");
    out.push_str("        .with_posix_term()\n");
    out.push_str("        .with_mktemp_dir(std::env::temp_dir())\n");
    out.push_str("        .with_shell();\n");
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

/// Builds a verified `.kkb` bytecode artifact, standalone self-executing binary,
/// or embeddable Rust wrapper from a `.kk` file or Umibudo package.
pub fn build(opts: BuildOpts) -> Result<(), String> {
    let (bytecode, stem) = compile_target(&opts.path, !opts.no_typecheck)?;
    let kkb_bytes = bytecode.to_bytes().map_err(|e| e.to_string())?;
    let output_path = opts
        .output
        .unwrap_or_else(|| default_output_path(&stem, opts.mode));

    match opts.mode {
        BuildMode::Bytecode => write_file_atomic(&output_path, &kkb_bytes, false),
        BuildMode::EmitRust => {
            let src = render_rust_wrapper(&kkb_bytes);
            write_file_atomic(&output_path, src.as_bytes(), false)
        }
        BuildMode::Standalone => {
            let exe_path = std::env::current_exe()
                .map_err(|e| format!("Unable to locate current `kk` executable: {}", e))?;
            let base_len = base_exe_len(&exe_path)
                .map_err(|e| format!("Unable to inspect `kk` executable: {}", e))?;
            let base_file = File::open(&exe_path)
                .map_err(|e| format!("Unable to read `kk` executable: {}", e))?;
            let mut bundle = Vec::with_capacity(base_len as usize + kkb_bytes.len() + FOOTER_LEN);
            base_file
                .take(base_len)
                .read_to_end(&mut bundle)
                .map_err(|e| format!("Unable to copy `kk` runtime bytes: {}", e))?;

            let digest = Sha256::digest_bytes(&kkb_bytes);
            bundle.extend_from_slice(&kkb_bytes);
            bundle.extend_from_slice(&(kkb_bytes.len() as u64).to_be_bytes());
            bundle.extend_from_slice(&digest[..8]);
            bundle.extend_from_slice(EMBEDDED_EXEC_MAGIC);

            write_file_atomic(&output_path, &bundle, true)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
            no_typecheck: false,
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

        // 2. `--emit-rust` produces a valid Rust source file embedding the exact `.kkb`.
        let rs_out = dir.join("hello.rs");
        build(BuildOpts {
            path: script.clone(),
            output: Some(rs_out.clone()),
            mode: BuildMode::EmitRust,
            no_typecheck: false,
        })
        .expect("build --emit-rust must succeed");
        let rs_text = fs::read_to_string(&rs_out).unwrap();
        assert!(rs_text.contains("const EMBEDDED_KKB: &[u8]"));
        assert!(rs_text.contains("HostBytecode::from_bytes(EMBEDDED_KKB)"));

        // 3. Standalone binary embeds a verified `KKBEXEC1` trailer that decodes identically.
        let bin_out = dir.join("hello-bin");
        build(BuildOpts {
            path: script,
            output: Some(bin_out.clone()),
            mode: BuildMode::Standalone,
            no_typecheck: false,
        })
        .expect("build standalone must succeed");
        let extracted = read_embedded_payload(&bin_out)
            .expect("read trailer")
            .expect("standalone binary must contain KKBEXEC1 trailer");
        assert_eq!(extracted, kkb_bytes);

        let _ = fs::remove_dir_all(&dir);
    }
}
