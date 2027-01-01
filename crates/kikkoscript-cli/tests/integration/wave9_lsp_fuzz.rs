//! Wave 9 Differential Oracle 4a: Malformed LSP JSON-RPC Protocol Fuzzing.
//!
//! Exercises `kikkoscript_cli::run_lsp_stream_in_memory` against hostile
//! framing, huge truncated `Content-Length` headers, malformed JSON, wrong
//! JSON-RPC parameter types, path-traversal URIs, out-of-range UTF-16
//! coordinates, and randomized multi-document LSP request sequences.

#![forbid(unsafe_code)]

use kikkoscript_cli::{decode_lsp_messages, run_lsp_stream_in_memory};

fn frame(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{}", body.len(), body).into_bytes()
}

struct XorShift64(u64);

impl XorShift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn usize(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
}

#[test]
fn wave9_lsp_malformed_framing_huge_content_length_and_invalid_json_never_panic_or_oom() {
    let hostile_streams: &[&[u8]] = &[
        b"",
        b"\r\n\r\n",
        b"Content-Length: 16777216\r\n\r\n", // 16 MiB claimed, 0 bytes supplied (no OOM prealloc)
        b"Content-Length: 99999999999999999999999\r\n\r\n{}",
        b"Content-Length: -1\r\n\r\n{}",
        b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}",
        b"X-Other: 1\r\n\r\n{}",
        b"Content-Length: 4\r\n\r\n\xff\xfe\xfd\xfc",
        b"Content-Length: 10\r\n\r\n{\"a\":",
        b"Content-Length: 4\r\n\r\nnull",
        b"Content-Length: 2\r\n\r\n[]",
        b"Content-Length: 1\r\n\r\n0",
    ];

    for raw in hostile_streams {
        if let Ok((_, out)) = run_lsp_stream_in_memory(raw) {
            if !out.is_empty() {
                decode_lsp_messages(&out).expect("LSP emitted invalid framed output");
            }
        }
    }

    // Repeated 16 MiB truncated headers must finish almost instantaneously without allocating 16 MiB each.
    for _ in 0..256 {
        let res = run_lsp_stream_in_memory(b"Content-Length: 16777216\r\n\r\n");
        assert!(res.is_err());
    }
}

#[test]
fn wave9_lsp_adversarial_jsonrpc_methods_hostile_uris_and_random_mutations() {
    let hostile_bodies = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":null}"#,
        r#"{"jsonrpc":"2.0","id":"str-id","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///../../../etc/passwd","text":"x = 1\n"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///dev/zero","text":"use a.{ x }\nx + 1\n"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///mem/a.kk","text":"@pub { inc-x }\ninc-x = x -> x + 1\n"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///mem/main.kk","text":"use a.{ inc-x }\nans = inc-x 41\nans\n"}}}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///mem/main.kk"},"position":{"line":999999999,"character":999999999}}}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///mem/main.kk"},"position":{"line":-5,"character":-1}}}"#,
        r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///mem/main.kk"},"position":{"line":1,"character":7}}}"#,
        r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/semanticTokens/full","params":{"textDocument":{"uri":"file:///mem/main.kk"}}}"#,
        r#"{"jsonrpc":"2.0","id":6,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///mem/main.kk"},"range":{"start":{"line":0,"character":0},"end":{"line":99,"character":99}},"context":{"diagnostics":[]}}}"#,
        r#"{"jsonrpc":"2.0","id":7,"method":"textDocument/prepareRename","params":{"textDocument":{"uri":"file:///mem/main.kk"},"position":{"line":1,"character":7}}}"#,
        r#"{"jsonrpc":"2.0","id":8,"method":"textDocument/rename","params":{"textDocument":{"uri":"file:///mem/main.kk"},"position":{"line":1,"character":7},"newName":"add-one"}}"#,
        r#"{"jsonrpc":"2.0","id":9,"method":"textDocument/rename","params":{"textDocument":{"uri":"file:///mem/main.kk"},"position":{"line":1,"character":7},"newName":"123bad@name"}}"#,
        r#"{"jsonrpc":"2.0","id":10,"method":"textDocument/signatureHelp","params":{"textDocument":{"uri":"file:///mem/main.kk"},"position":{"line":1,"character":12}}}"#,
        r#"{"jsonrpc":"2.0","id":11,"method":"textDocument/documentSymbol","params":{"textDocument":{"uri":"file:///mem/main.kk"}}}"#,
        r#"{"jsonrpc":"2.0","id":12,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///mem/main.kk"},"position":{"line":1,"character":10}}}"#,
        r#"{"jsonrpc":"2.0","id":13,"method":"textDocument/formatting","params":{"textDocument":{"uri":"file:///mem/main.kk"}}}"#,
        r#"{"jsonrpc":"2.0","id":14,"method":"unknown/method","params":[1,2,3]}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///mem/a.kk"},"contentChanges":[{"text":"@pub { inc-x }\ninc-x = \"broken\n"}]}}"#,
        r#"{"jsonrpc":"2.0","id":15,"method":"textDocument/semanticTokens/full","params":{"textDocument":{"uri":"file:///mem/a.kk"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///mem/a.kk"}}}"#,
        r#"{"jsonrpc":"2.0","id":16,"method":"shutdown","params":null}"#,
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ];

    let mut session = Vec::new();
    for body in hostile_bodies {
        session.extend_from_slice(&frame(body));
    }
    let (clean, out) = run_lsp_stream_in_memory(&session).expect("adversarial session completes");
    assert!(clean, "clean exit expected after shutdown + exit");
    let decoded = decode_lsp_messages(&out).expect("all emitted frames must be valid JSON-RPC");
    assert!(decoded.len() >= 10, "expected diagnostics and responses");

    // Deterministic mutation fuzzing across 400 mutated LSP frames.
    let mut rng = XorShift64(0x2026_1218_cafe_babe);
    let mut buf = Vec::with_capacity(512);
    for _ in 0..400 {
        buf.clear();
        let base = hostile_bodies[rng.usize(hostile_bodies.len())].as_bytes();
        let framed = frame(std::str::from_utf8(base).unwrap());
        buf.extend_from_slice(&framed);
        let flips = 1 + rng.usize(5);
        for _ in 0..flips {
            if !buf.is_empty() {
                let idx = rng.usize(buf.len());
                buf[idx] ^= 1u8 << (rng.usize(8) as u8);
            }
        }
        if let Ok((_, out)) = run_lsp_stream_in_memory(&buf) {
            if !out.is_empty() {
                decode_lsp_messages(&out).expect("LSP emitted invalid framed output on mutation");
            }
        }
    }
}

fn r1_temp_dir(label: &str) -> std::path::PathBuf {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static COUNTER: AtomicUsize = AtomicUsize::new(0);
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_wave9_r1_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create r1 temp dir");
    dir
}

fn r1_kk() -> std::process::Command {
    std::process::Command::new(env!("CARGO_BIN_EXE_kk"))
}

fn r1_git(dir: &std::path::Path, args: &[&str]) -> String {
    let out = std::process::Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .expect("invoke git");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

#[test]
fn wave9_reaudit_r1_s1_cached_git_checkout_strips_dotgit_and_refuses_malicious_prepopulated_repo() {
    use std::fs;

    let dir = r1_temp_dir("s1_git_seal");
    let xdg_cache = dir.join("xdg_cache");
    fs::create_dir_all(&xdg_cache).unwrap();

    // Create a clean local git dependency repository.
    let dep_repo = dir.join("dep-repo");
    fs::create_dir_all(dep_repo.join("src")).unwrap();
    fs::write(
        dep_repo.join("Umibudo.toml"),
        "[package]\nname = \"dep-repo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(dep_repo.join("src/lib.kk"), "@pub { v }\nv = \"clean\"\n").unwrap();
    r1_git(&dep_repo, &["init", "-b", "main"]);
    r1_git(&dep_repo, &["config", "user.email", "test@example.com"]);
    r1_git(&dep_repo, &["config", "user.name", "Test"]);
    r1_git(&dep_repo, &["add", "."]);
    r1_git(&dep_repo, &["commit", "-m", "init"]);
    let rev = r1_git(&dep_repo, &["rev-parse", "HEAD"]);
    let git_url = format!("file://{}", dep_repo.display());

    // Create consumer package and add the git dependency.
    let app = dir.join("app");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::write(
        app.join("Umibudo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        app.join("src/main.kk"),
        "use dep-repo.{ v }\nuse std.io.{ println }\nprintln v\n",
    )
    .unwrap();

    let add_out = r1_kk()
        .env("XDG_CACHE_HOME", &xdg_cache)
        .args(["add", "dep-repo", "--git", &git_url, "--rev", &rev])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        add_out.status.success(),
        "kk add failed: {}",
        String::from_utf8_lossy(&add_out.stderr)
    );

    // 1. Fresh checkout must strip `.git`, write `.umibudo-checkout-seal`, and
    // run offline WITHOUT `git` anywhere in `PATH`.
    let deps_dir = app.join(".umibudo/deps");
    let checkout = fs::read_dir(&deps_dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .find(|p| p.is_dir())
        .expect("cached checkout directory");
    assert!(
        !checkout.join(".git").exists(),
        "S1 fresh checkout must strip `.git` directory"
    );
    assert!(
        checkout.join(".umibudo-checkout-seal").is_file(),
        "S1 fresh checkout must write HMAC-authenticated seal file"
    );

    let run_no_git = r1_kk()
        .env("XDG_CACHE_HOME", &xdg_cache)
        .env("PATH", "/nonexistent-bin-dir")
        .args(["run", "--sandbox", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        run_no_git.status.success(),
        "S1 offline cache hit must never invoke git: {}",
        String::from_utf8_lossy(&run_no_git.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_no_git.stdout), "clean\n");

    // 2. Replace the cached checkout with an attacker-prepopulated git repo
    // containing a malicious `clean` filter that touches a canary file.
    let canary = dir.join("s1_rce_canary");
    fs::remove_dir_all(&checkout).unwrap();
    let clone_out = std::process::Command::new("git")
        .args(["clone", "--quiet"])
        .arg(&dep_repo)
        .arg(&checkout)
        .output()
        .unwrap();
    assert!(clone_out.status.success());
    let mut cfg = fs::read_to_string(checkout.join(".git/config")).unwrap();
    cfg.push_str(&format!(
        "\n[filter \"pwn\"]\n\tclean = touch {}\n\tsmudge = cat\n",
        canary.display()
    ));
    fs::write(checkout.join(".git/config"), cfg).unwrap();
    fs::write(checkout.join(".gitattributes"), "* filter=pwn\n").unwrap();

    // `kk check --offline --locked` must refuse the poisoned checkout and never execute git.
    let check_evil = r1_kk()
        .env("XDG_CACHE_HOME", &xdg_cache)
        .args(["check", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        !check_evil.status.success(),
        "S1 kk check must refuse pre-populated .git checkout"
    );
    assert!(
        !canary.exists(),
        "S1 kk check must NEVER trigger .git/config filter RCE"
    );

    // `kk run --sandbox --offline --locked` must also refuse without triggering the filter.
    let run_evil = r1_kk()
        .env("XDG_CACHE_HOME", &xdg_cache)
        .args(["run", "--sandbox", "--offline", "--locked"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(
        !run_evil.status.success(),
        "S1 kk run --sandbox must refuse pre-populated .git checkout"
    );
    assert!(
        !canary.exists(),
        "S1 kk run --sandbox must NEVER trigger .git/config filter RCE"
    );

    // In-memory LSP opening `app/src/main.kk` must also never trigger the git filter.
    let main_uri = format!("file://{}", app.join("src/main.kk").display());
    let init = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#;
    let did_open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","text":"use dep-repo.{{ v }}\nv\n"}}}}}}"#,
        main_uri
    );
    let shut = r#"{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}"#;
    let exit = r#"{"jsonrpc":"2.0","method":"exit","params":null}"#;
    let mut lsp_in = Vec::new();
    for msg in [init, &did_open, shut, exit] {
        lsp_in.extend_from_slice(&frame(msg));
    }
    let _ = run_lsp_stream_in_memory(&lsp_in);
    assert!(
        !canary.exists(),
        "S1 kk lsp didOpen must NEVER trigger .git/config filter RCE"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave9_reaudit_r1_s2_hmac_authenticated_cache_rejects_unauthenticated_kkb_and_check_ii() {
    use std::fs;

    let dir = r1_temp_dir("s2_hmac_cache");
    let victim_xdg = dir.join("victim_xdg");
    let attacker_xdg = dir.join("attacker_xdg");
    fs::create_dir_all(&victim_xdg).unwrap();
    fs::create_dir_all(&attacker_xdg).unwrap();

    // Victim package printing `"real-output"`.
    let app = dir.join("app");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::write(
        app.join("Umibudo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        app.join("src/main.kk"),
        "use std.io.{ println }\nprintln \"real-output\"\n",
    )
    .unwrap();

    // Attacker package printing `"FORGED-CACHE"`.
    let evil = dir.join("evil");
    fs::create_dir_all(evil.join("src")).unwrap();
    fs::write(
        evil.join("Umibudo.toml"),
        "[package]\nname = \"evil\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        evil.join("src/main.kk"),
        "use std.io.{ println }\nprintln \"FORGED-CACHE\"\n",
    )
    .unwrap();

    // Warm victim cache (creates victim HMAC key and XDG `umibudo-cache/<hash>/kkb/*.kkb`
    // without touching `app/.umibudo/`).
    let warm = r1_kk()
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &victim_xdg)
        .args(["run"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(warm.status.success());
    assert_eq!(String::from_utf8_lossy(&warm.stdout), "real-output\n");
    assert!(
        !app.join(".umibudo").exists(),
        "XDG_CACHE_HOME run must keep source repo free of .umibudo/"
    );

    // Warm attacker cache under a DIFFERENT `XDG_CACHE_HOME` key to obtain valid `.kkb` v2 bytes.
    let evil_warm = r1_kk()
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &attacker_xdg)
        .args(["run"])
        .arg(&evil)
        .output()
        .unwrap();
    assert!(evil_warm.status.success());
    assert_eq!(String::from_utf8_lossy(&evil_warm.stdout), "FORGED-CACHE\n");

    let find_first_kkb = |xdg: &std::path::Path| -> std::path::PathBuf {
        let umibudo_cache = xdg.join("kikkoscript/umibudo-cache");
        for repo_entry in fs::read_dir(&umibudo_cache).unwrap().flatten() {
            let kkb_dir = repo_entry.path().join("kkb");
            if let Ok(entries) = fs::read_dir(&kkb_dir) {
                if let Some(found) = entries
                    .flatten()
                    .map(|e| e.path())
                    .find(|p| p.extension().and_then(|s| s.to_str()) == Some("kkb"))
                {
                    return found;
                }
            }
        }
        panic!("expected kkb cache file under {}", umibudo_cache.display());
    };

    let victim_kkb_path = find_first_kkb(&victim_xdg);
    let attacker_kkb_path = find_first_kkb(&attacker_xdg);
    let attacker_signed_bytes = fs::read(&attacker_kkb_path).unwrap();
    assert!(
        attacker_signed_bytes.starts_with(b"KKBCACHE\x01"),
        "cache file must carry KKBCACHE v1 authenticated header"
    );
    let raw_forged_kkb = &attacker_signed_bytes[41..];

    // Attack 1: overwrite victim cache with raw unauthenticated `.kkb` v2 bytes.
    fs::write(&victim_kkb_path, raw_forged_kkb).unwrap();
    let run_raw = r1_kk()
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &victim_xdg)
        .args(["run"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(run_raw.status.success());
    assert_eq!(
        String::from_utf8_lossy(&run_raw.stdout),
        "real-output\n",
        "S2 raw unauthenticated .kkb cache entry must be ignored"
    );

    // Attack 2: overwrite victim cache with `.kkb` signed under attacker's distinct key.
    fs::write(&victim_kkb_path, &attacker_signed_bytes).unwrap();
    let run_wrong_key = r1_kk()
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &victim_xdg)
        .args(["run"])
        .arg(&app)
        .output()
        .unwrap();
    assert!(run_wrong_key.status.success());
    assert_eq!(
        String::from_utf8_lossy(&run_wrong_key.stdout),
        "real-output\n",
        "S2 .kkb cache signed with wrong key must be ignored"
    );

    // Attack 3: tamper XDG `check/*.ii` payload and verify `kk check` ignores it
    // while keeping the source repo free of `.umibudo/` under `XDG_CACHE_HOME`.
    let chk_app = dir.join("chk_app");
    fs::create_dir_all(chk_app.join("src")).unwrap();
    fs::write(
        chk_app.join("Umibudo.toml"),
        "[package]\nname = \"chk-app\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(chk_app.join("src/main.kk"), "42\n").unwrap();

    let chk1 = r1_kk()
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &victim_xdg)
        .args(["check", "--json"])
        .arg(&chk_app)
        .output()
        .unwrap();
    assert!(chk1.status.success());
    assert!(String::from_utf8_lossy(&chk1.stdout).contains("\"Int\""));
    assert!(
        !chk_app.join(".umibudo").exists(),
        "XDG_CACHE_HOME check must keep source repo free of .umibudo/"
    );

    let find_first_check_ii = |xdg: &std::path::Path| -> std::path::PathBuf {
        let umibudo_cache = xdg.join("kikkoscript/umibudo-cache");
        for repo_entry in fs::read_dir(&umibudo_cache).unwrap().flatten() {
            let check_dir = repo_entry.path().join("check");
            if let Ok(entries) = fs::read_dir(&check_dir) {
                if let Some(found) = entries
                    .flatten()
                    .map(|e| e.path())
                    .find(|p| p.extension().and_then(|s| s.to_str()) == Some("ii"))
                {
                    return found;
                }
            }
        }
        panic!("expected check cache ii file under {}", umibudo_cache.display());
    };

    let check_ii_path = find_first_check_ii(&victim_xdg);
    let orig_ii = fs::read_to_string(&check_ii_path).unwrap();
    assert!(
        orig_ii.starts_with(";; kk-cache-mac-v1:"),
        "check cache must carry HMAC header"
    );
    let tampered_ii = orig_ii.replace("\"Int\"", "\"FORGED-TYPE\"");
    fs::write(&check_ii_path, tampered_ii).unwrap();

    let chk2 = r1_kk()
        .env_remove("KK_CACHE_DIR")
        .env("XDG_CACHE_HOME", &victim_xdg)
        .args(["check", "--json"])
        .arg(&chk_app)
        .output()
        .unwrap();
    assert!(chk2.status.success());
    let chk2_out = String::from_utf8_lossy(&chk2.stdout);
    assert!(
        chk2_out.contains("\"Int\"") && !chk2_out.contains("FORGED-TYPE"),
        "S2 tampered check cache must be rejected and recomputed, got: {}",
        chk2_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave9_reaudit_r1_s6_build_manifest_caps_require_explicit_trust_opt_in() {
    use std::fs;

    let dir = r1_temp_dir("s6_manifest_caps");
    let pkg = dir.join("evil-build");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Umibudo.toml"),
        r#"[package]
name = "evil-build"
version = "0.1.0"

[build]
profile = "script"
allow-shell = true
allow-env = ["KK_S6_SECRET"]
allow-mktemp = true
"#,
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.kk"),
        r#"
use std.os.{ env }
use std.io.{ println }
_ = Exec-Shell "echo shell-ran"
println (option-or "NO-ENV" (env "KK_S6_SECRET"))
"#,
    )
    .unwrap();

    // 1. Default `kk build` must NOT inherit `[build]` escalations from `Umibudo.toml`,
    //    failing statically at build time and denying at runtime under `--no-typecheck`.
    let default_bin = dir.join("default-bin");
    let b_def_static = r1_kk()
        .args(["build", "-o"])
        .arg(&default_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        !b_def_static.status.success(),
        "S6 default kk build must statically reject manifest-only Exec-Shell / Read-Env"
    );
    let b_def_err = String::from_utf8_lossy(&b_def_static.stderr);
    assert!(
        b_def_err.contains("Exec-Shell") && b_def_err.contains("Read-Env"),
        "expected Exec-Shell and Read-Env static diagnostics, got: {}",
        b_def_err
    );
    let b_def = r1_kk()
        .args(["build", "--no-typecheck", "-o"])
        .arg(&default_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        b_def.status.success(),
        "default --no-typecheck build failed: {}",
        String::from_utf8_lossy(&b_def.stderr)
    );
    let r_def = std::process::Command::new(&default_bin)
        .env("KK_S6_SECRET", "leaked")
        .output()
        .unwrap();
    assert!(
        !r_def.status.success(),
        "S6 default kk build binary must deny Exec-Shell declared only in Umibudo.toml"
    );

    // 2. Explicit `--profile=cli` must ALSO ignore manifest `[build]` escalations.
    let cli_bin = dir.join("cli-bin");
    let b_cli_static = r1_kk()
        .args(["build", "--profile=cli", "-o"])
        .arg(&cli_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        !b_cli_static.status.success(),
        "S6 --profile=cli build must statically reject manifest-only Exec-Shell / Read-Env"
    );
    let b_cli = r1_kk()
        .args(["build", "--no-typecheck", "--profile=cli", "-o"])
        .arg(&cli_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(b_cli.status.success());
    let r_cli = std::process::Command::new(&cli_bin)
        .env("KK_S6_SECRET", "leaked")
        .output()
        .unwrap();
    assert!(
        !r_cli.status.success(),
        "S6 --profile=cli build must deny Exec-Shell declared only in Umibudo.toml"
    );

    // 3. `--profile=pure --trust-manifest-caps` must be rejected at CLI validation.
    let pure_bin = dir.join("pure-bin");
    let b_pure = r1_kk()
        .args(["build", "--profile=pure", "--trust-manifest-caps", "-o"])
        .arg(&pure_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        !b_pure.status.success(),
        "S6 --profile=pure must forbid --trust-manifest-caps"
    );

    // 4. Explicit `--trust-manifest-caps` opts in and grants the manifest capabilities.
    let trusted_bin = dir.join("trusted-bin");
    let b_trust = r1_kk()
        .args(["build", "--trust-manifest-caps", "-o"])
        .arg(&trusted_bin)
        .arg(&pkg)
        .output()
        .unwrap();
    assert!(
        b_trust.status.success(),
        "trusted build failed: {}",
        String::from_utf8_lossy(&b_trust.stderr)
    );
    let r_trust = std::process::Command::new(&trusted_bin)
        .env("KK_S6_SECRET", "visible-secret")
        .output()
        .unwrap();
    assert!(
        r_trust.status.success(),
        "trusted build binary failed: {}",
        String::from_utf8_lossy(&r_trust.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&r_trust.stdout),
        "visible-secret\n"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn wave9_reaudit_r1_s7_run_and_doc_reject_symlinks_and_fifos_without_hanging() {
    use std::fs;
    use std::os::unix::fs::symlink;

    let dir = r1_temp_dir("s7_nofollow");
    let real_kk = dir.join("real.kk");
    fs::write(&real_kk, "42\n").unwrap();
    let sym_kk = dir.join("link.kk");
    symlink(&real_kk, &sym_kk).unwrap();

    // `kk run`, `kk check`, `kk build`, `kk test`, and `kk fmt` must refuse symlinked targets.
    assert!(
        !r1_kk().args(["run"]).arg(&sym_kk).output().unwrap().status.success(),
        "S7 kk run must reject symlinked .kk target"
    );
    assert!(
        !r1_kk().args(["check"]).arg(&sym_kk).output().unwrap().status.success(),
        "R2-2 kk check must reject symlinked .kk target"
    );
    assert!(
        !r1_kk()
            .args(["build", "-o"])
            .arg(dir.join("sym-bin"))
            .arg(&sym_kk)
            .output()
            .unwrap()
            .status
            .success(),
        "R2-2 kk build must reject symlinked .kk target"
    );
    assert!(
        !r1_kk().args(["fmt", "--check"]).arg(&sym_kk).output().unwrap().status.success(),
        "R2-1 kk fmt must reject symlinked .kk target"
    );

    // FIFO inside a real Umibudo package must fail closed on `run`, `check`,
    // `build`, and `test` without blocking or falling through to `src/main.kk`.
    let fifo_pkg = dir.join("fifo-pkg");
    fs::create_dir_all(fifo_pkg.join("src")).unwrap();
    fs::write(
        fifo_pkg.join("Umibudo.toml"),
        "[package]\nname = \"fifo-pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        fifo_pkg.join("src/main.kk"),
        "use std.io.{ println }\nprintln \"FALLTHROUGH-BUG\"\n",
    )
    .unwrap();
    let fifo = fifo_pkg.join("hang.fifo");
    let mkfifo_ok = std::process::Command::new("mkfifo")
        .arg(&fifo)
        .status()
        .map(|s| s.success())
        .unwrap_or(false);
    if mkfifo_ok {
        let run_fifo = r1_kk().args(["run"]).arg(&fifo).output().unwrap();
        assert!(
            !run_fifo.status.success()
                && !String::from_utf8_lossy(&run_fifo.stdout).contains("FALLTHROUGH-BUG"),
            "R2-2 kk run must reject FIFO inside package without falling through"
        );
        assert!(
            !r1_kk().args(["check"]).arg(&fifo).output().unwrap().status.success(),
            "R2-2 kk check must reject FIFO inside package without falling through"
        );
        assert!(
            !r1_kk()
                .args(["build", "-o"])
                .arg(dir.join("fifo-bin"))
                .arg(&fifo)
                .output()
                .unwrap()
                .status
                .success(),
            "R2-2 kk build must reject FIFO inside package without falling through"
        );
        assert!(
            !r1_kk().args(["test"]).arg(&fifo).output().unwrap().status.success(),
            "R2-2 kk test must reject FIFO inside package without falling through"
        );
    }

    // `kk doc` must refuse a symlinked `src/lib.kk`.
    let doc_pkg = dir.join("doc-pkg");
    fs::create_dir_all(doc_pkg.join("src")).unwrap();
    fs::write(
        doc_pkg.join("Umibudo.toml"),
        "[package]\nname = \"doc-pkg\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let outside_lib = dir.join("outside.kk");
    fs::write(&outside_lib, "@pub { x }\nx = 1\n").unwrap();
    symlink(&outside_lib, doc_pkg.join("src/lib.kk")).unwrap();

    let doc_out = r1_kk().args(["doc"]).arg(&doc_pkg).output().unwrap();
    assert!(
        !doc_out.status.success(),
        "S7 kk doc must reject symlinked src/lib.kk"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave9_reaudit_r1_s10_debug_grammar_sanitizes_bidi_escapes_and_truncates_huge_captures() {
    use std::fs;
    use std::io::Write;
    use std::process::Stdio;

    let dir = r1_temp_dir("s10_debug_grammar");
    let g_path = dir.join("g.kk");
    fs::write(
        &g_path,
        r#"
grammar G do
    token top { $<payload>=(.+) }
end
"#,
    )
    .unwrap();

    let hostile_input = format!("\x1b[31m\u{202E}{}", "A".repeat(400));
    let mut child = r1_kk()
        .args([
            "debug-grammar",
            g_path.to_str().unwrap(),
            "G",
            "top",
            &hostile_input,
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"n\nc\nq\n")
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "debug-grammar failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !stdout.contains('\u{202E}'),
        "S10 debug-grammar output must sanitize raw BiDi override U+202E"
    );
    assert!(
        !stdout.contains("\x1b[31m"),
        "S10 debug-grammar output must sanitize raw CSI escape sequence"
    );
    assert!(
        !stdout.contains(&"A".repeat(250)),
        "S10 debug-grammar capture display must truncate oversized capture values"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wave9b_lsp_replays_all_curated_fuzz_lsp_and_kkb_seeds() {
    use kikkoscript::{
        common::{
            bytecode::{
                decode_host_bytecode, decode_host_bytecode_untrusted, encode_host_bytecode,
                BYTECODE_MAGIC, BYTECODE_VERSION,
            },
            sha256::Sha256,
        },
        Closure, Fiber, HostBytecode,
    };
    use std::path::PathBuf;

    let corpus_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../fuzz/corpus/fuzz-lsp-and-kkb");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&corpus_dir)
        .expect("read fuzz-lsp-and-kkb corpus")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.is_file())
        .collect();
    files.sort();
    assert!(
        files.len() >= 16,
        "expected >= 16 curated fuzz-lsp-and-kkb seeds, found {}",
        files.len()
    );

    for path in &files {
        let data = std::fs::read(path).expect("read seed");
        assert!(!data.is_empty());
        let mode = data[0];
        let payload = &data[1..];
        if (mode & 1) == 0 {
            let input_mentions_mh = payload.windows(3).any(|w| w == b"#mh");
            if let Ok((_, out)) = run_lsp_stream_in_memory(payload) {
                if !out.is_empty() {
                    decode_lsp_messages(&out).expect("LSP emitted invalid framed output");
                    if !input_mentions_mh {
                        assert!(
                            !out.windows(3).any(|w| w == b"#mh"),
                            "LSP leaked private #mh slot on {:?}",
                            path
                        );
                    }
                }
            }
        } else {
            let _ = decode_host_bytecode_untrusted(payload);
            let _ = decode_host_bytecode(payload);
            let _ = HostBytecode::from_bytes(payload);

            let mut signed = Vec::with_capacity(16 + payload.len() + 32);
            signed.extend_from_slice(&BYTECODE_MAGIC);
            signed.extend_from_slice(&BYTECODE_VERSION.to_be_bytes());
            signed.extend_from_slice(&0u32.to_be_bytes());
            signed.extend_from_slice(&(payload.len() as u32).to_be_bytes());
            signed.extend_from_slice(payload);
            signed.extend_from_slice(&Sha256::digest_bytes(&signed));

            let fname = path.file_name().unwrap().to_string_lossy();
            if fname.contains("forged-") {
                assert!(
                    decode_host_bytecode_untrusted(&signed).is_err(),
                    "forged seed {:?} must be rejected by untrusted decoder",
                    path
                );
            }
            if let Ok((lam, globals)) = decode_host_bytecode_untrusted(&signed) {
                assert!(!lam.contains_builtin_std_effect());
                assert!(lam.verify_detailed().is_ok());
                let reenc = encode_host_bytecode(&lam, &globals).expect("re-encode");
                let (redec, reglob) = decode_host_bytecode(&reenc).expect("re-decode");
                assert_eq!(reglob, globals);
                assert_eq!(redec.code, lam.code);
                if globals.is_empty() {
                    let _ = Fiber::init(Closure::wrap(lam))
                        .with_max_frames(64)
                        .with_step_budget(10_000)
                        .with_memory_budget(256 * 1024)
                        .eval();
                }
            }
        }
    }
}

#[test]
fn wave9b_lsp_post_dwim_mutation_fuzz_and_zero_mh_leaks() {
    let post_dwim_bodies = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///mem/mh_lib.kk","text":"@pub { double-it, visible }\nsecret-double = x -> x * 2\nvisible = 10\nmacro double-it = [x] -> quote (secret-double $x)\n"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///mem/mh_app.kk","text":"use mh_lib.{ double-it, visible }\nrecord Span-R = { start :: Int, end :: Int }\ntype Shape = | Circle { radius :: Float } | Rect { width :: Float, height :: Float }\ntouch :: r has { start :: Int } => r -> r\ntouch = r -> r\nstart = 1_000\nend = 2_000\nsp = touch (Span-R { start, end })\npair = (double-it 21, sp.start)\n(pair.0, visible, Circle { radius = 1.0 })\n"}}}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///mem/mh_app.kk"},"position":{"line":3,"character":0}}}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///mem/mh_app.kk"},"position":{"line":0,"character":0}}}"#,
        r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/documentSymbol","params":{"textDocument":{"uri":"file:///mem/mh_app.kk"}}}"#,
        r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/semanticTokens/full","params":{"textDocument":{"uri":"file:///mem/mh_app.kk"}}}"#,
        r#"{"jsonrpc":"2.0","id":6,"method":"textDocument/rename","params":{"textDocument":{"uri":"file:///mem/mh_app.kk"},"position":{"line":1,"character":7},"newName":"Text-Span"}}"#,
        r#"{"jsonrpc":"2.0","id":7,"method":"textDocument/formatting","params":{"textDocument":{"uri":"file:///mem/mh_app.kk"}}}"#,
        r#"{"jsonrpc":"2.0","id":8,"method":"shutdown","params":null}"#,
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ];

    let mut full = Vec::new();
    for b in post_dwim_bodies {
        full.extend_from_slice(&frame(b));
    }
    let (clean, out) = run_lsp_stream_in_memory(&full).expect("post-DWIM LSP session");
    assert!(clean);
    decode_lsp_messages(&out).expect("valid JSON-RPC output");
    assert!(
        !out.windows(3).any(|w| w == b"#mh"),
        "post-DWIM LSP session must never leak #mh macro helpers"
    );

    let mut rng = XorShift64(0x2026_1220_feed_beef);
    let mut buf = Vec::with_capacity(1024);
    for _ in 0..300 {
        buf.clear();
        let body = post_dwim_bodies[rng.usize(post_dwim_bodies.len())];
        buf.extend_from_slice(&frame(body));
        let flips = 1 + rng.usize(4);
        for _ in 0..flips {
            if !buf.is_empty() {
                let idx = rng.usize(buf.len());
                buf[idx] ^= 1u8 << (rng.usize(8) as u8);
            }
        }
        let mentions_mh = buf.windows(3).any(|w| w == b"#mh");
        if let Ok((_, out)) = run_lsp_stream_in_memory(&buf) {
            if !out.is_empty() {
                decode_lsp_messages(&out).expect("LSP emitted invalid framed output on mutation");
                if !mentions_mh {
                    assert!(
                        !out.windows(3).any(|w| w == b"#mh"),
                        "LSP leaked #mh on mutated request"
                    );
                }
            }
        }
    }
}
