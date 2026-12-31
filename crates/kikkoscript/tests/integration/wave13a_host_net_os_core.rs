//! Wave 13A Pass 1B integration tests covering:
//! 1. `EffectTrace` redaction (`TraceRedactionPolicy`, `with_trace_allow_env_and_csprng`,
//!    iterative `Secret-Bytes` payload/response scrubbing, fail-closed replay)
//! 2. `std.net` binary-safe TCP (`Bytes` round-trip, fail-closed `tcp-try-read-str`,
//!    lazy `Tcp-*` auto-loading)
//! 3. `std.os` / `std.io` ergonomics (`with-temp-dir`, `Read-All-Env` / `env-all`,
//!    `Dir-Sha256-Bytes`, `Batch-Opts` / `exec-proc-batch-opts` fail-fast,
//!    `Read-Password-Secret` / `read-password-secret`)
//! 4. `std.grammar` 2-form `Span-Diagnostic` + `format-span-diagnostic` / `make-span-formatter`
//! 5. Core Kikko Main Section 5.2 fixes (`Show`/`Choice` strict effects, multi-file
//!    LSP `std.*` completions, `opaque type`/`opaque record` privacy across hover,
//!    completions, symbols, and `kk doc`, and `EffectAlias` doc/hover rendering)

use std::{
    collections::BTreeMap,
    fs,
    io::{Read, Write},
    net::TcpListener,
    path::Path,
    sync::Arc,
    thread,
    time::Instant,
};

use kikkoscript::{
    common::effect::{builtin_std_effect_id, READ_ALL_ENV_EFFECT_ID},
    docgen::{extract_module_doc, render_module_markdown},
    inspect::{analyze_document, analyze_module_document},
    Data, Effect, Host, HostError, MockTermDriver, Module, ResumeSignal, SecretBytes, Source,
    TraceRedactionPolicy,
};

use crate::test_helpers::unique_temp_dir;

#[test]
fn wave13a_effect_trace_redaction_default_opt_in_and_secret_bytes_scrubbing() {
    #[derive(Effect, Debug, Clone)]
    #[effect(name = "Audit-Sink")]
    struct AuditSink(Data);

    #[derive(Effect, Debug, Clone)]
    #[effect(name = "Fetch-Secret")]
    struct FetchSecret(());

    let mut env_map = BTreeMap::new();
    env_map.insert("TOKEN".to_string(), "super-secret-env".to_string());

    // 1. Default policy (`RedactSensitive`) redacts Read-Env, Read-All-Env,
    //    Csprng-Bytes, Read-Password, and Read-Password-Secret and refuses replay.
    let sensitive_script = r#"
use std.os.{ env, env-all, csprng-bytes }
use std.io.{ read-password, read-password-secret }

a = env "TOKEN"
b = env-all ()
c = csprng-bytes 8
d = read-password "pw: "
e = read-password-secret "sec: "
(a, map-count b, is-ok c, is-ok d, is-ok e)
"#;

    let mut default_host = Host::sandbox(500_000)
        .with_env_map(env_map.clone())
        .with_csprng()
        .with_read_password(|_| Ok(Some("plain-pw".to_string())))
        .with_read_password_secret(|_| Ok(Some(SecretBytes::from_slice(b"secret-pw"))));
    assert_eq!(
        default_host.trace_redaction_policy(),
        TraceRedactionPolicy::RedactSensitive
    );
    let (_, default_trace) = default_host
        .eval_str_recorded(sensitive_script)
        .expect("recording sensitive effects must succeed");
    assert_eq!(default_trace.events.len(), 5);
    for ev in &default_trace.events {
        assert!(
            ev.redacted,
            "default policy must mark `{}` as redacted",
            ev.name
        );
        assert_eq!(
            ev.response,
            ResumeSignal::Value(Data::string("<redacted>")),
            "default policy must redact response of `{}`",
            ev.name
        );
    }
    let bare = Host::sandbox(500_000);
    let err = bare
        .replay_str(sensitive_script, &default_trace)
        .expect_err("redacted trace must fail closed on replay");
    assert!(
        matches!(err, HostError::ReplayDivergence(ref m) if m.contains("redacted")),
        "expected redacted ReplayDivergence, got {:?}",
        err
    );

    // 2. Explicit opt-in `with_trace_allow_env_and_csprng(true)` allows replaying
    //    synthetic Read-Env / Read-All-Env / Csprng-Bytes, while STILL
    //    unconditionally redacting Read-Password and Read-Password-Secret.
    let env_csprng_script = r#"
use std.os.{ env, env-all, csprng-bytes }
(env "TOKEN", map-get "TOKEN" (env-all ()), is-ok (csprng-bytes 4))
"#;
    let mut optin_host = Host::sandbox(500_000)
        .with_trace_allow_env_and_csprng(true)
        .with_env_map(env_map.clone())
        .with_csprng()
        .with_read_password(|_| Ok(Some("plain-pw".to_string())))
        .with_read_password_secret(|_| Ok(Some(SecretBytes::from_slice(b"secret-pw"))));
    assert_eq!(
        optin_host.trace_redaction_policy(),
        TraceRedactionPolicy::AllowEnvAndCsprng
    );
    let (live_env, env_trace) = optin_host
        .eval_str_recorded(env_csprng_script)
        .expect("opt-in env+csprng recording");
    assert!(env_trace.events.iter().all(|e| !e.redacted));
    assert_eq!(
        bare.replay_str(env_csprng_script, &env_trace)
            .expect("opt-in env+csprng trace replays cleanly"),
        live_env
    );

    // Passwords remain unconditionally redacted even under `with_trace_allow_env_and_csprng(true)`.
    for pw_script in [
        "use std.io.{ read-password }\nread-password \"pw: \"",
        "use std.io.{ read-password-secret }\nread-password-secret \"sec: \"",
    ] {
        let (_, pw_trace) = optin_host
            .eval_str_recorded(pw_script)
            .expect("password recording succeeds");
        assert_eq!(pw_trace.events.len(), 1);
        assert!(pw_trace.events[0].redacted);
        assert_eq!(
            pw_trace.events[0].response,
            ResumeSignal::Value(Data::string("<redacted>"))
        );
        let replay_err = bare
            .replay_str(pw_script, &pw_trace)
            .expect_err("password trace must always fail closed on replay");
        assert!(
            matches!(replay_err, HostError::ReplayDivergence(ref m) if m.contains("redacted")),
            "expected redacted ReplayDivergence for password, got {:?}",
            replay_err
        );
    }

    // 3. Nested `Secret-Bytes` in ANY effect payload OR response (tuples, lists,
    //    records, maps, sets, labels, closures, AND 200-deep nested lists) are
    //    iteratively scrubbed unconditionally even when env/csprng opt-in is enabled.
    let nested_secret_script = r#"
effect Audit-Sink
effect Fetch-Secret

record Sec-Box = { k :: Secret-Bytes, ok :: Int }
type Deep-Box = | Deep-Leaf Secret-Bytes | Deep-Wrap (List[Deep-Box])

sec = secret-from-str "top-secret-payload"

;; Wrap secret across tuple, list, record, map (key and value), set, label, closure,
;; and a 200-deep nested container chain to verify stack-safe iterative scrubbing.
wrap-deep = (n, v) -> if n <= 0 do v else wrap-deep (n - 1, Deep-Wrap [v]) end
deep = wrap-deep (200, Deep-Leaf sec)
captured = () -> secret-len sec
payload = (
    [sec],
    Sec-Box { k = sec, ok = 1 },
    { "a" sec },
    { sec "b" },
    #{ sec },
    Some sec,
    captured,
    deep,
)
_ = Audit-Sink payload
got = Fetch-Secret ()
secret-len got
"#;

    let mut sec_host = Host::sandbox(2_000_000)
        .with_trace_allow_env_and_csprng(true)
        .on_effect::<AuditSink, (), _>(|_| Ok(()))
        .on_effect::<FetchSecret, SecretBytes, _>(|_| Ok(SecretBytes::from_slice(b"host-secret")));

    let (got_len, sec_trace): (i64, _) = sec_host
        .eval_str_recorded_as(nested_secret_script)
        .expect("deep secret scrubbing must succeed without stack overflow");
    assert_eq!(got_len, 11);
    assert_eq!(sec_trace.events.len(), 2);

    // Event 0 (`Audit-Sink`): payload had nested Secret-Bytes -> scrubbed & redacted.
    assert!(sec_trace.events[0].redacted);
    let payload_debug = format!("{:?}", sec_trace.events[0].payload);
    assert!(
        !payload_debug.contains("SecretBytes"),
        "scrubbed payload must retain zero SecretBytes leaves: {}",
        payload_debug
    );
    assert!(
        payload_debug.contains("<redacted>"),
        "scrubbed payload must contain <redacted> markers: {}",
        payload_debug
    );

    // Event 1 (`Fetch-Secret`): response was Secret-Bytes -> scrubbed & redacted.
    assert!(sec_trace.events[1].redacted);
    assert_eq!(
        sec_trace.events[1].response,
        ResumeSignal::Value(Data::string("<redacted>"))
    );

    let replay_sec_err = bare
        .replay_str(nested_secret_script, &sec_trace)
        .expect_err("scrubbed Secret-Bytes trace must fail closed on replay");
    assert!(
        matches!(replay_sec_err, HostError::ReplayDivergence(ref m) if m.contains("redacted")),
        "expected redacted ReplayDivergence, got {:?}",
        replay_sec_err
    );
}

#[test]
fn wave13a_std_net_binary_round_trip_fail_closed_utf8_and_lazy_autoload() {
    // 1. Binary non-UTF-8 byte round-trip (`0x00`, `0xFF`, invalid UTF-8) via
    //    `tcp-write` / `tcp-try-read`.
    let bin_listener = TcpListener::bind("127.0.0.1:0").expect("bind binary echo listener");
    let bin_port = bin_listener.local_addr().unwrap().port();
    let expected_raw: Vec<u8> = vec![0x00, 0x01, 0x7f, 0x80, 0xc0, 0xfe, 0xff, 0x42];
    let expected_clone = expected_raw.clone();

    let bin_server = thread::spawn(move || {
        let (mut stream, _) = bin_listener.accept().unwrap();
        let mut received = vec![0u8; expected_clone.len()];
        stream.read_exact(&mut received).unwrap();
        assert_eq!(received, expected_clone);
        stream.write_all(&received).unwrap();
        stream.flush().unwrap();
    });

    // 2. Invalid UTF-8 server for fail-closed `tcp-try-read-str`.
    let bad_utf8_listener = TcpListener::bind("127.0.0.1:0").expect("bind invalid UTF-8 listener");
    let bad_utf8_port = bad_utf8_listener.local_addr().unwrap().port();
    let bad_utf8_server = thread::spawn(move || {
        let (mut stream, _) = bad_utf8_listener.accept().unwrap();
        stream.write_all(&[0xff, 0xfe, 0x80, 0xc0]).unwrap();
        stream.flush().unwrap();
    });

    // 3. Valid UTF-8 server for `tcp-write-str` / `tcp-try-read-str`.
    let utf8_listener = TcpListener::bind("127.0.0.1:0").expect("bind valid UTF-8 listener");
    let utf8_port = utf8_listener.local_addr().unwrap().port();
    let utf8_server = thread::spawn(move || {
        let (mut stream, _) = utf8_listener.accept().unwrap();
        let mut buf = [0u8; 64];
        let n = stream.read(&mut buf).unwrap();
        let text = String::from_utf8(buf[..n].to_vec()).unwrap();
        stream
            .write_all(format!("ACK:{}", text).as_bytes())
            .unwrap();
        stream.flush().unwrap();
    });

    let script = format!(
        r#"
use std.net.{{ tcp-open, tcp-write, tcp-write-str, tcp-try-read, tcp-try-read-str, tcp-close }}

read-bytes-all = (conn, acc, tries) ->
    if tries <= 0 do
        acc
    else
        match tcp-try-read conn 64 do
            | Tcp-Data chunk -> read-bytes-all (conn, acc ++ bytes-to-list chunk, tries - 1)
            | Tcp-Would-Block -> read-bytes-all (conn, acc, tries - 1)
            | Tcp-Eof -> acc
            | Tcp-Err _ -> acc
        end
    end

read-str-first = (conn, tries) ->
    if tries <= 0 do
        Tcp-Str-Err "timeout"
    else
        match tcp-try-read-str conn 64 do
            | Tcp-Str-Would-Block -> read-str-first (conn, tries - 1)
            | other -> other
        end
    end

bin-roundtrip = do
    conn = unwrap (tcp-open "127.0.0.1" {bin_port})
    defer do tcp-close conn end
    payload = bytes-from-list [0, 1, 127, 128, 192, 254, 255, 66]
    _ = unwrap (tcp-write conn payload)
    read-bytes-all (conn, [], 2000)
end

bad-utf8-rejected = do
    conn = unwrap (tcp-open "127.0.0.1" {bad_utf8_port})
    defer do tcp-close conn end
    match read-str-first (conn, 2000) do
        | Tcp-Str-Err msg -> str-len msg > 0
        | _ -> false
    end
end

utf8-reply = do
    conn = unwrap (tcp-open "127.0.0.1" {utf8_port})
    defer do tcp-close conn end
    _ = unwrap (tcp-write-str conn "héllo")
    match read-str-first (conn, 2000) do
        | Tcp-Str-Data s -> s
        | _ -> "fail"
    end
end

(bin-roundtrip, bad-utf8-rejected, utf8-reply)
"#
    );

    let mut host = Host::sandbox(5_000_000).with_tcp_allowlist(["127.0.0.1"]);
    let (bin_bytes, bad_rejected, utf8_reply): (Vec<i64>, bool, String) = host
        .eval_str_as(&script)
        .expect("binary + UTF-8 TCP script must succeed");

    bin_server.join().unwrap();
    bad_utf8_server.join().unwrap();
    utf8_server.join().unwrap();

    assert_eq!(bin_bytes, vec![0, 1, 127, 128, 192, 254, 255, 66]);
    assert!(
        bad_rejected,
        "tcp-try-read-str must fail closed with Tcp-Str-Err on invalid UTF-8"
    );
    assert_eq!(utf8_reply, "ACK:héllo");

    // 4. Bare `Tcp-*` effect/type references auto-load `std.net` cleanly with
    //    `Tcp-Data` typed as `Bytes` (never the legacy String fallback).
    let mut lazy_host = Host::sandbox(500_000);
    let lazy_ok: bool = lazy_host
        .eval_str_as(
            r#"
is-bytes-payload = r -> match r do
    | Tcp-Data bs -> bytes-len bs == 3
    | _ -> false
end
is-bytes-payload (Tcp-Data (bytes-from-str "abc"))
"#,
        )
        .expect("bare Tcp-Data must auto-load std.net with Bytes payload");
    assert!(lazy_ok);
}

#[test]
fn wave13a_with_temp_dir_cleanup_revocation_quota_unwind_and_early_remove() {
    let base = unique_temp_dir("w13a_with_temp_dir");
    let mut host = Host::sandbox(10_000_000).with_mktemp_dir(&base);

    let ((normal_path, err_path, boom_path, early_path), flags): (
        (String, String, String, String),
        Vec<bool>,
    ) = host
        .eval_str_as(
            r#"
use std.os.{
    with-temp-dir, dir-write-file, dir-read-file, dir-remove-temp,
}

;; (a) Normal return: cleans up on disk, revokes escaped handle, and recycles quota across >64 calls.
(normal-path, escaped-normal) = unwrap (with-temp-dir "norm" (tmp -> do
    _ = unwrap (dir-write-file tmp.dir "hello.txt" "ok")
    txt = unwrap (dir-read-file tmp.dir "hello.txt")
    assert-eq txt "ok"
    (tmp.path, tmp.dir)
end))
normal-revoked = is-err (dir-read-file escaped-normal "hello.txt")

;; Run 70 sequential `with-temp-dir` calls (strictly exceeding the 64-temp-dir quota cap).
loop-70 = n ->
    if n <= 0 do
        true
    else
        match with-temp-dir "quota" (tmp -> do
            _ = unwrap (dir-write-file tmp.dir "f.txt" "x")
            true
        end) do
            | Ok true -> loop-70 (n - 1)
            | _ -> false
        end
    end
quota-recycled = loop-70 70

;; (b) Callback returning `Err`: still deletes on disk and revokes handle.
mut err-cap = None
mut err-path = ""
err-res = unwrap (with-temp-dir "errcase" (tmp -> do
    err-path := tmp.path
    err-cap := Some tmp.dir
    _ = unwrap (dir-write-file tmp.dir "e.txt" "x")
    Err "logical failure"
end))
err-returned-ok = match err-res do
    | Err msg -> msg == "logical failure"
    | Ok _ -> false
end
err-revoked = match err-cap do
    | Some d -> is-err (dir-read-file d "e.txt")
    | None -> false
end

;; (c) Callback aborting via `raise :app/boom` caught by outer `on-raise`:
;;     `defer` cleanup still runs, deletes on disk, and revokes handle.
mut boom-cap = None
mut boom-path = ""
caught-boom = do
    on-raise do
        | :app/boom msg -> if is-string msg do msg else "" end
    end
    _ = with-temp-dir "boom" (tmp -> do
        boom-path := tmp.path
        boom-cap := Some tmp.dir
        _ = unwrap (dir-write-file tmp.dir "b.txt" "x")
        raise :app/boom "exploded"
    end)
    "unreachable"
end
boom-caught-ok = caught-boom == "exploded"
boom-revoked = match boom-cap do
    | Some d -> is-err (dir-read-file d "b.txt")
    | None -> false
end

;; (d) Callback manually calling `dir-remove-temp tmp.dir` early does NOT double-fail in `defer`.
early-path = unwrap (with-temp-dir "early" (tmp -> do
    _ = unwrap (dir-write-file tmp.dir "x.txt" "1")
    _ = unwrap (dir-remove-temp tmp.dir)
    tmp.path
end))

(
    (normal-path, err-path, boom-path, early-path),
    [normal-revoked, quota-recycled, err-returned-ok, err-revoked, boom-caught-ok, boom-revoked],
)
"#,
        )
        .expect("with-temp-dir test script must succeed");

    assert_eq!(flags, vec![true; 6]);
    for (label, p) in [
        ("normal", normal_path),
        ("err", err_path),
        ("boom", boom_path),
        ("early", early_path),
    ] {
        assert!(
            !Path::new(&p).exists(),
            "{} temp dir `{}` must be deleted on disk after with-temp-dir exits",
            label,
            p
        );
    }

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave13a_read_all_env_dir_sha256_bytes_and_read_password_secret() {
    // 1. `.kkb` v2 compatibility: both `"Read-All-Env"` and legacy `"Read-Environ"`
    //    map to `READ_ALL_ENV_EFFECT_ID` (`EffectId(69)`).
    assert_eq!(
        builtin_std_effect_id("Read-All-Env"),
        Some(READ_ALL_ENV_EFFECT_ID)
    );
    assert_eq!(
        builtin_std_effect_id("Read-Environ"),
        Some(READ_ALL_ENV_EFFECT_ID)
    );

    // 2. `dir-sha256-bytes`: raw 32-byte digest, symlink rejection, max_hash_bytes,
    //    and proportional step-budget metering.
    let root = unique_temp_dir("w13a_sha256_bytes");
    fs::write(root.join("abc.bin"), b"abc").unwrap();
    fs::write(root.join("large.bin"), vec![0xab_u8; 256 * 1024]).unwrap();

    let mut host = Host::sandbox(2_000_000)
        .with_rw_dir("work", &root)
        .with_max_hash_bytes(512 * 1024);

    let (digest_ok, sym_err): (bool, bool) = host
        .eval_str_as(
            r#"
use std.os.{ dir-cap, dir-sha256-bytes, dir-symlink }

work = unwrap (dir-cap "work")
_ = unwrap (dir-symlink work "abc.bin" "sym.bin")
raw = unwrap (dir-sha256-bytes work "abc.bin")
expected = sha256-bytes (bytes-from-str "abc")
(bytes-len raw == 32 and raw == expected, is-err (dir-sha256-bytes work "sym.bin"))
"#,
        )
        .expect("dir-sha256-bytes script must succeed");
    assert!(digest_ok);
    assert!(sym_err);

    // `with_max_hash_bytes` enforced on `Dir-Sha256-Bytes`.
    let mut small_cap_host = Host::sandbox(2_000_000)
        .with_ro_dir("work", &root)
        .with_max_hash_bytes(1024);
    let over_err: bool = small_cap_host
        .eval_str_as(
            r#"
use std.os.{ dir-cap, dir-sha256-bytes }
work = unwrap (dir-cap "work")
is-err (dir-sha256-bytes work "large.bin")
"#,
        )
        .expect("max_hash_bytes rejection returns guest Err");
    assert!(over_err);

    // `Dir-Sha256-Bytes` receives step-budget metering (tiny step budget caps hash bytes).
    let mut tight_budget_host = Host::sandbox(200)
        .with_ro_dir("work", &root)
        .with_max_hash_bytes(512 * 1024);
    let budget_res = tight_budget_host.eval_str(
        r#"
use std.os.{ dir-cap, dir-sha256-bytes }
work = unwrap (dir-cap "work")
unwrap (dir-sha256-bytes work "large.bin")
"#,
    );
    assert!(
        budget_res.is_err(),
        "Dir-Sha256-Bytes on 256 KiB file under 200-step budget must fail"
    );

    // 3. `read-password-secret`: custom handler, opaque Secret-Bytes, `with-io-buffer`,
    //    non-TTY fail-closed, and active `MockTermDriver` suspend/resume.
    let mut pw_host = Host::sandbox(500_000)
        .with_read_password_secret(|prompt| {
            if prompt == "Token: " {
                Ok(Some(SecretBytes::from_slice(b"hunter2")))
            } else {
                Ok(None)
            }
        })
        .with_strict_effects(true);
    let (len, matches_ct, opaque_inspect, eof_none): (i64, bool, bool, bool) = pw_host
        .eval_str_as(
            r##"
use std.io.{ read-password-secret }

sec = unwrap (unwrap (read-password-secret "Token: "))
eof = unwrap (read-password-secret "EOF: ")
(
    secret-len sec,
    secret-ct-eq sec (secret-from-str "hunter2"),
    inspect sec == "#<secret-bytes>",
    is-none eof,
)
"##,
        )
        .expect("custom with_read_password_secret must succeed under strict effects");
    assert_eq!(len, 7);
    assert!(matches_ct);
    assert!(opaque_inspect);
    assert!(eof_none);

    // `with-io-buffer` handles `Read-Password-Secret` purely.
    let mut pure_host = Host::sandbox(500_000);
    let (buf_match, buf_err): (bool, String) = pure_host
        .eval_str_as(
            r#"
use std.io.{ read-password-secret, with-io-buffer }

(matched, _, err-out) = with-io-buffer ["buffered-pass"] (-> do
    s = unwrap (unwrap (read-password-secret "Pass: "))
    secret-ct-eq s (secret-from-str "buffered-pass")
end)
(matched, err-out)
"#,
        )
        .expect("with-io-buffer must handle Read-Password-Secret");
    assert!(buf_match);
    assert_eq!(buf_err, "Pass: ");

    // Active `MockTermDriver` suspends before `Read-Password-Secret` and resumes after.
    let mut term_driver = MockTermDriver::new(80, 24, vec![]);
    {
        let mut term_host = Host::sandbox(500_000)
            .with_term_driver(Box::new(&mut term_driver))
            .with_read_password_secret(|_| Ok(Some(SecretBytes::from_slice(b"tui-secret"))));
        let tui_len: i64 = term_host
            .eval_str_as(
                r#"
use std.term.{ with-raw-term }
use std.io.{ read-password-secret }

with-raw-term (-> do
    s = unwrap (unwrap (read-password-secret "TUI: "))
    secret-len s
end)
"#,
            )
            .expect("Read-Password-Secret inside active TermDriver must suspend and resume cleanly");
        assert_eq!(tui_len, 10);
    }
    assert_eq!(
        term_driver.suspend_count(),
        1,
        "expected TermDriver suspend before Read-Password-Secret"
    );
    assert_eq!(
        term_driver.resume_count(),
        1,
        "expected TermDriver resume after Read-Password-Secret"
    );

    let _ = fs::remove_dir_all(&root);
}

#[cfg(unix)]
#[test]
fn wave13a_exec_proc_batch_opts_fail_fast_forbid_and_allowlist() {
    if !Path::new("/bin/sh").exists() {
        return;
    }
    let tmp = unique_temp_dir("w13a_batch_opts");
    let sentinel = tmp.join("should-not-exist.txt");

    // 1. Single-worker `fail-fast = true`: stops after first failure, never spawns
    //    skipped items, and preserves exact 1-to-1 slot alignment.
    let script_seq = format!(
        r#"
use std.os.{{ default-proc, default-batch-opts, exec-proc-batch-opts }}

mk = cmd -> Proc-Req {{ ..default-proc, argv = ["/bin/sh", "-c", cmd] }}
opts = Batch-Opts {{ max-concurrency = 1, fail-fast = true }}
res = exec-proc-batch-opts opts [
    mk "printf ok0",
    mk "exit 3",
    mk "printf nope > {sentinel}",
    mk "printf ok3",
]
(
    (
        list-len res,
        match list-get 0 res do | Some (Ok o) -> o.exit-code | _ -> -99 end,
        match list-get 1 res do | Some (Ok o) -> o.exit-code | _ -> -99 end,
    ),
    (
        match list-get 2 res do | Some (Err (Proc-Denied m)) -> str-contains "fail-fast" m | _ -> false end,
        match list-get 3 res do | Some (Err (Proc-Denied m)) -> str-contains "fail-fast" m | _ -> false end,
    ),
)
"#,
        sentinel = sentinel.display()
    );
    let mut host = Host::sandbox(2_000_000).with_shell();
    let ((len, c0, c1), (c2_cancel, c3_cancel)): ((i64, i64, i64), (bool, bool)) = host
        .eval_str_as(&script_seq)
        .expect("single-worker fail-fast batch must succeed");
    assert_eq!(len, 4);
    assert_eq!(c0, 0);
    assert_eq!(c1, 3);
    assert!(c2_cancel);
    assert!(c3_cancel);
    assert!(
        !sentinel.exists(),
        "skipped request after fail-fast must never be spawned"
    );

    // 2. Multi-worker `fail-fast = true`: kills in-flight slow child promptly when
    //    another worker fails with non-zero exit code. Resolve `sleep` from PATH
    //    (with a pure POSIX shell fallback) because `Host::with_shell()` clears PATH
    //    and `/bin/sleep` does not exist inside minimal Nix build sandboxes.
    let sleep_cmd = std::env::var_os("PATH")
        .and_then(|paths| {
            std::env::split_paths(&paths)
                .map(|dir| dir.join("sleep"))
                .find(|p| p.is_file())
        })
        .map(|p| format!("exec '{}' 30", p.display()))
        .unwrap_or_else(|| String::from("while :; do :; done"));
    let start = Instant::now();
    let script_par = format!(
        r#"
use std.os.{{ default-proc, default-batch-opts, exec-proc-batch-opts }}

mk = cmd -> Proc-Req {{ ..default-proc, argv = ["/bin/sh", "-c", cmd] }}
opts = Batch-Opts {{ ..default-batch-opts, max-concurrency = 4, fail-fast = true }}
res = exec-proc-batch-opts opts [
    mk "{sleep_cmd}",
    mk "exit 7",
    mk "{sleep_cmd}",
    mk "{sleep_cmd}",
]
(
    list-len res,
    match list-get 1 res do | Some (Ok o) -> o.exit-code | _ -> -99 end,
    match list-get 0 res do | Some (Err (Proc-Denied m)) -> str-contains "fail-fast" m | _ -> false end,
)
"#,
        sleep_cmd = sleep_cmd
    );
    let (plen, p1_code, p0_cancelled): (i64, i64, bool) = host
        .eval_str_as(&script_par)
        .expect("parallel fail-fast batch must terminate promptly");
    let elapsed = start.elapsed();
    assert_eq!(plen, 4);
    assert_eq!(p1_code, 7);
    assert!(p0_cancelled);
    assert!(
        elapsed.as_secs() < 5,
        "fail-fast must kill in-flight 30s sleepers promptly, took {:?}",
        elapsed
    );

    // 3. `fail-fast = false` runs all items even when one fails.
    let script_all = r#"
use std.os.{ default-proc, default-batch-opts, exec-proc-batch-opts }

mk = cmd -> Proc-Req { ..default-proc, argv = ["/bin/sh", "-c", cmd] }
res = exec-proc-batch-opts default-batch-opts [
    mk "exit 2",
    mk "printf ran",
]
(
    match list-get 0 res do | Some (Ok o) -> o.exit-code | _ -> -99 end,
    match list-get 1 res do | Some (Ok o) -> o.exit-code == 0 and o.stdout == bytes-from-str "ran" | _ -> false end,
)
"#;
    let (all0, all1_ok): (i64, bool) = host
        .eval_str_as(script_all)
        .expect("fail-fast=false batch runs all items");
    assert_eq!(all0, 2);
    assert!(all1_ok);

    // 4. `max-concurrency < 1` rejected cleanly with accurate `Exec-Proc-Batch-Opts` error.
    let bad_conc = host
        .eval_str(
            r#"
use std.os.{ default-batch-opts, exec-proc-batch-opts }
exec-proc-batch-opts (Batch-Opts { ..default-batch-opts, max-concurrency = 0 }) []
"#,
        )
        .expect_err("max-concurrency < 1 must be rejected");
    let bad_conc_msg = bad_conc.to_string();
    assert!(
        bad_conc_msg.contains("Exec-Proc-Batch-Opts")
            && bad_conc_msg.contains("max-concurrency >= 1"),
        "expected Exec-Proc-Batch-Opts max-concurrency error, got: {}",
        bad_conc_msg
    );

    // 5. Security: `forbid_exec_proc_with_message` MUST block `Exec-Proc-Batch-Opts`.
    let mut forbidden_host = Host::sandbox(500_000)
        .with_shell()
        .forbid_exec_proc_with_message("proc disabled by policy");
    let forbid_err = forbidden_host
        .eval_str(
            r#"
use std.os.{ default-batch-opts, exec-proc-batch-opts }
exec-proc-batch-opts default-batch-opts []
"#,
        )
        .expect_err("forbid_exec_proc_with_message must block Exec-Proc-Batch-Opts");
    assert!(
        forbid_err.to_string().contains("proc disabled by policy"),
        "got: {}",
        forbid_err
    );

    // 6. Security: `with_exec_allowlist` enforces allowlist on `Exec-Proc-Batch-Opts`.
    let mut allow_host = Host::sandbox(500_000).with_exec_allowlist(["/bin/true"]);
    let denied_disallowed: bool = allow_host
        .eval_str_as(
            r#"
use std.os.{ default-proc, default-batch-opts, exec-proc-batch-opts }
res = exec-proc-batch-opts default-batch-opts [
    Proc-Req { ..default-proc, argv = ["/bin/sh", "-c", "echo bad"] },
]
match list-get 0 res do
    | Some (Err (Proc-Denied m)) -> str-contains "not in allowlist" m
    | _ -> false
end
"#,
        )
        .expect("allowlist check must return Proc-Denied for unlisted program");
    assert!(denied_disallowed);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave13a_core_section_5_2_strict_show_choice_multifile_lsp_and_opaque_privacy() {
    // 1. `Host::new().with_stdout(...).with_strict_effects(true)` accepts `Show`
    //    (typed as returning `String`) AND `Choice`.
    let mut stdout_buf = Vec::new();
    let mut strict_host = Host::new()
        .with_stdout(&mut stdout_buf)
        .with_strict_effects(true);
    let (shown_len, chosen): (i64, String) = strict_host
        .eval_str_as(
            r#"
effect Show
effect Choice

record Choice-Req = { cond :: Bool, then :: String, other :: String }

s = Show 12345
c = Choice (Choice-Req { cond = true, then = "picked-then", other = "picked-other" })
(str-len s, c)
"#,
        )
        .expect("strict_effects host with stdout must accept Show (String) and Choice");
    assert_eq!(shown_len, 5);
    assert_eq!(chosen, "picked-then");

    // 2. Multi-file LSP (`analyze_module_document`) populates `std.*` completions
    //    and signature help from `module_std_needs`.
    let child_src = Source::named(
        r#"
use std.json.{ parse }
use std.os.{ env }
@pub { load }
load = k -> match env k do
    | Some raw -> parse raw
    | None -> Err "missing"
end
"#,
        "helper.kk",
    );
    let root_src = Source::named(
        r#"
use helper.{ load }
run = () -> load "CFG"
"#,
        "main.kk",
    );
    let child_mod = Module::from_parts(child_src, vec![]);
    let root_mod = Module::from_parts(root_src, vec![child_mod]);
    let analysis = analyze_module_document(&root_mod);
    assert!(
        analysis
            .completions
            .iter()
            .any(|c| c.label == "Read-Env" || c.label == "Exec-Proc"),
        "multi-file LSP analysis must include std.os completions: {:?}",
        analysis
            .completions
            .iter()
            .map(|c| &c.label)
            .collect::<Vec<_>>()
    );
    assert!(
        analysis
            .signatures
            .iter()
            .any(|s| s.name == "Read-Env" || s.name == "Exec-Proc"),
        "multi-file LSP analysis must include std.os signatures"
    );

    // 3. `opaque type` and `opaque record` NEVER leak private constructors or
    //    fields in hover, completion, document symbols, or `kk doc` (both local
    //    and sibling module, both parameterized and non-parameterized).
    let local_opaque_src = Source::named(
        r#"
@pub { Token, Vault-Box, Secret-Rec, make-token }

;;; Opaque authentication token.
opaque type Token = | Private-Token-Ctor String

;;; Opaque generic box.
opaque type Vault-Box[a] = | Hidden-Box-Ctor a

;;; Opaque record with sensitive internals.
opaque record Secret-Rec[k] = {
    private-secret-field :: String,
    private-key-field :: k,
}

make-token :: String -> Token
make-token = s -> Private-Token-Ctor s
"#,
        "vault.kk",
    );
    let local_analysis = analyze_document(Arc::clone(&local_opaque_src));
    for forbidden in [
        "Private-Token-Ctor",
        "Hidden-Box-Ctor",
        "private-secret-field",
        "private-key-field",
    ] {
        for sym in &local_analysis.symbols {
            if matches!(sym.name.as_str(), "Token" | "Vault-Box" | "Secret-Rec") {
                let detail = sym.detail.as_deref().unwrap_or("");
                assert!(
                    !detail.contains(forbidden),
                    "document symbol `{}` leaked `{}` in detail: {}",
                    sym.name,
                    forbidden,
                    detail
                );
            }
        }
        for comp in &local_analysis.completions {
            if matches!(comp.label.as_str(), "Token" | "Vault-Box" | "Secret-Rec") {
                let detail = comp.detail.as_deref().unwrap_or("");
                let docs = comp.documentation.as_deref().unwrap_or("");
                assert!(
                    !detail.contains(forbidden) && !docs.contains(forbidden),
                    "completion `{}` leaked `{}`: detail={:?}, docs={:?}",
                    comp.label,
                    forbidden,
                    detail,
                    docs
                );
            }
        }
        for hover in &local_analysis.hovers {
            if hover.contents.contains("opaque type") || hover.contents.contains("opaque record") {
                assert!(
                    !hover.contents.contains(forbidden),
                    "opaque hover leaked `{}`: {}",
                    forbidden,
                    hover.contents
                );
            }
        }
    }
    let token_sym = local_analysis
        .symbols
        .iter()
        .find(|s| s.name == "Token")
        .expect("Token symbol");
    assert_eq!(token_sym.detail.as_deref(), Some("opaque type Token"));
    let box_sym = local_analysis
        .symbols
        .iter()
        .find(|s| s.name == "Vault-Box")
        .expect("Vault-Box symbol");
    assert_eq!(box_sym.detail.as_deref(), Some("opaque type Vault-Box[a]"));
    let rec_sym = local_analysis
        .symbols
        .iter()
        .find(|s| s.name == "Secret-Rec")
        .expect("Secret-Rec symbol");
    assert_eq!(
        rec_sym.detail.as_deref(),
        Some("opaque record Secret-Rec[k]")
    );

    let rendered_doc = render_module_markdown(&extract_module_doc(Arc::clone(&local_opaque_src)));
    assert!(rendered_doc.contains("opaque type Token"));
    assert!(rendered_doc.contains("opaque type Vault-Box[a]"));
    assert!(rendered_doc.contains("opaque record Secret-Rec[k]"));
    for forbidden in [
        "Private-Token-Ctor",
        "Hidden-Box-Ctor",
        "private-secret-field",
        "private-key-field",
    ] {
        assert!(
            !rendered_doc.contains(forbidden),
            "kk doc markdown leaked opaque internal `{}`: {}",
            forbidden,
            rendered_doc
        );
    }

    // Sibling module opaque types must also hide private constructors/fields.
    let consumer_src = Source::named(
        r#"
use vault.{ Token, Vault-Box, Secret-Rec, make-token }

use-tok :: String -> Token
use-tok = s -> make-token s
"#,
        "app.kk",
    );
    let sibling_mod = Module::from_parts(local_opaque_src, vec![]);
    let app_mod = Module::from_parts(consumer_src, vec![sibling_mod]);
    let app_analysis = analyze_module_document(&app_mod);
    for forbidden in [
        "Private-Token-Ctor",
        "Hidden-Box-Ctor",
        "private-secret-field",
        "private-key-field",
    ] {
        for hover in &app_analysis.hovers {
            assert!(
                !hover.contents.contains(forbidden),
                "sibling opaque hover leaked `{}`: {}",
                forbidden,
                hover.contents
            );
        }
        for comp in &app_analysis.completions {
            assert!(
                comp.label != forbidden
                    && !comp.detail.as_deref().unwrap_or("").contains(forbidden)
                    && !comp
                        .documentation
                        .as_deref()
                        .unwrap_or("")
                        .contains(forbidden),
                "sibling opaque completion leaked `{}`: {:?}",
                forbidden,
                comp
            );
        }
    }

    // 4. Bare `Span-Diagnostic` lazily loads `std.grammar`.
    let mut gram_host = Host::sandbox(500_000);
    let lazy_diag: bool = gram_host
        .eval_str_as(
            r#"
idx = std.grammar.make-line-index "hello world"
sp = Scan-Span { rule = "w", depth = 0, start = 0, end = 5 }
d = Span-Diagnostic { file = "a.kk", index = idx, span = sp, message = "note" }
d.file == "a.kk"
"#,
        )
        .expect("bare Span-Diagnostic must lazily load std.grammar");
    assert!(lazy_diag);
}

#[test]
fn wave13a1_temp_dir_restricted_subdir_teardown_and_host_drop_cleanup() {
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let base = std::env::temp_dir().join(format!(
        "kk_w13a1_temp_cleanup_{}_{}",
        std::process::id(),
        nonce
    ));
    std::fs::create_dir_all(&base).unwrap();

    // 1. `with-temp-dir` cleanly tears down restricted `0o500` (and `0o000` on Unix)
    //    subdirectories containing nested files without failing with EACCES.
    let mut host = Host::sandbox(500_000).with_mktemp_dir(&base);
    let removed_path: String = host
        .eval_str_as(
            r#"
use std.os.{ with-temp-dir, dir-mkdir, dir-write-file, dir-chmod }
unwrap (with-temp-dir "rosub" (tmp -> do
    _ = unwrap (dir-mkdir 0o700 tmp.dir "locked")
    _ = unwrap (dir-write-file tmp.dir "locked/secret.txt" "hello")
    _ = unwrap (dir-chmod 0o500 tmp.dir "locked")
    _ = unwrap (dir-mkdir 0o700 tmp.dir "sealed")
    _ = unwrap (dir-write-file tmp.dir "sealed/inner.txt" "world")
    _ = unwrap (dir-chmod 0o000 tmp.dir "sealed")
    tmp.path
end))
"#,
        )
        .expect("with-temp-dir with 0o500 and 0o000 subdirs must succeed");
    assert!(
        !PathBuf::from(&removed_path).exists(),
        "temp dir with 0o500/0o000 subdirs `{}` must be fully deleted on disk",
        removed_path
    );
    drop(host);

    // 2. When a script exhausts VM step budget inside `with-temp-dir` (skipping
    //    guest `defer`), dropping `Host` still removes the orphaned temp dir on disk.
    let leak_base = base.join("budget_leak");
    std::fs::create_dir_all(&leak_base).unwrap();
    {
        let mut tight_host = Host::sandbox(4_000).with_mktemp_dir(&leak_base);
        let budget_err = tight_host
            .eval_str(
                r#"
use std.os.{ with-temp-dir, dir-mkdir, dir-write-file, dir-chmod }
with-temp-dir "orphan" (tmp -> do
    _ = unwrap (dir-mkdir 0o700 tmp.dir "sub")
    _ = unwrap (dir-write-file tmp.dir "sub/a.txt" "payload")
    _ = unwrap (dir-chmod 0o500 tmp.dir "sub")
    spin = n -> spin (n + 1)
    spin 0
end)
"#,
            )
            .expect_err("infinite loop inside with-temp-dir must exhaust tight step budget");
        assert!(
            budget_err.to_string().contains("Budget")
                || budget_err.to_string().contains("step budget"),
            "expected budget exhaustion error, got: {}",
            budget_err
        );
        // Before `tight_host` is dropped, the orphaned temp dir still exists because `defer` was skipped.
        let entries_before: Vec<_> = std::fs::read_dir(&leak_base)
            .unwrap()
            .flatten()
            .collect();
        assert_eq!(
            entries_before.len(),
            1,
            "expected 1 orphaned temp dir on disk before Host::drop, found {}",
            entries_before.len()
        );
        drop(tight_host);
    }

    let entries_after: Vec<_> = std::fs::read_dir(&leak_base)
        .unwrap()
        .flatten()
        .collect();
    assert!(
        entries_after.is_empty(),
        "Host::drop must clean up all remaining live temp dirs after budget exhaustion, remaining: {:?}",
        entries_after
    );

    let _ = std::fs::remove_dir_all(&base);
}
