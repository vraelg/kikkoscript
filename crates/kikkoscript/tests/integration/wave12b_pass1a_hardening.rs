//! Wave 12B Pass 1A regression suite covering:
//! - `KK-P0-02`: `Host::with_os_umask` portable hook.
//! - `KK-P0-03`: Typed `effect Dir-Lookup`, `effect Dir-Caps`, `type Dir-Cap = UserData`,
//!   `dir-write-bytes-opts` (`sync = true`), `on-effect` mockability, and zero ambient globals.
//! - `KK-P0-04`: `std.json.parse-strict` / `parse-exact-strict` and `kikkoscript::json::parse_strict`.
//! - `KK-P1-04` / `KK-P1-05`: `Exec-Proc` env overlay, `NIX_*` denylist, fail-closed CWD roots,
//!   `forbid_exec_explicit_cwd`, `with_exec_max_output_bytes`, and no `execvp` fallback.
//! - `KK-P1-06`: Public `platform_o_nofollow`/`platform_o_nonblock`, `dir-chmod` on `0o000`,
//!   `dir-mkdir` on `0o300`/`0o100`, and `dir-write-bytes-opts` (`sync = true`).
//! - `KK-P1-07`: `std.cli` parent flag/option propagation, `subcommand-required`,
//!   `Opt-Spec.multiple`, and excess/variadic positional arguments.

use kikkoscript::{Host, HostError};

#[cfg(unix)]
use crate::test_helpers::{find_program, unique_temp_dir};

#[test]
fn wave12b_os_umask_custom_host_hook() {
    let um: Result<i64, String> = Host::sandbox(200_000)
        .with_os_umask(|| Ok(0o027))
        .eval_str_as("use std.os.{ umask }\numask ()")
        .expect("with_os_umask Ok must succeed");
    assert_eq!(um, Ok(0o027));

    let um_err: Result<i64, String> = Host::sandbox(200_000)
        .with_os_umask(|| Err("umask disabled".to_string()))
        .eval_str_as("use std.os.{ umask }\numask ()")
        .expect("with_os_umask Err must return Result::Err");
    assert_eq!(um_err, Err("umask disabled".to_string()));
}

#[test]
fn wave12b_dir_lookup_typechecks_without_globals_and_mocks_with_on_effect() {
    // 1. Static typechecking succeeds on a bare `Host::new()` with zero `--ro-dir`/`--rw-dir`.
    let script = r#"
use std.os.{ dir-cap, dir-caps, dir-read-file, default-write-opts, dir-write-bytes-opts }

run-plan :: () -> Result[String, String] can (Dir-Lookup, Dir-Caps, Dir-Read-File, Dir-Write-Bytes, Dir-Write-Bytes-Sync)
run-plan = () -> do
    names = dir-caps ()
    match dir-cap "repo" do
        | Err e -> Err e
        | Ok repo -> match dir-read-file repo "flake.lock" do
            | Err e -> Err e
            | Ok body -> match dir-write-bytes-opts (Write-Opts { ..default-write-opts, sync = true }) repo "out.txt" (bytes-from-str body) do
                | Err e -> Err e
                | Ok () -> Ok (str-join "," names ~ ":" ~ body)
            end
        end
    end
end
"#;
    Host::new()
        .check_str(script)
        .expect("script using Dir-Cap / dir-cap / dir-caps must typecheck with zero ambient globals");

    // 2. Pure offline mocking with `on-effect` requires zero filesystem or host capabilities.
    let mocked: Result<String, String> = Host::sandbox(500_000)
        .with_user_data("fake-cap", 42i64)
        .eval_str_as(
            r#"
use std.os.{ dir-cap, dir-caps, dir-read-file, default-write-opts, dir-write-bytes-opts }

do
    on-effect k do
        | Dir-Caps () -> k.resume ["out", "repo"]
        | Dir-Lookup "repo" -> k.resume (Ok fake-cap)
        | Dir-Lookup other -> k.resume (Err ("missing:" ~ other))
        | Dir-Read-File req -> k.resume (Ok ("mock:" ~ req.path))
        | Dir-Write-Bytes-Sync _ -> k.resume (Ok ())
    end
    names = dir-caps ()
    missing = match dir-cap "nope" do
        | Err m -> m
        | Ok _ -> "unexpected"
    end
    match dir-cap "repo" do
        | Err e -> Err e
        | Ok repo -> match dir-read-file repo "plan.ii" do
            | Err e -> Err e
            | Ok txt -> match dir-write-bytes-opts (Write-Opts { ..default-write-opts, sync = true }) repo "saved" (bytes-from-str txt) do
                | Err e -> Err e
                | Ok () -> Ok (str-join "," names ~ "|" ~ missing ~ "|" ~ txt)
            end
        end
    end
end
"#,
        )
        .expect("on-effect mocking of Dir-Lookup/Dir-Caps/Dir-Write-Bytes-Sync must succeed");
    assert_eq!(mocked, Ok("out,repo|missing:nope|mock:plan.ii".to_string()));
}

#[cfg(unix)]
#[test]
fn wave12b_dir_lookup_no_ambient_global_and_sync_write_and_non_readable_modes() {
    use std::fs;

    let base = unique_temp_dir("w12b_dir_lookup");
    let ro_dir = base.join("ro");
    let rw_dir = base.join("rw");
    fs::create_dir_all(&ro_dir).unwrap();
    fs::create_dir_all(&rw_dir).unwrap();
    fs::write(ro_dir.join("seed.txt"), "hello-seed").unwrap();

    // 1. `with_ro_dir` / `with_rw_dir` must NOT inject ambient lexical globals.
    let ambient_err = Host::sandbox(200_000)
        .with_ro_dir("repo", &ro_dir)
        .check_str("repo")
        .expect_err("ambient global `repo` must not be injected by with_ro_dir");
    assert!(
        matches!(ambient_err, HostError::Syntax(_)),
        "expected unbound variable Syntax error, got {:?}",
        ambient_err
    );

    // 2. User-declared `effect Dir-Lookup` cannot hijack authenticated host `Dir-Lookup`.
    let hijack_err = Host::sandbox(200_000)
        .with_ro_dir("repo", &ro_dir)
        .eval_str("effect Dir-Lookup\nDir-Lookup \"repo\"")
        .expect_err("user-declared effect Dir-Lookup must not hijack std.os Dir-Lookup");
    assert!(
        hijack_err.to_string().contains("Unhandled effect `Dir-Lookup`"),
        "unexpected error: {}",
        hijack_err
    );

    // 3. `dir-caps`, `dir-cap`, `dir-write-bytes-opts` (sync), `dir-chmod` on 0o000, and `dir-mkdir` on 0o300/0o100.
    let checks: Vec<bool> = Host::sandbox(1_000_000)
        .with_ro_dir("repo", &ro_dir)
        .with_rw_dir("out", &rw_dir)
        .eval_str_as(
            r#"
use std.os.{
    dir-cap, dir-caps, dir-read-file, default-write-opts, dir-write-bytes-opts,
    dir-lstat, dir-chmod, dir-mkdir
}

names-ok = dir-caps () == ["out", "repo"]
unknown-ok = is-err (dir-cap "missing")
repo = ok-unwrap (dir-cap "repo")
out = ok-unwrap (dir-cap "out")

sync-opts = Write-Opts { ..default-write-opts, sync = true }
ro-sync-denied = is-err (dir-write-bytes-opts sync-opts repo "nope.txt" (bytes-from-str "x"))
rw-sync-ok = is-ok (dir-write-bytes-opts sync-opts out "SHA256SUMS" (bytes-from-str "abc  file\n"))
read-back = dir-read-file out "SHA256SUMS" == Ok "abc  file\n"
mode-600 = match dir-lstat out "SHA256SUMS" do
    | Ok st -> st.mode == 384
    | Err _ -> false
end

ch-000 = is-ok (dir-chmod 0 out "SHA256SUMS")
st-000 = match dir-lstat out "SHA256SUMS" do
    | Ok st -> st.mode == 0
    | Err _ -> false
end
ch-back = is-ok (dir-chmod 416 out "SHA256SUMS")
st-640 = match dir-lstat out "SHA256SUMS" do
    | Ok st -> st.mode == 416
    | Err _ -> false
end

mk-300 = is-ok (dir-mkdir 192 out "d300")
st-300 = match dir-lstat out "d300" do
    | Ok st -> st.kind == Fs-Dir and st.mode == 192
    | Err _ -> false
end
mk-100 = is-ok (dir-mkdir 64 out "d100")
st-100 = match dir-lstat out "d100" do
    | Ok st -> st.kind == Fs-Dir and st.mode == 64
    | Err _ -> false
end
_ = dir-chmod 448 out "d300"
_ = dir-chmod 448 out "d100"

[
    names-ok, unknown-ok, ro-sync-denied, rw-sync-ok, read-back, mode-600,
    ch-000, st-000, ch-back, st-640, mk-300, st-300, mk-100, st-100
]
"#,
        )
        .expect("live dir-cap / sync / chmod 000 / mkdir 300/100 test must succeed");
    assert_eq!(checks, vec![true; 14]);

    // 4. Re-exported Unix open flags are non-zero.
    assert_ne!(kikkoscript::platform_o_nofollow(), 0);
    assert_ne!(kikkoscript::platform_o_nonblock(), 0);

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave12b_json_parse_strict_rejects_duplicate_keys_at_any_depth() {
    let checks: Vec<bool> = Host::sandbox(500_000)
        .eval_str_as(
            r#"
use std.json.{ parse, parse-exact, parse-strict, parse-exact-strict, get-in, as-int, as-string }

dup-top = match parse-strict "{\"a\":1,\"a\":2}" do
    | Err msg -> str-contains "Duplicate key" msg and str-contains "a" msg
    | Ok _ -> false
end

dup-nested = match parse-strict "{\"nodes\":{\"nixpkgs\":{\"rev\":\"good\"},\"nixpkgs\":{\"rev\":\"evil\"}}}" do
    | Err msg -> str-contains "Duplicate key" msg and str-contains "nixpkgs" msg
    | Ok _ -> false
end

dup-in-arr = match parse-exact-strict "[1, {\"k\": 1, \"k\": 2}]" do
    | Err msg -> str-contains "Duplicate key" msg and str-contains "k" msg
    | Ok _ -> false
end

dup-escaped = match parse-strict "{\"a\":1,\"\\u0061\":2}" do
    | Err msg -> str-contains "Duplicate key" msg
    | Ok _ -> false
end

;; Non-strict `parse` / `parse-exact` keep existing last-key-wins behavior.
legacy-ok = match parse-exact "{\"a\":1,\"a\":2}" do
    | Ok doc -> (get-in ["a"] doc |?> as-int) == Some 2
    | Err _ -> false
end

valid-exact = match parse-exact-strict "{\"nodes\":{\"nixpkgs\":{\"rev\":\"abc\"}},\"version\":7}" do
    | Ok doc ->
        (get-in ["version"] doc |?> as-int) == Some 7
            and (get-in ["nodes", "nixpkgs", "rev"] doc |?> as-string) == Some "abc"
    | Err _ -> false
end

[dup-top, dup-nested, dup-in-arr, dup-escaped, legacy-ok, valid-exact]
"#,
        )
        .expect("std.json strict parser checks must pass");
    assert_eq!(checks, vec![true; 6]);

    // Rust public `kikkoscript::json::parse_strict` API checks.
    assert!(kikkoscript::json::parse_strict(r#"{"a":1,"a":2}"#).is_err());
    assert!(
        kikkoscript::json::parse_strict(r#"{"nodes":{"x":1,"x":2}}"#)
            .unwrap_err()
            .to_string()
            .contains("Duplicate key")
    );
    let ok = kikkoscript::json::parse_strict(r#"{"a":1,"b":{"a":2}}"#).expect("distinct scopes ok");
    assert_eq!(ok.get("a").and_then(|v| v.as_usize()), Some(1));

    // Immediate duplicate-key rejection fails BEFORE parsing a deeply nested value subtree
    // (depth 100 exceeds MAX_JSON_DEPTH = 64, so failing with "Duplicate key" proves the
    // duplicate value was never parsed).
    let deep_val = format!("{}0{}", "[".repeat(100), "]".repeat(100));
    let immediate_input = format!(r#"{{"a":1,"a":{}}}"#, deep_val);
    let imm_err = kikkoscript::json::parse_strict(&immediate_input)
        .expect_err("duplicate key before deep value must fail immediately")
        .to_string();
    assert!(
        imm_err.contains("Duplicate key 'a'"),
        "expected immediate duplicate-key error, got: {}",
        imm_err
    );

    // Long duplicate key preview is truncated to avoid uncharged large error strings.
    let long_key = "k".repeat(200);
    let long_input = format!(r#"{{"{k}":1,"{k}":2}}"#, k = long_key);
    let long_err = kikkoscript::json::parse_strict(&long_input)
        .expect_err("long duplicate key must fail")
        .to_string();
    assert!(
        long_err.contains("Duplicate key") && long_err.contains("...") && long_err.len() < 160,
        "expected truncated duplicate-key preview, got ({} bytes): {}",
        long_err.len(),
        long_err
    );
}

#[cfg(unix)]
#[test]
fn wave12b_exec_proc_overlay_nix_denylist_cwd_policy_output_cap_and_no_execvp() {
    use std::fs;
    use std::os::unix::fs::symlink;

    let env_bin = find_program(&["/usr/bin/env", "/bin/env", "env"]).expect("env binary");
    let printf_bin =
        find_program(&["/usr/bin/printf", "/bin/printf", "printf"]).expect("printf binary");

    let base = unique_temp_dir("w12b_exec");
    let jail = base.join("jail");
    let real_sub = jail.join("real").join("sub");
    fs::create_dir_all(&real_sub).unwrap();
    symlink(jail.join("real"), jail.join("sym")).unwrap();

    // 1. Env overlay keeps allowlisted host `PATH` while overlaying benign `LC_ALL=C`,
    //    blocks Tier 1 keys (`NIX_USER_CONF_FILES`, `PROMPT_COMMAND`, `RESOLV_HOST_CONF`)
    //    unconditionally, and DENIES guest overrides of Tier 2 operational keys
    //    (`NIX_CONFIG`) when only read-only host-inherit `with_exec_env_allowlist` is granted.
    let overlay_ok: Vec<bool> = Host::sandbox(1_000_000)
        .with_exec_env_allowlist([
            "PATH",
            "LC_ALL",
            "NIX_CONFIG",
            "NIX_USER_CONF_FILES",
            "PROMPT_COMMAND",
            "RESOLV_HOST_CONF",
        ])
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }

overlay-res = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "LC_ALL" "C" },
}) do
    | Ok out -> match bytes-to-str out.stdout do
        | Ok txt -> str-contains "LC_ALL=C" txt and str-contains "PATH=" txt
        | Err _ -> false
    end
    | Err _ -> false
end

nix-cfg-denied = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "NIX_CONFIG" "sandbox = true" },
}) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

nix-ucf-denied = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "NIX_USER_CONF_FILES" "/tmp/evil.conf" },
}) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

prompt-cmd-denied = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "PROMPT_COMMAND" "echo pwn" },
}) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

resolv-denied = match exec-proc (Proc-Req {
    ..default-proc,
    argv = [env-bin],
    env = Some { "RESOLV_HOST_CONF" "/tmp/evil.conf" },
}) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

[overlay-res, nix-cfg-denied, nix-ucf-denied, prompt-cmd-denied, resolv-denied]
"#,
        )
        .expect("exec env overlay and two-tier env policy checks must run");
    assert_eq!(overlay_ok, vec![true; 5]);

    // 2. Fail-closed `resolve_exec_program`: nonexistent bare program fails via
    //    `os_which` with zero `execvp` fallback, and relative/backslash path
    //    `"foo\\bar"` fails closed with `Proc-Denied` via `validate_exec_program_spec`.
    let missing_prog_checks: Vec<bool> = Host::sandbox(500_000)
        .with_exec_proc_allowlist(["kk-definitely-nonexistent-binary-w12b", r"foo\bar"])
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
missing-bare = match exec-proc (Proc-Req { ..default-proc, argv = ["kk-definitely-nonexistent-binary-w12b"] }) do
    | Err (Proc-Spawn-Failed msg) -> str-contains "absolute host PATH" msg
    | _ -> false
end
backslash-unix = match exec-proc (Proc-Req { ..default-proc, argv = ["foo\\bar"] }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
[missing-bare, backslash-unix]
"#,
        )
        .expect("missing and backslash program checks must run");
    assert_eq!(missing_prog_checks, vec![true, true]);

    // 3. `with_exec_max_output_bytes` enforces configured output ceiling.
    let cap_checks: Vec<bool> = Host::sandbox(500_000)
        .with_exec_max_output_bytes(10)
        .with_exec_proc_allowlist([&printf_bin])
        .with_value("printf-bin", printf_bin.clone())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
small-ok = is-ok (exec-proc (Proc-Req { ..default-proc, argv = [printf-bin, "1234567890"] }))
over-err = match exec-proc (Proc-Req { ..default-proc, argv = [printf-bin, "12345678901"] }) do
    | Err (Proc-Output-Limit _) -> true
    | _ -> false
end
[small-ok, over-err]
"#,
        )
        .expect("max output bytes check must run");
    assert_eq!(cap_checks, vec![true, true]);

    // 4. `with_exec_cwd_roots([&jail])` rejects BOTH ambient `cwd = None` (when process CWD is outside)
    //    AND intermediate symlinks `jail/sym/sub`, while permitting `jail/real/sub`.
    let cwd_checks: Vec<bool> = Host::sandbox(500_000)
        .with_exec_cwd_roots([&jail])
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin.clone())
        .with_value("real-sub", real_sub.to_string_lossy().into_owned())
        .with_value("via-sym", jail.join("sym").join("sub").to_string_lossy().into_owned())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
ambient-denied = match exec-proc (Proc-Req { ..default-proc, argv = [env-bin], cwd = None }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
sym-denied = match exec-proc (Proc-Req { ..default-proc, argv = [env-bin], cwd = Some (Cwd-Path via-sym) }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
real-ok = is-ok (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], cwd = Some (Cwd-Path real-sub) }))
[ambient-denied, sym-denied, real-ok]
"#,
        )
        .expect("exec cwd roots checks must run");
    assert_eq!(cwd_checks, vec![true, true, true]);

    // 5. `forbid_exec_explicit_cwd()` rejects `cwd = Some(...)` while permitting `cwd = None`.
    let ambient_only_checks: Vec<bool> = Host::sandbox(500_000)
        .forbid_exec_explicit_cwd()
        .with_exec_proc_allowlist([&env_bin])
        .with_value("env-bin", env_bin)
        .with_value("real-sub", real_sub.to_string_lossy().into_owned())
        .eval_str_as(
            r#"
use std.os.{ exec-proc, default-proc }
explicit-denied = match exec-proc (Proc-Req { ..default-proc, argv = [env-bin], cwd = Some (Cwd-Path real-sub) }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
ambient-ok = is-ok (exec-proc (Proc-Req { ..default-proc, argv = [env-bin], cwd = None }))
[explicit-denied, ambient-ok]
"#,
        )
        .expect("forbid_exec_explicit_cwd checks must run");
    assert_eq!(ambient_only_checks, vec![true, true]);

    // 6. Passing `usize::MAX` to max-bytes builders clamps cleanly without
    //    `limit + 1` saturation across exec, stdin, dir-cap, and mktemp.
    fs::write(jail.join("sample.bin"), vec![b'z'; 96 * 1024]).unwrap();
    let mut stdin_cursor = std::io::Cursor::new(b"stdin-ok".to_vec());
    let max_checks: Vec<bool> = Host::sandbox(1_000_000)
        .with_exec_max_output_bytes(usize::MAX)
        .with_stdin_max_bytes(&mut stdin_cursor, usize::MAX)
        .with_ro_dir_max_bytes("ro", &jail, usize::MAX)
        .with_rw_dir_max_bytes("rw", &jail, usize::MAX, usize::MAX)
        .with_mktemp_dir_max_bytes(&jail, usize::MAX)
        .with_exec_proc_allowlist([&printf_bin])
        .with_value("printf-bin", printf_bin)
        .eval_str_as(
            r#"
use std.io.{ read-stdin }
use std.os.{ dir-cap, dir-read-bytes, dir-write-bytes, mktemp-dir, exec-proc, default-proc }

ro = ok-unwrap (dir-cap "ro")
rw = ok-unwrap (dir-cap "rw")
read-ok = match dir-read-bytes ro "sample.bin" do
    | Ok b -> bytes-len b == 98304
    | Err _ -> false
end
write-ok = is-ok (dir-write-bytes rw "tiny.bin" (bytes-from-str "hi"))
mk-ok = match mktemp-dir "max" do
    | Ok s -> is-ok (dir-write-bytes s.dir "ok.txt" (bytes-from-str "ok"))
    | Err _ -> false
end
exec-ok = is-ok (exec-proc (Proc-Req { ..default-proc, argv = [printf-bin, "ok"] }))
stdin-ok = read-stdin () == Ok "stdin-ok"
[read-ok, write-ok, mk-ok, exec-ok, stdin-ok]
"#,
        )
        .expect("usize::MAX max-bytes builders must clamp cleanly");
    assert_eq!(max_checks, vec![true; 5]);

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn wave12b_std_cli_parent_flags_default_command_multiple_and_excess_positionals() {
    let checks: Vec<bool> = Host::sandbox(2_000_000)
        .eval_str_as(
            r#"
use std.cli.{
    flag-spec, opt-spec, arg-spec, format-help, parse-args,
    has-flag, get-opt, get-opts, get-arg
}

verify-cmd = Cmd-Spec (Cmd-Info {
    name = "verify",
    version = "",
    about = "Verify a staged plan directory",
    flags = [flag-spec "strict" (Some "s") "Enable strict checks"],
    opts = [],
    args = [arg-spec "DIR" true "Staged output directory"],
    subcommands = [],
    subcommand-required = true,
})

plan-cmd = Cmd-Spec (Cmd-Info {
    name = "kikko-plan",
    version = "0.1.0",
    about = "Interactive planner and verifier",
    flags = [flag-spec "verbose" (Some "v") "Verbose output"],
    opts = [
        Opt-Spec {
            name = "out",
            short = Some "o",
            value-name = "PATH",
            required = false,
            multiple = false,
            default = None,
            help = "Output directory",
        },
        Opt-Spec {
            name = "ack-downgrade",
            short = None,
            value-name = "PAIR",
            required = false,
            multiple = true,
            default = None,
            help = "Acknowledge downgrade",
        },
    ],
    args = [arg-spec "TARGET" false "Optional target plan path"],
    subcommands = [verify-cmd],
    subcommand-required = false,
})

;; 1. Parent flags and options parsed before subcommand are preserved into subcommand result.
c-parent = match parse-args plan-cmd ["-v", "--ack-downgrade", "a=b", "--ack-downgrade=c=d", "verify", "-s", "/tmp/stage"] do
    | Cli-Ok p ->
        p.command == ["kikko-plan", "verify"]
            and has-flag "verbose" p
            and has-flag "strict" p
            and get-opts "ack-downgrade" p == ["a=b", "c=d"]
            and get-arg 0 p == Some "/tmp/stage"
    | _ -> false
end

;; 2. `subcommand-required = false` allows default command with options only (no subcommand).
c-default-opts = match parse-args plan-cmd ["--out", "/tmp/plan"] do
    | Cli-Ok p -> p.command == ["kikko-plan"] and get-opt "out" p == Some "/tmp/plan" and p.args == []
    | _ -> false
end

;; 3. `subcommand-required = false` treats non-matching token as positional arg, not unknown subcommand.
c-default-pos = match parse-args plan-cmd ["/tmp/plan"] do
    | Cli-Ok p -> p.command == ["kikko-plan"] and p.args == ["/tmp/plan"]
    | _ -> false
end

;; 4. Excess positional argument rejected when last Arg-Spec is not variadic.
c-excess = match parse-args plan-cmd ["/tmp/plan", "extra-arg"] do
    | Cli-Err msg -> msg == "Unexpected argument: extra-arg"
    | _ -> false
end

;; 5. `Opt-Spec.multiple = false` rejects duplicate option across `--opt=`, `--opt`, and `-o`.
c-dup-long = match parse-args plan-cmd ["--out", "/a", "--out", "/b"] do
    | Cli-Err msg -> msg == "Option --out may not be specified more than once"
    | _ -> false
end
c-dup-eq = match parse-args plan-cmd ["--out=/a", "-o", "/b"] do
    | Cli-Err msg -> msg == "Option --out may not be specified more than once"
    | _ -> false
end

;; 6. `variadic = true` on last Arg-Spec accepts arbitrarily many positionals.
var-cmd = Cmd-Spec (Cmd-Info {
    name = "hash",
    version = "",
    about = "Hash files",
    flags = [],
    opts = [],
    args = [Arg-Spec { name = "FILES", required = true, variadic = true, help = "Files to hash" }],
    subcommands = [],
    subcommand-required = true,
})
c-var-ok = match parse-args var-cmd ["a", "b", "c"] do
    | Cli-Ok p -> p.args == ["a", "b", "c"]
    | _ -> false
end
c-var-help = str-contains "<FILES...>" (format-help var-cmd)
c-opt-sub-help = str-contains "[SUBCOMMAND]" (format-help plan-cmd)

;; 7. `subcommand-required = true` still rejects missing and unknown subcommands.
strict-sub = Cmd-Spec (Cmd-Info {
    name = "ctl",
    version = "",
    about = "Strict subcommand CLI",
    flags = [],
    opts = [],
    args = [],
    subcommands = [verify-cmd],
    subcommand-required = true,
})
c-sub-req-missing = match parse-args strict-sub [] do
    | Cli-Err msg -> str-contains "Expected a subcommand" msg
    | _ -> false
end
c-sub-req-unknown = match parse-args strict-sub ["bogus"] do
    | Cli-Err msg -> str-contains "Unknown subcommand" msg
    | _ -> false
end

[
    c-parent, c-default-opts, c-default-pos, c-excess,
    c-dup-long, c-dup-eq, c-var-ok, c-var-help, c-opt-sub-help,
    c-sub-req-missing, c-sub-req-unknown
]
"#,
        )
        .expect("std.cli Wave 12B checks must pass");
    assert_eq!(checks, vec![true; 11]);
}

#[test]
fn wave12b_std_cli_parent_option_defaults_and_required_apply_on_subcommand() {
    let checks: Vec<bool> = Host::sandbox(2_000_000)
        .eval_str_as(
            r#"
use std.cli.{ arg-spec, parse-args, get-opt, get-arg }

leaf-cmd = Cmd-Spec (Cmd-Info {
    name = "apply",
    version = "",
    about = "Apply a staged plan",
    flags = [],
    opts = [
        Opt-Spec {
            name = "format",
            short = Some "f",
            value-name = "FMT",
            required = false,
            multiple = false,
            default = Some "json",
            help = "Leaf output format (shadows parent default)",
        },
    ],
    args = [arg-spec "PLAN" true "Plan path"],
    subcommands = [],
    subcommand-required = true,
})

mid-cmd = Cmd-Spec (Cmd-Info {
    name = "plan",
    version = "",
    about = "Plan commands",
    flags = [],
    opts = [
        Opt-Spec {
            name = "stage-dir",
            short = None,
            value-name = "DIR",
            required = false,
            multiple = false,
            default = Some "/var/tmp/stage",
            help = "Intermediate parent default option",
        },
    ],
    args = [],
    subcommands = [leaf-cmd],
    subcommand-required = true,
})

root-cmd = Cmd-Spec (Cmd-Info {
    name = "kikko",
    version = "1.0.0",
    about = "Root CLI with parent defaults and required option",
    flags = [],
    opts = [
        Opt-Spec {
            name = "profile",
            short = Some "p",
            value-name = "NAME",
            required = true,
            multiple = false,
            default = None,
            help = "Required root profile",
        },
        Opt-Spec {
            name = "config",
            short = Some "c",
            value-name = "FILE",
            required = false,
            multiple = false,
            default = Some "/etc/kikko.toml",
            help = "Root config path with default",
        },
        Opt-Spec {
            name = "format",
            short = None,
            value-name = "FMT",
            required = false,
            multiple = false,
            default = Some "text",
            help = "Root format shadowed by leaf",
        },
    ],
    args = [],
    subcommands = [mid-cmd],
    subcommand-required = true,
})

;; 1. Omitting parent `required = true` option fails when descending into a subcommand.
c-req-missing = match parse-args root-cmd ["plan", "apply", "site.ii"] do
    | Cli-Err msg -> msg == "Missing required option `--profile`"
    | _ -> false
end

;; 2. Supplying parent required option applies grandparent & parent defaults and child override.
c-defaults-applied = match parse-args root-cmd ["--profile", "prod", "plan", "apply", "site.ii"] do
    | Cli-Ok p ->
        p.command == ["kikko", "plan", "apply"]
            and get-opt "profile" p == Some "prod"
            and get-opt "config" p == Some "/etc/kikko.toml"
            and get-opt "stage-dir" p == Some "/var/tmp/stage"
            and get-opt "format" p == Some "json"
            and get-arg 0 p == Some "site.ii"
    | _ -> false
end

;; 3. Explicitly supplying parent options before subcommand overrides parent defaults.
c-explicit-override = match parse-args root-cmd ["-p", "staging", "-c", "/tmp/alt.toml", "--format=yaml", "plan", "--stage-dir=/tmp/s", "apply", "site.ii"] do
    | Cli-Ok p ->
        get-opt "profile" p == Some "staging"
            and get-opt "config" p == Some "/tmp/alt.toml"
            and get-opt "stage-dir" p == Some "/tmp/s"
            and get-opt "format" p == Some "yaml"
    | _ -> false
end

;; 4. Subcommand `--help` still succeeds even when parent has `required = true` options.
c-sub-help = match parse-args root-cmd ["plan", "apply", "--help"] do
    | Cli-Help txt -> str-contains "apply" txt
    | _ -> false
end

[c-req-missing, c-defaults-applied, c-explicit-override, c-sub-help]
"#,
        )
        .expect("std.cli parent option defaults and required checks must pass");
    assert_eq!(checks, vec![true; 4]);
}
