//! Wave 6 integration tests: CLI/TUI/OS bootstrap support for Kikko and
//! general KikkoScript CLI/TUI apps:
//! - `#!` shebang lexing and formatter preservation
//! - Pure zero-`mut` `std.path` POSIX path manipulation
//! - Pure zero-`mut` `std.cli` declarative argument parser and help generator
//! - `std.io` stdout/stderr/flush/bounded-stdin/tty, pure `with-io-buffer`,
//!   and `defer`-unwinding `exit`
//! - `std.term` ANSI/NO_COLOR styling, display-width widgets, Elm `run-app`,
//!   pure `with-mock-term`, and `Host::with_term_driver` RAII cleanup on `exit`
//! - Extended `std.os` (`env`, `clock-*`, `sleep-ms`, `format-utc-iso8601`,
//!   `args`, `pid`, `cwd`, `which`, `Proc-Req.timeout-ms`, `Fs-Stat.uid/gid`,
//!   `dir-path`, `dir-write-file`, `dir-mkdir-all`, `dir-remove-all`,
//!   `dir-symlink`, `dir-readlink`, `dir-rename`)
//! - Incremental `Session` lazy loading of `std.path`, `std.io`, `std.cli`, `std.term`.

use std::{collections::BTreeMap, fs, io::Cursor};

use kikkoscript::{
    format_source,
    kernel::{TermEvent, TermKey},
    Data, Host, HostError, MockTermDriver, Session, TermDriver,
};

use crate::test_helpers::{find_program, unique_temp_dir};

#[test]
fn shebang_lexes_executes_and_formats_idempotently() {
    let src = "#!/usr/bin/env -S kk run --\n\nx = 20 + 22\nx\n";
    let val: i64 = Host::new().eval_str_as(src).expect("shebang script must run");
    assert_eq!(val, 42);

    let formatted = format_source(src).expect("shebang must format cleanly");
    assert!(
        formatted.starts_with("#!/usr/bin/env -S kk run --\n"),
        "formatter must preserve leading shebang, got:\n{}",
        formatted
    );
    let formatted_twice = format_source(&formatted).expect("second format pass");
    assert_eq!(formatted, formatted_twice, "shebang formatting must be idempotent");
}

#[test]
fn std_path_pure_posix_operations() {
    let checks: Vec<bool> = Host::sandbox(1_000_000)
        .eval_str_as(
            r#"
use std.path.{
    is-abs, normalize, join, join-all, split, dirname, basename,
    ext, stem, with-ext, relative
}

c1 = is-abs "/etc/kikko" and not (is-abs "etc/kikko")
c2 = normalize "/a//b/./c/../d/" == "/a/b/d"
c3 = normalize "" == "." and normalize "a/b/../.." == "." and normalize "../../x" == "../../x"
c4 = join "/etc/kikko" "config.toml" == "/etc/kikko/config.toml"
c5 = join "/etc/kikko" "/var/lib/kikko" == "/var/lib/kikko"
c6 = join-all ["/var", "lib", "kikko", "../cache", "idx.db"] == "/var/lib/cache/idx.db"
c7 = split "/a/b/c.txt" == ("/a/b", "c.txt") and split "/" == ("/", "") and split "only.kk" == (".", "only.kk")
c8 = dirname "/a/b/c.txt" == "/a/b" and basename "/a/b/c.txt" == "c.txt"
c9 = ext "/tmp/archive.tar.gz" == Some ".gz" and stem "/tmp/archive.tar.gz" == "archive.tar"
c10 = ext ".bashrc" == None and stem ".bashrc" == ".bashrc"
c11 = with-ext "kkb" "/app/main.kk" == "/app/main.kkb"
c12 = with-ext "" "/app/main.kk" == "/app/main"
c13 = relative "/var/lib/kikko" "/var/lib/kikko/mail/cur" == "mail/cur"
c14 = relative "/var/lib/kikko/a/b" "/var/lib/kikko/c/d" == "../../c/d"
c15 = relative "/a/b" "/a/b" == "."

[c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
"#,
        )
        .expect("std.path suite must pass");
    assert_eq!(checks, vec![true; 15]);
}

#[test]
fn std_cli_parser_help_subcommands_validation_and_env_args() {
    let mut host = Host::sandbox(2_000_000).with_args([
        "deploy",
        "-vf",
        "--env=prod",
        "-t",
        "alpha",
        "-t",
        "beta",
        "cluster-1",
        "--",
        "--extra-raw",
        "pos",
    ]);

    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.cli.{
    flag-spec, opt-spec, arg-spec, default-cmd, format-help,
    parse-args, parse-env-args, has-flag, get-opt, get-opt-or, get-opts, get-arg
}

deploy-cmd = Cmd-Spec (Cmd-Info {
    name = "deploy",
    version = "2.2.0",
    about = "Deploy a Kikko host",
    flags = [
        flag-spec "verbose" (Some "v") "Enable verbose output",
        flag-spec "force" (Some "f") "Skip confirmation",
    ],
    opts = [
        Opt-Spec {
            name = "env",
            short = Some "e",
            value-name = "ENV",
            required = true,
            multiple = false,
            default = None,
            help = "Target environment",
        },
        Opt-Spec {
            name = "tag",
            short = Some "t",
            value-name = "TAG",
            required = false,
            multiple = true,
            default = None,
            help = "Attach release tag",
        },
        Opt-Spec {
            name = "retries",
            short = None,
            value-name = "N",
            required = false,
            multiple = false,
            default = Some "3",
            help = "Retry count",
        },
    ],
    args = [arg-spec "TARGET" true "Target cluster name"],
    subcommands = [],
    subcommand-required = true,
})

root-cmd = Cmd-Spec (Cmd-Info {
    name = "kikko-ctl",
    version = "2.2.0",
    about = "Kikko bootstrap CLI",
    flags = [],
    opts = [],
    args = [],
    subcommands = [deploy-cmd],
    subcommand-required = true,
})

c1 = match parse-env-args root-cmd do
    | Cli-Ok p ->
        p.command == ["kikko-ctl", "deploy"]
        and has-flag "verbose" p
        and has-flag "force" p
        and get-opt "env" p == Some "prod"
        and get-opt-or "retries" "0" p == "3"
        and get-opts "tag" p == ["alpha", "beta"]
        and get-arg 0 p == Some "cluster-1"
        and p.rest == ["--extra-raw", "pos"]
    | _ -> false
end

c2 = match parse-args root-cmd ["--help"] do
    | Cli-Help txt -> str-contains "kikko-ctl" txt and str-contains "deploy" txt
    | _ -> false
end

c3 = match parse-args root-cmd ["--version"] do
    | Cli-Version v -> str-contains "2.2.0" v
    | _ -> false
end

c4 = match parse-args root-cmd ["deploy", "--env", "staging"] do
    | Cli-Err msg -> str-contains "TARGET" msg
    | _ -> false
end

c5 = match parse-args root-cmd ["deploy", "cluster-1"] do
    | Cli-Err msg -> str-contains "--env" msg
    | _ -> false
end

c6 = match parse-args root-cmd ["deploy", "--unknown"] do
    | Cli-Err msg -> str-contains "--unknown" msg
    | _ -> false
end

c7 = str-contains "--verbose" (format-help deploy-cmd)

[c1, c2, c3, c4, c5, c6, c7]
"#,
        )
        .expect("std.cli suite must pass");
    assert_eq!(checks, vec![true; 7]);
}

#[test]
fn std_io_streams_buffer_and_defer_unwinding_exit() {
    // 1. Pure zero-`mut` `with-io-buffer` requires zero host capabilities.
    let (res, out, err): (String, String, String) = Host::sandbox(500_000)
        .eval_str_as(
            r#"
use std.io.{ print, println, eprintln, flush, read-line, is-tty, with-io-buffer }

with-io-buffer ["alice", "bob"] (-> do
    a = option-or "" (read-line ())
    b = option-or "" (read-line ())
    eof = read-line ()
    tty = is-tty :stdout
    print ("hi " ~ a)
    println (" & " ~ b)
    eprintln "tty=${tty}"
    flush ()
    match eof do
        | None -> "eof-ok"
        | Some _ -> "unexpected"
    end
end)
"#,
        )
        .expect("pure with-io-buffer must succeed");
    assert_eq!(res, "eof-ok");
    assert_eq!(out, "hi alice & bob\n");
    assert_eq!(err, "tty=false\n");

    // 2. Host-backed stdout, stderr, bounded stdin, and deterministic TTY.
    let mut stdout_buf = Vec::new();
    let mut stderr_buf = Vec::new();
    let mut stdin_cur = Cursor::new(b"first-line\r\nsecond-line\nrest-bytes".to_vec());
    let (line1, rest, ttys): (Option<String>, String, (bool, bool, bool)) = Host::sandbox(500_000)
        .with_stdout(&mut stdout_buf)
        .with_stderr(&mut stderr_buf)
        .with_stdin(&mut stdin_cur)
        .with_is_tty(false, true, false)
        .eval_str_as(
            r#"
use std.io.{ println, eprintln, flush, read-line, read-stdin, is-tty }

l1 = read-line ()
rem = result-or "ERR" (read-stdin ())
println "to-out"
eprintln "to-err"
flush ()
(l1, rem, (is-tty :stdin, is-tty :stdout, is-tty :stderr))
"#,
        )
        .expect("host-backed std.io must succeed");
    assert_eq!(line1.as_deref(), Some("first-line"));
    assert_eq!(rest, "second-line\nrest-bytes");
    assert_eq!(ttys, (false, true, false));
    assert_eq!(String::from_utf8(stdout_buf).unwrap(), "to-out\n");
    assert_eq!(String::from_utf8(stderr_buf).unwrap(), "to-err\n");

    // 3. Bounded `Read-Line` and `Read-Stdin` reject oversized input cleanly.
    let mut tiny_cur = Cursor::new(b"0123456789abcdef".to_vec());
    let line_cap_err = Host::sandbox(500_000)
        .with_stdin_max_bytes(&mut tiny_cur, 8)
        .eval_str("use std.io.{ read-line }\nread-line ()")
        .expect_err("oversized stdin line must fail closed");
    assert!(line_cap_err.to_string().contains("maximum limit of 8 bytes"));

    // 4. `std.io.exit` unwinds nested `defer` cleanups in exact LIFO order and
    //    returns `HostError::Exit(code)` (normalizing negative/out-of-range codes to 1).
    let mut exit_out = Vec::new();
    let exit_err = Host::sandbox(500_000)
        .with_stdout(&mut exit_out)
        .with_exit()
        .eval_str(
            r#"
use std.io.{ println, exit }

inner = () -> do
    defer (println "defer-inner")
    println "before-exit"
    exit 7
    println "unreachable"
end

do
    defer (println "defer-outer")
    inner ()
end
"#,
        )
        .expect_err("exit 7 must return HostError::Exit(7)");
    assert!(
        matches!(exit_err, HostError::Exit(7)),
        "expected HostError::Exit(7), got: {:?}",
        exit_err
    );
    assert_eq!(
        String::from_utf8(exit_out).unwrap(),
        "before-exit\ndefer-inner\ndefer-outer\n"
    );

    let neg_err = Host::sandbox(500_000)
        .with_exit()
        .eval_str("use std.io.{ exit }\nexit (-1)")
        .expect_err("exit -1 must normalize to non-zero Exit(1)");
    assert!(matches!(neg_err, HostError::Exit(1)));

    let zero_err = Host::sandbox(500_000)
        .with_exit()
        .eval_str("use std.io.{ exit }\nexit 0")
        .expect_err("exit 0 must return HostError::Exit(0)");
    assert!(matches!(zero_err, HostError::Exit(0)));
}

#[test]
fn std_term_pure_mock_widgets_and_host_driver_raii_cleanup_on_exit() {
    // 1. Pure zero-`mut` `with-mock-term` testing Elm `run-app`, widgets, NO_COLOR,
    //    and CJK/emoji display-width padding and truncation.
    let (final_sel, frame_count, widgets_ok): (i64, i64, bool) = Host::sandbox(2_000_000)
        .eval_str_as(
            r#"
use std.term.{
    with-tui, with-mock-term, run-app, term-size,
    no-color-active, style-bold, truncate-width, pad-right,
    draw-box, render-list, render-table, render-status-bar, render-progress
}

(final-state, frames) = with-mock-term (40, 12) [
    Ev-Key Key-Down,
    Ev-Key Key-Down,
    Ev-Key Key-Up,
    Ev-Key (Key-Char "q"),
] (-> with-tui (-> do
    (cols, _rows) = term-size ()
    view = sel -> str-join "\n" (render-list true sel cols ["Inbox", "Sent", "Drafts"])
    update = sel ev -> match ev do
        | Ev-Key Key-Down -> Some (min 2 (sel + 1))
        | Ev-Key Key-Up   -> Some (max 0 (sel - 1))
        | Ev-Key (Key-Char "q") -> None
        | _ -> Some sel
    end
    run-app 50 0 view update
end))

nc-ok = no-color-active (Some "1") and not (no-color-active (Some "")) and not (no-color-active None)
style-ok = style-bold true "hi" == "hi" and str-contains "\x1B[1m" (style-bold false "hi")
trunc-ok = truncate-width 5 "日本語abc" == "日本" and str-display-width (pad-right 6 "日本") == 6
box-ok = count (str-lines (draw-box 12 "Info" ["ok"])) == 3
tbl-ok = count (render-table ["Host", "State"] [8, 6] [["alpha", "up"]]) == 3
bar-ok = str-display-width (render-status-bar true 20 "Kikko" "v2") == 20
prog-ok = render-progress 4 2 4 == "[██░░] 50%"

(final-state, count frames, nc-ok and style-ok and trunc-ok and box-ok and tbl-ok and bar-ok and prog-ok)
"#,
        )
        .expect("std.term pure mock suite must pass");
    assert_eq!(final_sel, 1);
    assert_eq!(frame_count, 4);
    assert!(widgets_ok);

    // 2. Host-backed `MockTermDriver` verifies `with-tui` `defer` cleanup
    //    restores cursor, alt-screen, and raw-mode even when `std.io.exit` fires mid-app.
    let mut driver = MockTermDriver::new(
        60,
        20,
        vec![
            TermEvent::Key(TermKey::Down),
            TermEvent::Key(TermKey::Char("q".to_string())),
        ],
    );
    let err = Host::sandbox(1_000_000)
        .with_exit()
        .with_term_driver(Box::new(&mut driver))
        .eval_str(
            r#"
use std.term.{ with-tui, term-write, term-read-event }
use std.io.{ exit }

with-tui (-> do
    term-write "frame-0"
    _ = term-read-event 10
    exit 9
end)
"#,
        )
        .expect_err("exit 9 inside with-tui must return HostError::Exit(9)");
    assert!(matches!(err, HostError::Exit(9)));
    assert!(!driver.raw_mode, "defer must exit raw mode on exit");
    assert!(!driver.alt_screen, "defer must exit alt screen on exit");
    assert!(!driver.cursor_hidden, "defer must restore cursor on exit");
    assert_eq!(driver.frames, vec!["frame-0".to_string()]);
}

#[cfg(unix)]
#[test]
fn std_os_extended_dir_caps_metadata_clock_env_and_proc_timeout() {
    let sleep_bin = find_program(&["sleep", "/bin/sleep", "/usr/bin/sleep"]).expect("sleep binary");
    let base = unique_temp_dir("std_os_ext");
    let rw_root = base.join("rw");
    let ro_root = base.join("ro");
    fs::create_dir_all(&rw_root).unwrap();
    fs::create_dir_all(&ro_root).unwrap();
    fs::write(ro_root.join("readme.txt"), "hello").unwrap();

    let mut env_map = BTreeMap::new();
    env_map.insert("KIKKO_MODE".to_string(), "bootstrap".to_string());

    let mut host = Host::sandbox(2_000_000)
        .with_env_map(env_map)
        .with_clock()
        .with_clock_sleep_max_ms(500)
        .with_args(["--check", "node-1"])
        .with_os_pid()
        .with_os_cwd()
        .with_os_which()
        .with_rw_dir("rw", &rw_root)
        .with_ro_dir("ro", &ro_root)
        .with_exec_proc_allowlist([&sleep_bin])
        .with_value("sleep-bin", sleep_bin.clone());

    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.os.{
    env, clock-now, clock-monotonic, sleep-ms, format-utc-iso8601,
    args, pid, cwd, which, exec-proc, default-proc,
    dir-cap, dir-path, dir-write-file, dir-read-file, dir-lstat,
    dir-mkdir-all, dir-remove-all, dir-symlink, dir-readlink, dir-rename
}

rw = ok-unwrap (dir-cap "rw")
ro = ok-unwrap (dir-cap "ro")

c-env = env "KIKKO_MODE" == Some "bootstrap" and env "MISSING_KEY" == None
t0 = clock-monotonic ()
_ = sleep-ms 5
t1 = clock-monotonic ()
c-clock = clock-now () > 1700000000000 and t1 >= t0
c-iso = format-utc-iso8601 0 == "1970-01-01T00:00:00.000Z"
    and format-utc-iso8601 1709210096789 == "2024-02-29T12:34:56.789Z"
    and format-utc-iso8601 1797361160000 == "2026-12-15T18:59:20.000Z"
c-args = args () == ["--check", "node-1"]
c-pid = pid () > 0
c-cwd = is-ok (cwd ())
c-which = is-some (which "sh")

; Per-call Proc-Req.timeout-ms fires Proc-Timeout and rejects non-positive values.
c-timeout = match exec-proc (Proc-Req { ..default-proc, argv = [sleep-bin, "5"], timeout-ms = Some 50 }) do
    | Err (Proc-Timeout _) -> true
    | _ -> false
end
c-bad-timeout = match exec-proc (Proc-Req { ..default-proc, argv = [sleep-bin, "0"], timeout-ms = Some 0 }) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end

; Extended Dir-Cap ops: dir-path, dir-mkdir-all, dir-write-file, dir-lstat (uid/gid),
; dir-symlink, dir-readlink, dir-rename, dir-remove-all, and ro-dir write refusal.
c-path = is-ok (dir-path rw)
c-mkdir = is-ok (dir-mkdir-all 493 rw "deep/nested/tree")
c-write = is-ok (dir-write-file rw "deep/nested/tree/a.txt" "payload-1")
c-rename = is-ok (dir-rename rw "deep/nested/tree/a.txt" "deep/nested/tree/b.txt")
c-read = dir-read-file rw "deep/nested/tree/b.txt" == Ok "payload-1"
c-stat = match dir-lstat rw "deep/nested/tree/b.txt" do
    | Ok st -> st.kind == Fs-File and st.size == 9 and st.uid >= 0 and st.gid >= 0
    | Err _ -> false
end
c-sym = is-ok (dir-symlink rw "b.txt" "deep/nested/tree/link-b")
    and dir-readlink rw "deep/nested/tree/link-b" == Ok "b.txt"
c-rm-root-denied = is-err (dir-remove-all rw ".")
c-rm-all = is-ok (dir-remove-all rw "deep") and is-err (dir-lstat rw "deep")
c-ro-denied = is-err (dir-write-file ro "nope.txt" "x")
    and is-err (dir-mkdir-all 493 ro "nope")
    and is-err (dir-rename ro "readme.txt" "moved.txt")

[
    c-env, c-clock, c-iso, c-args, c-pid, c-cwd, c-which,
    c-timeout, c-bad-timeout,
    c-path, c-mkdir, c-write, c-rename, c-read, c-stat, c-sym,
    c-rm-root-denied, c-rm-all, c-ro-denied
]
"#,
        )
        .expect("extended std.os suite must pass");
    assert_eq!(checks, vec![true; 19]);

    // Clock-Sleep exceeding host cap must fail closed.
    let sleep_cap = Host::sandbox(100_000)
        .with_clock_sleep_max_ms(10)
        .eval_str("use std.os.{ sleep-ms }\nsleep-ms 500")
        .expect_err("sleep-ms exceeding cap must fail");
    assert!(sleep_cap.to_string().contains("exceeds host maximum"));

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn session_lazily_loads_path_io_cli_and_term_without_clobbering() {
    let mut sess = Session::with_prelude().unwrap();
    let p = sess
        .eval_str("use std.path.{ join }\njoin \"/a/b\" \"../c\"")
        .expect("Session loads std.path");
    assert_eq!(p, Data::string("/a/c".to_string()));

    let io_res = sess
        .eval_str("use std.io.{ println, with-io-buffer }\nwith-io-buffer [] (-> println \"ok\")")
        .expect("Session loads std.io after std.path");
    assert_eq!(
        io_res,
        Data::tuple(vec![
            Data::Unit,
            Data::string("ok\n".to_string()),
            Data::string(String::new()),
        ])
    );

    let cli_res = sess
        .eval_str(
            "use std.cli.{ default-cmd, parse-args }\nmatch parse-args (default-cmd \"t\" \"d\") [\"--help\"] do | Cli-Help _ -> true | _ -> false end",
        )
        .expect("Session loads std.cli (and transitive std.os)");
    assert_eq!(cli_res, Data::Boolean(true));

    let term_res = sess
        .eval_str("use std.term.{ render-progress }\nrender-progress 4 4 4")
        .expect("Session loads std.term");
    assert_eq!(term_res, Data::string("[████] 100%".to_string()));

    // Earlier `std.path` submodule must remain intact on `std`.
    let still_path = sess
        .eval_str("std.path.basename \"/x/y.kk\"")
        .expect("earlier std.path remains available");
    assert_eq!(still_path, Data::string("y.kk".to_string()));
}

#[test]
fn all_sixteen_lazy_std_modules_compose_simultaneously() {
    let ok: bool = Host::sandbox(5_000_000)
        .with_memory_budget(32 * 1024 * 1024)
        .eval_str_as(
            r#"
use std.concurrency.{ scope }
use std.json.{ stringify }
use std.par.{ par-map }
use std.os.{ format-utc-iso8601 }
use std.stream.{ collect, to-sum, mapping }
use std.ord.{ str-ops }
use std.net.{ tcp-open }
use std.grammar.{ default-opts }
use std.map.{ map-get-in }
use std.supervisor.{ default-supervisor-opts }
use std.io.{ with-io-buffer, println }
use std.cli.{ default-cmd, format-help }
use std.term.{ render-progress }
use std.path.{ relative }
use std.fmt.{ to-string, fmt-kv }
use std.pred.{ in-range, matches }

_ = (par-map, tcp-open, default-opts, default-supervisor-opts)
c-ok = scope (_ -> 42) == 42
j-ok = stringify (Json-Int 7) == "7"
o-ok = format-utc-iso8601 0 == "1970-01-01T00:00:00.000Z"
s-ok = collect to-sum (mapping (n -> n * 2)) [1, 2, 3] == 12
ord-ok = str-ops.sort ["b", "a"] == ["a", "b"]
m-ok = map-get-in [:a] { :a 1 } == Some 1
(_, out, _) = with-io-buffer [] (-> println "ok")
io-ok = out == "ok\n"
cli-ok = str-contains "demo" (format-help (default-cmd "demo" "help"))
term-ok = render-progress 2 2 2 == "[██] 100%"
path-ok = relative "/a/b" "/a/c/d" == "../c/d"
fmt-ok = to-string [1, 2] == "[1, 2]" and fmt-kv "n" 7 == "n = 7"
pred-ok = matches (in-range 1 10) 5 and (5 ~~ in-range 1 10)
c-ok and j-ok and o-ok and s-ok and ord-ok and m-ok and io-ok and cli-ok and term-ok and path-ok and fmt-ok and pred-ok
"#,
        )
        .expect("loading all 16 lazy std modules simultaneously must typecheck and run cleanly");
    assert!(ok);
}

#[test]
fn wave12d_std_term_ansi_truncate_draw_box_sanitization_and_ctrl_c_fleet_tui() {
    let checks: Vec<bool> = Host::sandbox(2_000_000)
        .eval_str_as(
            r#"
use std.term.{ truncate-width, pad-right, draw-box, render-progress, style-fg, style-bold }

;; 1. ANSI-preserving `truncate-width` preserves escapes zero-width and resets on truncation.
t1 = truncate-width 5 "\x1B[31mhello world\x1B[0m" == "\x1B[31mhello\x1B[0m"
t2 = truncate-width 5 "\x1B[31mhello\x1B[32mworld\x1B[0m" == "\x1B[31mhello\x1B[0m"
t3 = truncate-width 5 "\x1B[31m日本語abc\x1B[0m" == "\x1B[31m日本\x1B[0m"
t4 = truncate-width 4 "ab\x1B[31mcdef\x1B[0m" == "ab\x1B[31mcd\x1B[0m"
t5 = truncate-width 2 "ab\x1B[31mcdef\x1B[0m" == "ab"
t6 = truncate-width 1 "\x1B[31m日\x1B[0m" == ""
t7 = truncate-width 5 "\x1B[31mhello\x1B[0m" == "\x1B[31mhello\x1B[0m"
t8 = truncate-width 0 "\x1B[31mhello\x1B[0m" == ""
styled-wide = style-bold false (style-fg false :cyan "status-running-ok")
t9 = str-display-width (truncate-width 6 styled-wide) == 6
    and str-ends-with "\x1B[0m" (truncate-width 6 styled-wide)
    and str-contains "\x1B[1m" (truncate-width 6 styled-wide)
t10 = str-display-width (pad-right 8 "\x1B[32mabcdefghij\x1B[0m") == 8
    and str-ends-with "\x1B[0m" (pad-right 8 "\x1B[32mabcdefghij\x1B[0m")

;; 1b. OSC 8 hyperlinks are closed cleanly with `\x1B]8;;\x07\x1B[0m` on truncation.
t11 = truncate-width 5 "\x1B]8;;https://example.com\x07hello world\x1B]8;;\x07"
    == "\x1B]8;;https://example.com\x07hello\x1B]8;;\x07\x1B[0m"
t12 = truncate-width 5 "\x1B]8;id=1;https://example.com\x1B\\hello world\x1B]8;;\x1B\\"
    == "\x1B]8;id=1;https://example.com\x1B\\hello\x1B]8;;\x07\x1B[0m"
t13 = truncate-width 4 "\x1B]8;;https://example.com\x07hi\x1B]8;;\x07 world"
    == "\x1B]8;;https://example.com\x07hi\x1B]8;;\x07 w\x1B[0m"
t14 = truncate-width 2 "ab\x1B]8;;https://example.com\x07cdef\x1B]8;;\x07" == "ab"
t15 = truncate-width 1 "\x1B]8;;https://example.com\x07日\x1B]8;;\x07" == ""
t16 = truncate-width 5 "\x1B]8;;https://example.com\x07\x1B[36mhello world\x1B[0m\x1B]8;;\x07"
    == "\x1B]8;;https://example.com\x07\x1B[36mhello\x1B]8;;\x07\x1B[0m"
t17 = truncate-width 500 (str-repeat 600 "a") == str-repeat 500 "a"

;; 2. `draw-box` sanitizes tabs, CR, and LF in title and body lines while keeping exact column alignment.
box-ctrl = draw-box 16 "A\tB\nC" ["col1\tcol2", "line1\r\nline2", "pre\rpost"]
box-ctrl-lines = str-lines box-ctrl
b1 = count box-ctrl-lines == 5
    and not (str-contains "\t" box-ctrl)
    and not (str-contains "\r" box-ctrl)
    and all (l -> str-display-width l == 16) box-ctrl-lines

;; 3. `draw-box` with inner == 2 (width <= 4) and narrow wide-char title never overflows border width.
box-tiny = draw-box 4 "Info" ["abcd"]
tiny-lines = str-lines box-tiny
b2 = count tiny-lines == 3
    and all (l -> str-display-width l == 4) tiny-lines
    and list-get 0 tiny-lines == Some "┌──┐"

box-wide-title = draw-box 5 "日本" ["xy"]
wide-lines = str-lines box-wide-title
b3 = count wide-lines == 3
    and all (l -> str-display-width l == 5) wide-lines
    and list-get 0 wide-lines == Some "┌───┐"

;; 3b. `render-progress` clamps negative and zero bar widths cleanly.
p1 = render-progress (-5) 5 10 == "[] 50%"
p2 = render-progress 0 5 10 == "[] 50%"
p3 = render-progress 10 5 10 == "[█████░░░░░] 50%"

[t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, b1, b2, b3, p1, p2, p3]
"#,
        )
        .expect("std.term Wave 12D checks must pass");
    assert_eq!(checks, vec![true; 23]);

    // 4. `examples/kikko-fleet-tui.kk` exits cleanly on `Ctrl-C` under `-isig` raw mode.
    let src = include_str!("../../../../examples/kikko-fleet-tui.kk");
    let mut driver = MockTermDriver::new(
        76,
        24,
        vec![
            TermEvent::Key(TermKey::Down),
            TermEvent::Key(TermKey::Ctrl("c".to_string())),
        ],
    );
    let ctrl_c_script = format!(
        r#"
{}
use std.concurrency.{{ scope, make-queue }}
final-m = scope (s -> do
    q = make-queue s 2
    hosts = [
        Host-Telemetry {{ name = "node-a", region = "tyo", healthy = true, cpu-load = 0.5, mem-mib = 1024, latency-ms = 8 }},
        Host-Telemetry {{ name = "node-b", region = "osa", healthy = false, cpu-load = 1.25, mem-mib = 2048, latency-ms = 95 }},
    ]
    run-fleet-tui-with-queue true hosts q (-> ())
end)
final-m.selected
"#,
        src.rsplit_once("mod do").map(|(head, _)| head).unwrap_or(src)
    );
    let sel: i64 = Host::sandbox(5_000_000)
        .with_term_driver(Box::new(&mut driver))
        .eval_str_as(&ctrl_c_script)
        .expect("fleet TUI must exit cleanly on Ctrl-C");
    assert_eq!(sel, 1);
    assert!(!driver.is_active());
    assert_eq!(driver.frames.len(), 2);
}

#[test]
fn wave12d_std_cli_inherited_flags_posix_double_dash_and_diagnostics() {
    let checks: Vec<bool> = Host::sandbox(3_000_000)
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
    opts = [
        Opt-Spec {
            name = "mode",
            short = Some "m",
            value-name = "MODE",
            required = false,
            multiple = false,
            default = Some "fast",
            help = "Verification mode",
        },
    ],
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
            default = Some "/var/tmp/out",
            help = "Output directory",
        },
        Opt-Spec {
            name = "offset",
            short = None,
            value-name = "N",
            required = false,
            multiple = false,
            default = None,
            help = "Numeric offset",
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

;; 1. Inherited parent flags and options work AFTER subcommand (long, short, bundled, and `--opt=val`).
c-inh-after = match parse-args plan-cmd ["verify", "-vs", "--out=/tmp/x", "--ack-downgrade", "a=b", "/tmp/stage"] do
    | Cli-Ok p ->
        p.command == ["kikko-plan", "verify"]
            and has-flag "verbose" p
            and has-flag "strict" p
            and get-opt "out" p == Some "/tmp/x"
            and get-opts "ack-downgrade" p == ["a=b"]
            and get-arg 0 p == Some "/tmp/stage"
    | _ -> false
end

c-inh-short-opt = match parse-args plan-cmd ["verify", "-o/tmp/y", "--verbose", "/tmp/stage"] do
    | Cli-Ok p -> has-flag "verbose" p and get-opt "out" p == Some "/tmp/y" and get-arg 0 p == Some "/tmp/stage"
    | _ -> false
end

;; 2. True POSIX `--` feeds positional `Arg-Spec` slots up to capacity and puts excess into `rest`.
c-dd-fixed = match parse-args plan-cmd ["verify", "--", "-my-dir"] do
    | Cli-Ok p -> p.args == ["-my-dir"] and p.rest == []
    | _ -> false
end

c-dd-overflow = match parse-args plan-cmd ["verify", "--", "-my-dir", "extra1", "extra2"] do
    | Cli-Ok p -> p.args == ["-my-dir"] and p.rest == ["extra1", "extra2"]
    | _ -> false
end

c-dd-dash-h = match parse-args plan-cmd ["verify", "--", "-h"] do
    | Cli-Ok p -> p.args == ["-h"] and p.rest == []
    | _ -> false
end

var-cmd = Cmd-Spec (Cmd-Info {
    name = "hash",
    version = "",
    about = "Hash files",
    flags = [],
    opts = [],
    args = [Arg-Spec { name = "FILES", required = true, variadic = true, help = "Files" }],
    subcommands = [],
    subcommand-required = true,
})
c-dd-variadic = match parse-args var-cmd ["--", "-a", "--help", "-b"] do
    | Cli-Ok p -> p.args == ["-a", "--help", "-b"] and p.rest == []
    | _ -> false
end

empty-args-cmd = Cmd-Spec (Cmd-Info {
    name = "run",
    version = "",
    about = "Pass through",
    flags = [],
    opts = [],
    args = [],
    subcommands = [],
    subcommand-required = false,
})
c-dd-empty = match parse-args empty-args-cmd ["--", "x", "y"] do
    | Cli-Ok p -> p.args == [] and p.rest == ["x", "y"]
    | _ -> false
end

;; 3. Bundled `-vh` / `-vV` return `Cli-Help` / `Cli-Version` unless claimed by a declared short flag.
c-bundle-help = match parse-args plan-cmd ["-vh"] do
    | Cli-Help txt -> str-contains "USAGE:\n    kikko-plan [OPTIONS]" txt
    | _ -> false
end

c-bundle-ver = match parse-args plan-cmd ["-vV"] do
    | Cli-Version v -> v == "kikko-plan 0.1.0"
    | _ -> false
end

c-sub-bundle-help = match parse-args plan-cmd ["verify", "-sh"] do
    | Cli-Help txt -> str-contains "USAGE:\n    kikko-plan verify [OPTIONS] <DIR>" txt
    | _ -> false
end

custom-h-cmd = Cmd-Spec (Cmd-Info {
    name = "du",
    version = "",
    about = "Disk usage",
    flags = [
        flag-spec "verbose" (Some "v") "Verbose",
        flag-spec "human" (Some "h") "Human readable",
    ],
    opts = [],
    args = [],
    subcommands = [],
    subcommand-required = false,
})
c-custom-h = match parse-args custom-h-cmd ["-vh"] do
    | Cli-Ok p -> has-flag "verbose" p and has-flag "human" p
    | _ -> false
end

;; 4. `--flag=val` on a boolean flag returns clear error instead of `Unknown option`.
c-flag-eq = match parse-args plan-cmd ["--verbose=true"] do
    | Cli-Err msg -> msg == "Flag '--verbose' does not take a value"
    | _ -> false
end

c-sub-flag-eq = match parse-args plan-cmd ["verify", "--verbose=0", "/tmp/stage"] do
    | Cli-Err msg -> msg == "Flag '--verbose' does not take a value"
    | _ -> false
end

;; 5. `--opt --other` / `-o -v` rejects consuming known flags as values, while allowing `-5` and `-`.
c-opt-swallow-long = match parse-args plan-cmd ["--out", "--verbose"] do
    | Cli-Err msg -> msg == "Option '--out' requires a value (got '--verbose')"
    | _ -> false
end

c-opt-swallow-short = match parse-args plan-cmd ["-o", "-v"] do
    | Cli-Err msg -> msg == "Option '--out' requires a value (got '-v')"
    | _ -> false
end

c-opt-swallow-help = match parse-args plan-cmd ["--out", "--help"] do
    | Cli-Err msg -> msg == "Option '--out' requires a value (got '--help')"
    | _ -> false
end

c-opt-swallow-dd = match parse-args plan-cmd ["--out", "--"] do
    | Cli-Err msg -> msg == "Option '--out' requires a value (got '--')"
    | _ -> false
end

c-neg-num-ok = match parse-args plan-cmd ["--offset", "-5"] do
    | Cli-Ok p -> get-opt "offset" p == Some "-5"
    | _ -> false
end

c-dash-val-ok = match parse-args plan-cmd ["--out", "-"] do
    | Cli-Ok p -> get-opt "out" p == Some "-"
    | _ -> false
end

c-inline-eq-ok = match parse-args plan-cmd ["--out=--verbose"] do
    | Cli-Ok p -> get-opt "out" p == Some "--verbose"
    | _ -> false
end

;; 6. `format-help` shows full subcommand path, defaults, repeatable notes, and `GLOBAL OPTIONS:`.
c-root-help = do
    txt = format-help plan-cmd
    str-contains "[default: /var/tmp/out]" txt and str-contains "[repeatable]" txt
end

c-sub-help = match parse-args plan-cmd ["verify", "--help"] do
    | Cli-Help txt ->
        str-contains "USAGE:\n    kikko-plan verify [OPTIONS] <DIR>" txt
            and str-contains "[default: fast]" txt
            and str-contains "GLOBAL OPTIONS:" txt
            and str-contains "--verbose" txt
            and str-contains "[default: /var/tmp/out]" txt
            and str-contains "[repeatable]" txt
    | _ -> false
end

[
    c-inh-after, c-inh-short-opt,
    c-dd-fixed, c-dd-overflow, c-dd-dash-h, c-dd-variadic, c-dd-empty,
    c-bundle-help, c-bundle-ver, c-sub-bundle-help, c-custom-h,
    c-flag-eq, c-sub-flag-eq,
    c-opt-swallow-long, c-opt-swallow-short, c-opt-swallow-help, c-opt-swallow-dd,
    c-neg-num-ok, c-dash-val-ok, c-inline-eq-ok,
    c-root-help, c-sub-help,
]
"#,
        )
        .expect("std.cli Wave 12D checks must pass");
    assert_eq!(checks, vec![true; 22]);
}

#[test]
fn wave12d_std_path_edge_cases() {
    let checks: Vec<bool> = Host::sandbox(1_000_000)
        .eval_str_as(
            r#"
use std.path.{ split, dirname, basename, ext, stem, with-ext, relative }

p1 = split "///a" == ("/", "a")
p2 = split "foo//bar" == ("foo", "bar")
p3 = split "///a///b" == ("/a", "b")
p4 = split "///" == ("/", "")
p5 = split "dir/.." == ("dir", "..")
p6 = dirname "///a" == "/" and basename "///a" == "a"

e1 = ext ".." == None and stem ".." == ".."
e2 = ext "." == None and stem "." == "."
e3 = ext "foo." == None and stem "foo." == "foo."
e4 = ext "dir/.." == None and stem "dir/.." == ".."
e5 = ext ".env.local" == Some ".local" and stem ".env.local" == ".env"

w1 = with-ext "bak" ".." == ".."
w2 = with-ext "bak" "." == "."
w3 = with-ext "bak" "" == ""
w4 = with-ext "bak" "/" == "/"
w5 = with-ext "bak" "dir/.." == "dir/.."
w6 = with-ext "bak" "./main.kk" == "./main.bak"

r1 = relative "../a" "b" == "b"
r2 = relative "../a" "../b" == "../b"
r3 = relative "../../a" "../b" == "../b"
r4 = relative "../a" "../../b" == "../../b"
r5 = relative ".." "." == "."
r6 = relative ".." ".." == "."
r7 = relative "a/b" "../c" == "../../../c"

[
    p1, p2, p3, p4, p5, p6,
    e1, e2, e3, e4, e5,
    w1, w2, w3, w4, w5, w6,
    r1, r2, r3, r4, r5, r6, r7,
]
"#,
        )
        .expect("std.path Wave 12D edge cases must pass");
    assert_eq!(checks, vec![true; 24]);
}

#[test]
fn wave12d_modified_kk_files_format_cleanly_and_idempotently() {
    for (name, src) in [
        ("std_term.kk", include_str!("../../src/std_term.kk")),
        ("std_cli.kk", include_str!("../../src/std_cli.kk")),
        ("std_path.kk", include_str!("../../src/std_path.kk")),
        (
            "kikko-fleet-tui.kk",
            include_str!("../../../../examples/kikko-fleet-tui.kk"),
        ),
    ] {
        let formatted = format_source(src).unwrap_or_else(|e| panic!("format {} failed: {}", name, e));
        let formatted_twice = format_source(&formatted)
            .unwrap_or_else(|e| panic!("second format pass {} failed: {}", name, e));
        assert_eq!(
            formatted, formatted_twice,
            "{} formatting must be idempotent",
            name
        );
    }
}
