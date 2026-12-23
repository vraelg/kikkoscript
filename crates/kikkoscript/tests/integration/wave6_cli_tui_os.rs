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

use std::{
    collections::BTreeMap,
    fs,
    io::Cursor,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

use kikkoscript::{
    format_source,
    kernel::{TermEvent, TermKey},
    Data, Host, HostError, MockTermDriver, Session,
};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn unique_temp_dir(label: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kikko_wave6_{}_{}_{}",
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
})

root-cmd = Cmd-Spec (Cmd-Info {
    name = "kikko-ctl",
    version = "2.2.0",
    about = "Kikko bootstrap CLI",
    flags = [],
    opts = [],
    args = [],
    subcommands = [deploy-cmd],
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
    dir-path, dir-write-file, dir-read-file, dir-lstat,
    dir-mkdir-all, dir-remove-all, dir-symlink, dir-readlink, dir-rename
}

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
