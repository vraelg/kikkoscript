;;;; Optional host-backed OS, filesystem, clock, env, CSPRNG, jailed `Dir-Cap`,
;;;; and shell-free subprocess module (`std.os`).
;;;;
;;;; Lazily loaded only when a script explicitly references `std.os`
;;;; (`use std.os.{ ... }` or `std.os.*`), `std.cli`, or `Exec-Proc`.
;;;; All effects declared here remain sealed by default in `Host::new`
;;;; and `Host::sandbox` unless explicitly granted by the Rust `Host` or `kk run`
;;;; confinement flags, or mocked locally with `on-effect` for deterministic testing.

;;; Working directory specification for `Proc-Req` and `Interactive-Proc-Req`.
type Proc-Cwd =
    | Cwd-Path String
    | Cwd-Dir (Dir-Cap, String)

;;; Standard-input payload for `Proc-Req` (`exec-proc`, `exec-proc-batch`,
;;; `exec-proc-batch-opts`), supporting both plain `Bytes` (`Stdin-Bytes`) and
;;; zeroize-on-drop `Secret-Bytes` (`Stdin-Secret`).
type Proc-Stdin =
    | Stdin-Bytes Bytes
    | Stdin-Secret Secret-Bytes

;;; Shell-free subprocess invocation request (`exec-proc`; construct concisely
;;; with `Proc-Req { argv = ["rg", pat], .. }`).
record Proc-Req = {
    argv :: List[String],
    cwd :: Option[Proc-Cwd] = None,
    stdin :: Proc-Stdin = Stdin-Bytes (bytes-empty ()),
    env :: Option[Map[String, String]] = None,
    timeout-ms :: Option[Int] = None,
}

;;; Interactive stdio-inheriting shell-free subprocess request (`exec-interactive`;
;;; construct concisely with `Interactive-Proc-Req { argv = ["vim"], .. }`).
record Interactive-Proc-Req = {
    argv :: List[String],
    cwd :: Option[Proc-Cwd] = None,
    env :: Option[Map[String, String]] = None,
}

;;; Captured output from `exec-proc`.
record Proc-Output = {
    stdout :: Bytes,
    stderr :: Bytes,
    exit-code :: Int,
    signal :: Option[Int],
}

;;; Structured subprocess failure ADT returned by `exec-proc` / `exec-interactive`.
type Proc-Error =
    | Proc-Denied String
    | Proc-Spawn-Failed String
    | Proc-Timeout String
    | Proc-Output-Limit String
    | Proc-Io-Error String

;;; POSIX filesystem entry kind returned by `lstat`, `dir-lstat`, and `dir-stat`.
type Fs-Entry-Kind =
    | Fs-File
    | Fs-Dir
    | Fs-Symlink
    | Fs-Fifo
    | Fs-Socket
    | Fs-Char-Dev
    | Fs-Block-Dev
    | Fs-Other

;;; POSIX file metadata record (`lstat`, `dir-lstat`, `dir-stat`).
record Fs-Stat = {
    kind :: Fs-Entry-Kind,
    mode :: Int,
    size :: Int,
    uid :: Int,
    gid :: Int,
    nlink :: Int,
    dev :: Int,
    ino :: Int,
    mtime-ms :: Int,
}

;;; Real, effective, saved-set, and filesystem POSIX user IDs returned by `uid`.
;;; `fsuid` is Linux-only (`Some` on Linux, `None` on non-Linux Unix such as BSD/macOS).
record Os-Uid-Info = {
    uid :: Int,
    euid :: Int,
    svuid :: Option[Int],
    fsuid :: Option[Int],
}

;;; Opaque jailed directory capability handle (`Dir-Cap`).
type Dir-Cap = UserData

;;; Staging directory result returned by `mktemp-dir`.
record Mktemp-Dir = {
    path :: String,
    dir :: Dir-Cap,
}

;;; Jailed `Dir-Cap` path argument record.
record Dir-Path = {
    dir :: Dir-Cap,
    path :: String,
}

;;; Options record for `dir-write-bytes-opts` and `dir-write-file-opts`
;;; (construct selectively via `Write-Opts { mode = Some 0o644, .. }` or
;;; `Write-Opts { ..default-write-opts, mode = Some 0o644, sync = true }`;
;;; `mode = None` defaults to `0o600`, `mode = Some m` accepts `0..=0o777` with
;;; setuid/setgid/sticky bits forbidden; `sync = true` calls `fsync` on the temp
;;; file and parent directory across atomic `rename`).
record Write-Opts = {
    mode :: Option[Int] = None,
    sync :: Bool = false,
}

;;; Payload for `Dir-Write-Req`, supporting both plain `Bytes` (`Write-Bytes`)
;;; and zeroize-on-drop `Secret-Bytes` (`Write-Secret`).
type Dir-Write-Data =
    | Write-Bytes Bytes
    | Write-Secret Secret-Bytes

;;; Jailed `Dir-Cap` atomic byte-write request record.
record Dir-Write-Req = {
    dir :: Dir-Cap,
    path :: String,
    data :: Dir-Write-Data,
    mode :: Option[Int],
}

;;; Jailed `Dir-Cap` mode-bearing directory/chmod request record.
record Dir-Mode-Req = {
    dir :: Dir-Cap,
    path :: String,
    mode :: Int,
}

;;; Jailed `Dir-Cap` symlink creation request record.
record Dir-Symlink-Req = {
    dir :: Dir-Cap,
    target :: String,
    link-path :: String,
}

;;; Jailed `Dir-Cap` atomic rename request record.
record Dir-Rename-Req = {
    dir :: Dir-Cap,
    from :: String,
    to :: String,
}

;;; Options record for `exec-proc-batch-opts`
;;; (construct selectively via `Batch-Opts { fail-fast = true, .. }` or
;;; `Batch-Opts { ..default-batch-opts, fail-fast = true }`).
record Batch-Opts = {
    max-concurrency :: Int = 4,
    fail-fast :: Bool = false,
}

;;; Single entry returned by `dir-walk-entries`, pairing a relative POSIX path
;;; with its symlink-safe `Fs-Stat` metadata captured during traversal.
record Dir-Walk-Entry = {
    path :: String,
    stat :: Fs-Stat,
}

effect Exec-Proc
effect Exec-Proc-Batch
effect Exec-Proc-Batch-Opts
effect Exec-Shell
effect Exec
effect Exec-Interactive
effect Read-Env
effect Read-All-Env
effect Clock-Now
effect Clock-Monotonic
effect Clock-Sleep
effect Os-Args
effect Os-Pid
effect Os-Cwd
effect Os-Which
effect Read-File
effect Read-Bytes
effect Fs-Lstat
effect Csprng-Bytes
effect Os-Uid
effect Os-Umask
effect Fs-Mktemp-Dir
effect Dir-Lookup
effect Dir-Caps
effect Dir-Read-File
effect Dir-Read-Bytes
effect Dir-Write-Bytes
effect Dir-Write-Bytes-Sync
effect Dir-Lstat
effect Dir-List
effect Dir-Mkdir
effect Dir-Mkdir-All
effect Dir-Chmod
effect Dir-Remove
effect Dir-Remove-All
effect Dir-Path-Query
effect Dir-Symlink
effect Dir-Readlink
effect Dir-Rename
effect Dir-Open-Sub
effect Dir-Downgrade-Ro
effect Dir-Stat
effect Dir-Walk-Entries
effect Dir-Sha256-Hex
effect Dir-Sha256-Bytes
effect Dir-Remove-Temp

std = module do
    @pub { os }
    os = module do
        @pub {
            cmd, cmd-in,
            default-proc, default-interactive-proc, default-batch-opts,
            exec-proc, exec-proc-batch, exec-proc-batch-opts, exec-shell, exec, exec-interactive,
            env, env-all, clock-now, clock-monotonic, sleep-ms, format-utc-iso8601,
            args, pid, cwd, which,
            read-file, read-bytes, lstat, csprng-bytes, uid, umask, mktemp-dir, with-temp-dir,
            dir-cap, dir-caps, dir-open-sub, dir-downgrade-ro,
            dir-path, dir-read-file, dir-read-bytes,
            dir-sha256-hex, dir-sha256-bytes,
            default-write-opts, default-secret-write-opts,
            dir-write-bytes, dir-write-bytes-opts,
            dir-write-file, dir-write-file-opts,
            dir-write-secret, dir-write-secret-opts,
            dir-lstat, dir-stat, dir-list, dir-walk, dir-walk-entries,
            dir-mkdir, dir-mkdir-all,
            dir-chmod, dir-remove, dir-remove-all, dir-remove-temp,
            dir-symlink, dir-readlink, dir-rename,
        }

        ;;; Internal hygienic helper converting a single `cmd` argv element via `To-String`.
        __cmd-arg :: To-String[a] => a -> String
        __cmd-arg = x -> to-string x

        ;;; Internal hygienic helper converting a dynamic `cmd` argv list via `To-String`.
        __cmd-args :: To-String[a] => List[a] -> List[String]
        __cmd-args = xs -> map to-string xs

        ;;; Internal hygienic helper executing `cmd` via `Exec-Proc` with zero `/bin/sh -c`.
        __cmd-run :: List[String] -> Result[Proc-Output, Proc-Error] can Exec-Proc
        __cmd-run = argv -> Exec-Proc (Proc-Req {
            argv = argv,
            cwd = None,
            stdin = Stdin-Bytes (bytes-empty ()),
            env = None,
            timeout-ms = None,
        })

        ;;; Internal hygienic helper executing `cmd-in` via `Exec-Proc` with explicit `cwd`.
        __cmd-run-in :: To-String[d] => d -> List[String] -> Result[Proc-Output, Proc-Error] can Exec-Proc
        __cmd-run-in = dir argv -> Exec-Proc (Proc-Req {
            argv = argv,
            cwd = Some (Cwd-Path (to-string dir)),
            stdin = Stdin-Bytes (bytes-empty ()),
            env = None,
            timeout-ms = None,
        })

        ;;; Hygienic shell-free subprocess macro (`cmd ["rg", "-n", pat]`).
        ;;; Converts each element of a literal `[...]` argv list via static
        ;;; `To-String` (preserving `..spread` lists) or maps `to-string` over
        ;;; a dynamic list expression, dispatching via `Exec-Proc` with zero
        ;;; `/bin/sh -c` shell interpretation.
        macro cmd = [..args] -> do
            split-commas = toks cur acc -> match toks do
                | [] -> Ok (if cur == [] do acc else [..acc, cur] end)
                | [t, ..more] -> match t.item do
                    | Op "," -> if cur == [] do
                        Err "Unexpected empty element before `,` in `cmd [...]`"
                    else
                        split-commas more [] [..acc, cur]
                    end
                    | _ -> split-commas more [..cur, t] acc
                end
            end
            wrap-slice = slice -> match slice do
                | [head, ..tail] -> match head.item do
                    | Op ".." -> if tail == [] do
                        Err "Expected a list expression after `..` in `cmd [...]`"
                    else
                        Ok [head, Form [Iden "__cmd-args", Form tail]]
                    end
                    | _ -> Ok [Iden "__cmd-arg", Form slice]
                end
                | [] -> Ok []
            end
            join-slices = slices acc -> match slices do
                | [] -> Ok acc
                | [s] -> match wrap-slice s do
                    | Ok w -> Ok (acc ++ w)
                    | Err msg -> Err msg
                end
                | [s, ..more] -> match wrap-slice s do
                    | Ok w -> join-slices more (acc ++ w ++ [Op ","])
                    | Err msg -> Err msg
                end
            end
            match args do
                | [] -> Err "`cmd` expects an argv list argument (e.g. `cmd [\"echo\", \"hi\"]`)"
                | [argv] -> match argv.item do
                    | List items -> match split-commas items [] [] do
                        | Err msg -> Err msg
                        | Ok slices -> match join-slices slices [] do
                            | Err msg -> Err msg
                            | Ok built -> do
                                argv-tree = List built
                                Ok (quote (__cmd-run $argv-tree))
                            end
                        end
                    end
                    | _ -> do
                        argv-tree = Form [Iden "__cmd-args", Form [argv]]
                        Ok (quote (__cmd-run $argv-tree))
                    end
                end
                | _ -> do
                    argv-tree = Form [Iden "__cmd-args", Form args]
                    Ok (quote (__cmd-run $argv-tree))
                end
            end
        end

        ;;; Hygienic shell-free subprocess macro with explicit working directory
        ;;; (`cmd-in "/tmp" ["ls", "-la"]`), dispatching directly via `Exec-Proc`.
        macro cmd-in = [..args] -> do
            split-last = xs acc -> match xs do
                | [] -> None
                | [last] -> Some (acc, last)
                | [x, ..more] -> split-last more [..acc, x]
            end
            split-commas = toks cur acc -> match toks do
                | [] -> Ok (if cur == [] do acc else [..acc, cur] end)
                | [t, ..more] -> match t.item do
                    | Op "," -> if cur == [] do
                        Err "Unexpected empty element before `,` in `cmd-in [...]`"
                    else
                        split-commas more [] [..acc, cur]
                    end
                    | _ -> split-commas more [..cur, t] acc
                end
            end
            wrap-slice = slice -> match slice do
                | [head, ..tail] -> match head.item do
                    | Op ".." -> if tail == [] do
                        Err "Expected a list expression after `..` in `cmd-in [...]`"
                    else
                        Ok [head, Form [Iden "__cmd-args", Form tail]]
                    end
                    | _ -> Ok [Iden "__cmd-arg", Form slice]
                end
                | [] -> Ok []
            end
            join-slices = slices acc -> match slices do
                | [] -> Ok acc
                | [s] -> match wrap-slice s do
                    | Ok w -> Ok (acc ++ w)
                    | Err msg -> Err msg
                end
                | [s, ..more] -> match wrap-slice s do
                    | Ok w -> join-slices more (acc ++ w ++ [Op ","])
                    | Err msg -> Err msg
                end
            end
            match split-last args [] do
                | None -> Err "`cmd-in` expects a directory and an argv list (e.g. `cmd-in \"/tmp\" [\"ls\"]`)"
                | Some (dir-toks, argv) -> if dir-toks == [] do
                    Err "`cmd-in` expects a directory and an argv list (e.g. `cmd-in \"/tmp\" [\"ls\"]`)"
                else
                    dir-expr = Form dir-toks
                    match argv.item do
                        | List items -> match split-commas items [] [] do
                            | Err msg -> Err msg
                            | Ok slices -> match join-slices slices [] do
                                | Err msg -> Err msg
                                | Ok built -> do
                                    argv-tree = List built
                                    Ok (quote (__cmd-run-in $dir-expr $argv-tree))
                                end
                            end
                        end
                        | _ -> do
                            argv-tree = Form [Iden "__cmd-args", Form [argv]]
                            Ok (quote (__cmd-run-in $dir-expr $argv-tree))
                        end
                    end
                end
            end
        end

        ;;; Default shell-free subprocess request record (override selectively
        ;;; via `Proc-Req { ..default-proc, argv = ["rg", pat] }`).
        default-proc :: Proc-Req
        default-proc = Proc-Req {
            argv = [],
            cwd = None,
            stdin = Stdin-Bytes (bytes-empty ()),
            env = None,
            timeout-ms = None,
        }

        ;;; Default interactive stdio-inheriting subprocess request record.
        default-interactive-proc :: Interactive-Proc-Req
        default-interactive-proc = Interactive-Proc-Req {
            argv = [],
            cwd = None,
            env = None,
        }

        ;;; Default subprocess batch options (`max-concurrency = 4`,
        ;;; `fail-fast = false`; override selectively via
        ;;; `Batch-Opts { ..default-batch-opts, fail-fast = true }`).
        default-batch-opts :: Batch-Opts
        default-batch-opts = Batch-Opts {
            max-concurrency = 4,
            fail-fast = false,
        }

        ;;; Runs a shell-free subprocess directly via `argv` (zero `/bin/sh -c`),
        ;;; with optional `cwd`, raw binary `stdin`, clean `env_clear()` by
        ;;; default, and optional per-call `timeout-ms`. Non-zero exit codes
        ;;; return `Ok Proc-Output` with captured `stdout`, `stderr`, `exit-code`,
        ;;; and optional Unix termination `signal`.
        exec-proc :: Proc-Req -> Result[Proc-Output, Proc-Error] can Exec-Proc
        exec-proc = req -> Exec-Proc req

        ;;; Runs a batch of shell-free subprocesses concurrently using at most
        ;;; `max-par` worker threads (clamped to the host parallel thread cap),
        ;;; enforcing the same allowlist, cwd, env, timeout, and output budgets
        ;;; as `exec-proc` while preserving exact input order.
        exec-proc-batch :: Int -> List[Proc-Req] -> List[Result[Proc-Output, Proc-Error]] can Exec-Proc-Batch
        exec-proc-batch = max-par reqs -> Exec-Proc-Batch (max-par, reqs)

        ;;; Runs a batch of shell-free subprocesses concurrently honoring
        ;;; `Batch-Opts` (`max-concurrency` clamped to the host parallel thread
        ;;; cap, and optional `fail-fast` cancelling in-flight and queued
        ;;; requests on the first error, non-zero exit code, or signal while
        ;;; preserving 1-to-1 input order).
        exec-proc-batch-opts :: Batch-Opts -> List[Proc-Req] -> List[Result[Proc-Output, Proc-Error]] can Exec-Proc-Batch-Opts
        exec-proc-batch-opts = opts reqs -> Exec-Proc-Batch-Opts (opts, reqs)

        ;;; Runs a command via the host's explicit `Exec-Shell` handler (denied by default).
        exec-shell :: String -> String can Exec-Shell
        exec-shell = shell-cmd -> Exec-Shell shell-cmd

        ;;; Runs an argv vector via the host's explicit `Exec` handler (denied by default).
        exec :: List[String] -> String can Exec
        exec = argv -> Exec argv

        ;;; Runs an allowlisted shell-free subprocess inheriting stdin/stdout/stderr
        ;;; (for interactive tools such as `$EDITOR`), returning `Ok exit-code`.
        exec-interactive :: Interactive-Proc-Req -> Result[Int, Proc-Error] can Exec-Interactive
        exec-interactive = req -> Exec-Interactive req

        ;;; Reads an allowlisted environment variable via `Read-Env`.
        env :: String -> Option[String] can Read-Env
        env = key -> Read-Env key

        ;;; Returns the host's allowlisted environment variable map via `Read-All-Env`.
        env-all :: () -> Map[String, String] can Read-All-Env
        env-all = () -> Read-All-Env ()

        ;;; Queries Unix epoch wall-clock time in milliseconds via `Clock-Now`.
        clock-now :: () -> Int can Clock-Now
        clock-now = () -> Clock-Now ()

        ;;; Queries monotonic elapsed milliseconds via `Clock-Monotonic`.
        clock-monotonic :: () -> Int can Clock-Monotonic
        clock-monotonic = () -> Clock-Monotonic ()

        ;;; Sleeps for `ms` milliseconds via capability-gated `Clock-Sleep`.
        sleep-ms :: Int -> () can Clock-Sleep
        sleep-ms = ms -> Clock-Sleep ms

        ;; Pure Howard Hinnant civil-from-days UTC ISO-8601 formatter (zero `mut`).
        pad2 = n -> if n < 10 do "0${n}" else to-string n end
        pad3 = n -> cond do
            | n < 10 -> "00${n}"
            | n < 100 -> "0${n}"
            | else -> to-string n
        end
        pad4 = n -> cond do
            | n < 10 -> "000${n}"
            | n < 100 -> "00${n}"
            | n < 1000 -> "0${n}"
            | else -> to-string n
        end

        ;;; Formats Unix epoch milliseconds `epoch-ms` as a UTC RFC 3339 / ISO-8601
        ;;; timestamp (`"YYYY-MM-DDTHH:MM:SS.sssZ"`), purely with zero `mut`.
        format-utc-iso8601 :: Int -> String
        format-utc-iso8601 = epoch-ms -> do
            floor-div = a b -> if a >= 0 do a / b else -(((-a) + b - 1) / b) end
            ms-day = 86400000
            days = floor-div epoch-ms ms-day
            rem-ms = epoch-ms - (days * ms-day)
            ms = rem-ms mod 1000
            rem-sec = rem-ms / 1000
            sec = rem-sec mod 60
            rem-min = rem-sec / 60
            min = rem-min mod 60
            hour = rem-min / 60
            z = days + 719468
            era = floor-div z 146097
            doe = z - (era * 146097)
            yoe = (doe - (doe / 1460) + (doe / 36524) - (doe / 146096)) / 365
            y0 = yoe + (era * 400)
            doy = doe - ((365 * yoe) + (yoe / 4) - (yoe / 100))
            mp = ((5 * doy) + 2) / 153
            day = doy - (((153 * mp) + 2) / 5) + 1
            month = if mp < 10 do mp + 3 else mp - 9 end
            year = if month <= 2 do y0 + 1 else y0 end
            str-concat [pad4 year, "-", pad2 month, "-", pad2 day, "T", pad2 hour, ":", pad2 min, ":", pad2 sec, ".", pad3 ms, "Z"]
        end

        ;;; Returns the script argument vector forwarded after `--` via `Os-Args`.
        args :: () -> List[String] can Os-Args
        args = () -> Os-Args ()

        ;;; Queries the current OS process ID (`Os-Pid`).
        pid :: () -> Int can Os-Pid
        pid = () -> Os-Pid ()

        ;;; Queries the current working directory (`Os-Cwd`).
        cwd :: () -> Result[String, String] can Os-Cwd
        cwd = () -> Os-Cwd ()

        ;;; Resolves an executable name against `PATH` (`Os-Which`).
        which :: String -> Option[String] can Os-Which
        which = program -> Os-Which program

        ;;; Reads a UTF-8 file relative to the host's jailed `with_read_root`
        ;;; directory, rejecting symlinks, FIFOs, and path escapes.
        read-file :: String -> Result[String, String] can Read-File
        read-file = path -> Read-File path

        ;;; Reads raw non-UTF-8 bytes relative to the host's jailed
        ;;; `with_read_root` directory, rejecting symlinks, FIFOs, and escapes.
        read-bytes :: String -> Result[Bytes, String] can Read-Bytes
        read-bytes = path -> Read-Bytes path

        ;;; Performs symlink-safe `lstat` relative to the host's jailed
        ;;; `with_read_root` directory without following the final component.
        lstat :: String -> Result[Fs-Stat, String] can Fs-Lstat
        lstat = path -> Fs-Lstat path

        ;;; Reads `count` cryptographically secure random bytes from the OS
        ;;; CSPRNG (`/dev/urandom`, capped at 64 KiB per call).
        csprng-bytes :: Int -> Result[Bytes, String] can Csprng-Bytes
        csprng-bytes = count -> Csprng-Bytes count

        ;;; Queries real, effective, optional saved-set, and Linux-only filesystem
        ;;; process user IDs (`uid`, `euid`, `svuid`, `fsuid`; `fsuid` is `Some` on
        ;;; Linux and `None` on non-Linux Unix such as BSD/macOS).
        uid :: () -> Result[Os-Uid-Info, String] can Os-Uid
        uid = () -> Os-Uid ()

        ;;; Queries current process octal `umask` bits without mutating state.
        umask :: () -> Result[Int, String] can Os-Umask
        umask = () -> Os-Umask ()

        ;;; Atomically creates a `0o700` staging directory under the host's
        ;;; configured mktemp base directory, returning `Mktemp-Dir { path, dir }`.
        mktemp-dir :: String -> Result[Mktemp-Dir, String] can Fs-Mktemp-Dir
        mktemp-dir = prefix -> Fs-Mktemp-Dir prefix

        ;;; Looks up a named jailed directory capability registered on the host
        ;;; (via `--ro-dir NAME=PATH`, `--rw-dir NAME=PATH`, `Host::with_ro_dir`,
        ;;; or `Host::with_rw_dir`), or mocked locally via `on-effect`.
        dir-cap :: String -> Result[Dir-Cap, String] can Dir-Lookup
        dir-cap = name -> Dir-Lookup name

        ;;; Lists the sorted names of all jailed directory capabilities
        ;;; registered on the host.
        dir-caps :: () -> List[String] can Dir-Caps
        dir-caps = () -> Dir-Caps ()

        ;;; Returns the canonical root path string of a jailed `Dir-Cap` handle.
        dir-path :: Dir-Cap -> Result[String, String] can Dir-Path-Query
        dir-path = dir -> Dir-Path-Query dir

        ;;; Reads a UTF-8 file inside a jailed `Dir-Cap` handle.
        dir-read-file :: Dir-Cap -> String -> Result[String, String] can Dir-Read-File
        dir-read-file = dir path -> Dir-Read-File (Dir-Path { dir = dir, path = path })

        ;;; Reads raw non-UTF-8 bytes inside a jailed `Dir-Cap` handle.
        dir-read-bytes :: Dir-Cap -> String -> Result[Bytes, String] can Dir-Read-Bytes
        dir-read-bytes = dir path -> Dir-Read-Bytes (Dir-Path { dir = dir, path = path })

        ;;; Default atomic write options (`0o600` mode, `sync = false`; override
        ;;; selectively via `Write-Opts { ..default-write-opts, mode = Some 0o644 }`).
        default-write-opts :: Write-Opts
        default-write-opts = Write-Opts {
            mode = None,
            sync = false,
        }

        ;;; Default atomic secret write options (`0o600` mode, `sync = true`;
        ;;; override selectively via
        ;;; `Write-Opts { ..default-secret-write-opts, mode = Some 0o400 }`).
        default-secret-write-opts :: Write-Opts
        default-secret-write-opts = Write-Opts {
            mode = Some 0o600,
            sync = true,
        }

        ;;; Atomically writes raw bytes inside a writable jailed `Dir-Cap`
        ;;; handle with default `0o600` mode (`O_NOFOLLOW | O_NONBLOCK`,
        ;;; sibling temp file + fd-level `fchmod` + `rename`).
        dir-write-bytes :: Dir-Cap -> String -> Bytes -> Result[(), String] can Dir-Write-Bytes
        dir-write-bytes = dir path data ->
            Dir-Write-Bytes (Dir-Write-Req { dir = dir, path = path, data = Write-Bytes data, mode = None })

        ;;; Atomically writes raw bytes inside a writable jailed `Dir-Cap`
        ;;; handle honoring `Write-Opts` (`mode = None` defaults to `0o600`,
        ;;; `mode = Some m` applies an explicit POSIX mode in `0..=0o777` such as
        ;;; `0o644` or `0o755` with setuid/setgid/sticky bits forbidden;
        ;;; `sync = true` dispatches `Dir-Write-Bytes-Sync` with `fsync` on the
        ;;; temporary file and parent directory before returning).
        dir-write-bytes-opts :: Write-Opts -> Dir-Cap -> String -> Bytes -> Result[(), String] can (Dir-Write-Bytes, Dir-Write-Bytes-Sync)
        dir-write-bytes-opts = opts dir path data -> do
            req = Dir-Write-Req { dir = dir, path = path, data = Write-Bytes data, mode = opts.mode }
            if opts.sync do
                Dir-Write-Bytes-Sync req
            else
                Dir-Write-Bytes req
            end
        end

        ;;; Atomically writes a UTF-8 string file inside a writable jailed `Dir-Cap`
        ;;; handle with default `0o600` mode.
        dir-write-file :: Dir-Cap -> String -> String -> Result[(), String] can Dir-Write-Bytes
        dir-write-file = dir path text ->
            Dir-Write-Bytes (Dir-Write-Req { dir = dir, path = path, data = Write-Bytes (bytes-from-str text), mode = None })

        ;;; Atomically writes a UTF-8 string file inside a writable jailed `Dir-Cap`
        ;;; handle honoring `Write-Opts` (`mode = Some 0o644` / `0o755` in `0..=0o777`,
        ;;; `sync = true` for `Dir-Write-Bytes-Sync` `fsync` durability).
        dir-write-file-opts :: Write-Opts -> Dir-Cap -> String -> String -> Result[(), String] can (Dir-Write-Bytes, Dir-Write-Bytes-Sync)
        dir-write-file-opts = opts dir path text ->
            dir-write-bytes-opts opts dir path (bytes-from-str text)

        ;;; Atomically writes zeroize-on-drop `Secret-Bytes` inside a writable
        ;;; jailed `Dir-Cap` handle with strict `0o600` mode and `fsync`
        ;;; durability via `Dir-Write-Bytes-Sync`.
        dir-write-secret :: Dir-Cap -> String -> Secret-Bytes -> Result[(), String] can Dir-Write-Bytes-Sync
        dir-write-secret = dir path secret ->
            Dir-Write-Bytes-Sync (Dir-Write-Req {
                dir = dir,
                path = path,
                data = Write-Secret secret,
                mode = Some 0o600,
            })

        ;;; Atomically writes zeroize-on-drop `Secret-Bytes` inside a writable
        ;;; jailed `Dir-Cap` handle honoring `Write-Opts` (`mode = None`
        ;;; defaults to `0o600`; any explicit `mode = Some m` must stay within
        ;;; `0..=0o700` with zero group/world bits; `sync = true` dispatches
        ;;; `Dir-Write-Bytes-Sync` with `fsync` durability).
        dir-write-secret-opts :: Write-Opts -> Dir-Cap -> String -> Secret-Bytes -> Result[(), String] can (Dir-Write-Bytes, Dir-Write-Bytes-Sync)
        dir-write-secret-opts = opts dir path secret -> do
            mode-check = match opts.mode do
                | None -> Ok (Some 0o600)
                | Some m -> if m < 0 or m > 0o777 or bit-and m 0o077 != 0 do
                    Err "Permission denied: secret file write forbids group/world or out-of-range mode bits"
                else
                    Ok (Some m)
                end
            end
            match mode-check do
                | Err msg -> Err msg
                | Ok eff-mode -> do
                    req = Dir-Write-Req {
                        dir = dir,
                        path = path,
                        data = Write-Secret secret,
                        mode = eff-mode,
                    }
                    if opts.sync do
                        Dir-Write-Bytes-Sync req
                    else
                        Dir-Write-Bytes req
                    end
                end
            end
        end

        ;;; Performs symlink-safe `lstat` on an entry inside a jailed `Dir-Cap`.
        dir-lstat :: Dir-Cap -> String -> Result[Fs-Stat, String] can Dir-Lstat
        dir-lstat = dir path -> Dir-Lstat (Dir-Path { dir = dir, path = path })

        ;;; Lists deterministically sorted entry names inside a jailed `Dir-Cap`.
        dir-list :: Dir-Cap -> String -> Result[List[String], String] can Dir-List
        dir-list = dir path -> Dir-List (Dir-Path { dir = dir, path = path })

        ;;; Creates a directory inside a writable jailed `Dir-Cap` with an
        ;;; atomic POSIX mode in `0..=0o777`.
        dir-mkdir :: Int -> Dir-Cap -> String -> Result[(), String] can Dir-Mkdir
        dir-mkdir = mode dir path -> Dir-Mkdir (Dir-Mode-Req { dir = dir, path = path, mode = mode })

        ;;; Recursively creates directories inside a writable jailed `Dir-Cap`
        ;;; with an atomic POSIX mode in `0..=0o777`.
        dir-mkdir-all :: Int -> Dir-Cap -> String -> Result[(), String] can Dir-Mkdir-All
        dir-mkdir-all = mode dir path -> Dir-Mkdir-All (Dir-Mode-Req { dir = dir, path = path, mode = mode })

        ;;; Applies a POSIX mode (`0..=0o777`) via fd-level `fchmod` to a
        ;;; non-symlink file or directory inside a writable jailed `Dir-Cap`.
        dir-chmod :: Int -> Dir-Cap -> String -> Result[(), String] can Dir-Chmod
        dir-chmod = mode dir path -> Dir-Chmod (Dir-Mode-Req { dir = dir, path = path, mode = mode })

        ;;; Removes a single file, symlink, or empty directory inside a writable
        ;;; jailed `Dir-Cap` (non-recursive; never removes capability root).
        dir-remove :: Dir-Cap -> String -> Result[(), String] can Dir-Remove
        dir-remove = dir path -> Dir-Remove (Dir-Path { dir = dir, path = path })

        ;;; Recursively removes a non-root file, symlink, or directory tree inside
        ;;; a writable jailed `Dir-Cap` without following symlinks.
        dir-remove-all :: Dir-Cap -> String -> Result[(), String] can Dir-Remove-All
        dir-remove-all = dir path -> Dir-Remove-All (Dir-Path { dir = dir, path = path })

        ;;; Recursively removes a temporary directory created via `mktemp-dir`,
        ;;; revoking its `Dir-Cap` handle and releasing its per-host quota slot.
        ;;; Fails closed on non-temp or attenuated directory capabilities.
        dir-remove-temp :: Dir-Cap -> Result[(), String] can Dir-Remove-Temp
        dir-remove-temp = dir -> Dir-Remove-Temp dir

        ;;; Creates a `0o700` staging directory via `mktemp-dir`, passes
        ;;; `Mktemp-Dir { path, dir }` to `f`, and unconditionally removes the
        ;;; directory and revokes its `Dir-Cap` via `defer` on return or unwind.
        with-temp-dir :: String -> (Mktemp-Dir -> a can e) -> Result[a, String] can (Fs-Mktemp-Dir, Dir-Remove-Temp, ..e)
        with-temp-dir = prefix f -> match mktemp-dir prefix do
            | Err msg -> Err msg
            | Ok tmp -> do
                defer do _ = dir-remove-temp tmp.dir end
                Ok (f tmp)
            end
        end

        ;;; Creates a symbolic link at `link-path` pointing to `target` inside a
        ;;; writable jailed `Dir-Cap`.
        dir-symlink :: Dir-Cap -> String -> String -> Result[(), String] can Dir-Symlink
        dir-symlink = dir target link-path ->
            Dir-Symlink (Dir-Symlink-Req { dir = dir, target = target, link-path = link-path })

        ;;; Reads the raw target string of a symbolic link inside a jailed `Dir-Cap`.
        dir-readlink :: Dir-Cap -> String -> Result[String, String] can Dir-Readlink
        dir-readlink = dir path -> Dir-Readlink (Dir-Path { dir = dir, path = path })

        ;;; Atomically renames `from` to `to` within the same writable jailed `Dir-Cap`.
        dir-rename :: Dir-Cap -> String -> String -> Result[(), String] can Dir-Rename
        dir-rename = dir from to -> Dir-Rename (Dir-Rename-Req { dir = dir, from = from, to = to })

        ;;; Opens an attenuated jailed `Dir-Cap` scoped strictly to an existing
        ;;; real subdirectory `path` inside `dir`, inheriting read/write mode
        ;;; and byte limits while rejecting symlinks and path escapes.
        dir-open-sub :: Dir-Cap -> String -> Result[Dir-Cap, String] can Dir-Open-Sub
        dir-open-sub = dir path -> Dir-Open-Sub (Dir-Path { dir = dir, path = path })

        ;;; Attenuates a jailed `Dir-Cap` into a read-only `Dir-Cap` over the
        ;;; same pinned root directory (succeeding idempotently on read-only handles).
        dir-downgrade-ro :: Dir-Cap -> Result[Dir-Cap, String] can Dir-Downgrade-Ro
        dir-downgrade-ro = dir -> Dir-Downgrade-Ro dir

        ;;; Performs symlink-following `stat` on `path` strictly jailed inside
        ;;; `dir`, failing closed if any symlink resolves outside the capability root.
        dir-stat :: Dir-Cap -> String -> Result[Fs-Stat, String] can Dir-Stat
        dir-stat = dir path -> Dir-Stat (Dir-Path { dir = dir, path = path })

        ;;; Recursively walks a real directory `path` inside a jailed `Dir-Cap`
        ;;; without following symlinks (bounded to depth 64 and 16,384 entries),
        ;;; returning deterministically sorted `Dir-Walk-Entry` records pairing
        ;;; each relative POSIX path with its symlink-safe `Fs-Stat` metadata
        ;;; captured during traversal (zero extra stat syscalls).
        dir-walk-entries :: Dir-Cap -> String -> Result[List[Dir-Walk-Entry], String] can Dir-Walk-Entries
        dir-walk-entries = dir path -> Dir-Walk-Entries (Dir-Path { dir = dir, path = path })

        ;;; Recursively walks a real directory `path` inside a jailed `Dir-Cap`
        ;;; without following symlinks (bounded to depth 64 and 16,384 entries),
        ;;; returning deterministically sorted POSIX (`/`-separated) paths
        ;;; relative to the walked start directory (`""` or `"."` walks the
        ;;; capability root; e.g. `dir-walk cap "sub"` yields `"a.txt"`,
        ;;; `"nested/b.txt"`, while `dir-walk cap ""` yields `"sub/a.txt"`,
        ;;; `"sub/nested/b.txt"`). Delegates to `dir-walk-entries`
        ;;; (`can Dir-Walk-Entries`).
        dir-walk :: Dir-Cap -> String -> Result[List[String], String] can Dir-Walk-Entries
        dir-walk = dir path -> dir-walk-entries dir path |> map-ok (map .path)

        ;;; Computes the lowercase 64-character hexadecimal FIPS 180-4 SHA-256
        ;;; digest of a regular file inside a jailed `Dir-Cap` by streaming
        ;;; 64 KiB chunks without loading the file into VM heap memory
        ;;; (rejecting symlinks, FIFOs, devices, and path escapes).
        dir-sha256-hex :: Dir-Cap -> String -> Result[String, String] can Dir-Sha256-Hex
        dir-sha256-hex = dir path -> Dir-Sha256-Hex (Dir-Path { dir = dir, path = path })

        ;;; Computes the raw 32-byte FIPS 180-4 SHA-256 digest of a regular file
        ;;; inside a jailed `Dir-Cap` by streaming 64 KiB chunks without loading
        ;;; the file into VM heap memory (rejecting symlinks, FIFOs, devices,
        ;;; and path escapes).
        dir-sha256-bytes :: Dir-Cap -> String -> Result[Bytes, String] can Dir-Sha256-Bytes
        dir-sha256-bytes = dir path -> Dir-Sha256-Bytes (Dir-Path { dir = dir, path = path })
    end
end
