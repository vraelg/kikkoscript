;;;; Optional host-backed OS, filesystem, CSPRNG, jailed `Dir-Cap`, and
;;;; shell-free subprocess module (`std.os`).
;;;;
;;;; Lazily loaded only when a script explicitly references `std.os`
;;;; (`use std.os.{ ... }` or `std.os.*`) or backtick `Exec-Proc` syntax. All
;;;; effects declared here remain sealed by default in `Host::new` and
;;;; `Host::sandbox` unless explicitly granted by the Rust `Host` or `kk run`
;;;; confinement flags, or mocked locally with `on-effect` for deterministic
;;;; testing.

record Proc-Req = {
    argv :: [String],
    cwd :: Option String,
    stdin :: Bytes,
    env :: Option (Map String String),
}

record Proc-Output = {
    stdout :: Bytes,
    stderr :: Bytes,
    exit-code :: Int,
}

type Proc-Error =
    | Proc-Denied String
    | Proc-Spawn-Failed String
    | Proc-Timeout String
    | Proc-Output-Limit String
    | Proc-Io-Error String

type Fs-Entry-Kind =
    | Fs-File
    | Fs-Dir
    | Fs-Symlink
    | Fs-Fifo
    | Fs-Socket
    | Fs-Char-Dev
    | Fs-Block-Dev
    | Fs-Other

record Fs-Stat = {
    kind :: Fs-Entry-Kind,
    mode :: Int,
    size :: Int,
}

record Os-Uid-Info = {
    uid :: Int,
    euid :: Int,
}

record Mktemp-Dir = {
    path :: String,
    dir :: UserData,
}

record Dir-Path = {
    dir :: UserData,
    path :: String,
}

record Dir-Write-Req = {
    dir :: UserData,
    path :: String,
    data :: Bytes,
    mode :: Option Int,
}

record Dir-Mode-Req = {
    dir :: UserData,
    path :: String,
    mode :: Int,
}

effect Exec-Proc
effect Exec-Shell
effect Exec
effect Read-File
effect Read-Bytes
effect Fs-Lstat
effect Csprng-Bytes
effect Os-Uid
effect Os-Umask
effect Fs-Mktemp-Dir
effect Dir-Read-File
effect Dir-Read-Bytes
effect Dir-Write-Bytes
effect Dir-Lstat
effect Dir-List
effect Dir-Mkdir
effect Dir-Chmod
effect Dir-Remove

std = mod do
    os = mod do
        ;;; Default shell-free subprocess request record (override selectively
        ;;; via `Proc-Req { ..default-proc, argv = ["rg", pat] }`).
        default-proc :: Proc-Req
        default-proc = Proc-Req {
            argv = [],
            cwd = None,
            stdin = bytes-empty (),
            env = None,
        }

        ;;; Runs a shell-free subprocess directly via `argv` (zero `/bin/sh -c`),
        ;;; with optional `cwd`, raw binary `stdin`, and clean `env_clear()` by
        ;;; default. Non-zero exit codes return `Ok Proc-Output` with captured
        ;;; `stdout`, `stderr`, and `exit-code`.
        exec-proc :: Proc-Req -> Result Proc-Output Proc-Error can Exec-Proc
        exec-proc = req -> Exec-Proc req

        ;;; Runs a command via the host's explicit `Exec-Shell` handler (denied by default).
        exec-shell :: String -> String can Exec-Shell
        exec-shell = cmd -> Exec-Shell cmd

        ;;; Runs an argv vector via the host's explicit `Exec` handler (denied by default).
        exec :: [String] -> String can Exec
        exec = argv -> Exec argv

        ;;; Reads a UTF-8 file relative to the host's jailed `with_read_root`
        ;;; directory, rejecting symlinks, FIFOs, and path escapes.
        read-file :: String -> Result String String can Read-File
        read-file = path -> Read-File path

        ;;; Reads raw non-UTF-8 bytes relative to the host's jailed
        ;;; `with_read_root` directory, rejecting symlinks, FIFOs, and escapes.
        read-bytes :: String -> Result Bytes String can Read-Bytes
        read-bytes = path -> Read-Bytes path

        ;;; Performs symlink-safe `lstat` relative to the host's jailed
        ;;; `with_read_root` directory without following the final component.
        lstat :: String -> Result Fs-Stat String can Fs-Lstat
        lstat = path -> Fs-Lstat path

        ;;; Reads `count` cryptographically secure random bytes from the OS
        ;;; CSPRNG (`/dev/urandom`, capped at 64 KiB per call).
        csprng-bytes :: Int -> Result Bytes String can Csprng-Bytes
        csprng-bytes = count -> Csprng-Bytes count

        ;;; Queries real and effective process user IDs (`uid`, `euid`).
        uid :: () -> Result Os-Uid-Info String can Os-Uid
        uid = () -> Os-Uid ()

        ;;; Queries current process octal `umask` bits without mutating state.
        umask :: () -> Result Int String can Os-Umask
        umask = () -> Os-Umask ()

        ;;; Atomically creates a `0o700` staging directory under the host's
        ;;; configured mktemp base directory, returning `Mktemp-Dir { path, dir }`.
        mktemp-dir :: String -> Result Mktemp-Dir String can Fs-Mktemp-Dir
        mktemp-dir = prefix -> Fs-Mktemp-Dir prefix

        ;;; Reads a UTF-8 file inside a jailed `Dir-Cap` handle.
        dir-read-file :: UserData -> String -> Result String String can Dir-Read-File
        dir-read-file = dir path -> Dir-Read-File (Dir-Path { dir = dir, path = path })

        ;;; Reads raw non-UTF-8 bytes inside a jailed `Dir-Cap` handle.
        dir-read-bytes :: UserData -> String -> Result Bytes String can Dir-Read-Bytes
        dir-read-bytes = dir path -> Dir-Read-Bytes (Dir-Path { dir = dir, path = path })

        ;;; Atomically writes raw bytes inside a writable jailed `Dir-Cap`
        ;;; handle with default `0o600` mode (`O_NOFOLLOW | O_NONBLOCK`,
        ;;; sibling temp file + fd-level `fchmod` + `rename`).
        dir-write-bytes :: UserData -> String -> Bytes -> Result () String can Dir-Write-Bytes
        dir-write-bytes = dir path data ->
            Dir-Write-Bytes (Dir-Write-Req { dir = dir, path = path, data = data, mode = None })

        ;;; Atomically writes raw bytes inside a writable jailed `Dir-Cap`
        ;;; handle with an explicit POSIX mode in `0..=0o777` (e.g. `420` for
        ;;; `0o644` or `493` for `0o755`; setuid/setgid/sticky bits forbidden).
        dir-write-bytes-mode :: Int -> UserData -> String -> Bytes -> Result () String can Dir-Write-Bytes
        dir-write-bytes-mode = mode dir path data ->
            Dir-Write-Bytes (Dir-Write-Req { dir = dir, path = path, data = data, mode = Some mode })

        ;;; Performs symlink-safe `lstat` on an entry inside a jailed `Dir-Cap`.
        dir-lstat :: UserData -> String -> Result Fs-Stat String can Dir-Lstat
        dir-lstat = dir path -> Dir-Lstat (Dir-Path { dir = dir, path = path })

        ;;; Lists deterministically sorted entry names inside a jailed `Dir-Cap`.
        dir-list :: UserData -> String -> Result [String] String can Dir-List
        dir-list = dir path -> Dir-List (Dir-Path { dir = dir, path = path })

        ;;; Creates a directory inside a writable jailed `Dir-Cap` with an
        ;;; atomic POSIX mode in `0..=0o777`.
        dir-mkdir :: Int -> UserData -> String -> Result () String can Dir-Mkdir
        dir-mkdir = mode dir path -> Dir-Mkdir (Dir-Mode-Req { dir = dir, path = path, mode = mode })

        ;;; Applies a POSIX mode (`0..=0o777`) via fd-level `fchmod` to a
        ;;; non-symlink file or directory inside a writable jailed `Dir-Cap`.
        dir-chmod :: Int -> UserData -> String -> Result () String can Dir-Chmod
        dir-chmod = mode dir path -> Dir-Chmod (Dir-Mode-Req { dir = dir, path = path, mode = mode })

        ;;; Removes a single file, symlink, or empty directory inside a writable
        ;;; jailed `Dir-Cap` (non-recursive; never removes capability root).
        dir-remove :: UserData -> String -> Result () String can Dir-Remove
        dir-remove = dir path -> Dir-Remove (Dir-Path { dir = dir, path = path })
    end
end
