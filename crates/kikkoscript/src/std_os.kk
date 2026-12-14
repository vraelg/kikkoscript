;;;; Optional host-backed OS, filesystem, CSPRNG, jailed `Dir-Cap`, and
;;;; shell-free subprocess module (`std.os`).
;;;;
;;;; Lazily loaded only when a script explicitly references `std.os`
;;;; (`use std.os.{ ... }` or `std.os.*`). All effects declared here remain
;;;; sealed by default in `Host::new` and `Host::sandbox` unless explicitly
;;;; granted by the Rust `Host` or `kk run` confinement flags, or mocked
;;;; locally with `on-effect` for deterministic testing.

type Proc-Output = {
    stdout: Bytes,
    stderr: Bytes,
    exit-code: Int,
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

type Fs-Stat = {
    kind: Fs-Entry-Kind,
    mode: Int,
    size: Int,
}

type Os-Uid-Info = {
    uid: Int,
    euid: Int,
}

effect Exec-Proc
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

std = mod {
    os = mod {
        ;;; Runs a shell-free subprocess directly via `argv` (zero `/bin/sh -c`),
        ;;; with optional `cwd`, raw binary `stdin`, and clean `env_clear()` by
        ;;; default. Non-zero exit codes return `Ok Proc-Output` with captured
        ;;; `stdout`, `stderr`, and `exit-code`.
        exec-proc: { argv: [String], cwd: Option String, stdin: Bytes, env: Option (Map String String) } -> Result Proc-Output Proc-Error can Exec-Proc = req ->
            Exec-Proc req

        ;;; Reads a UTF-8 file relative to the host's jailed `with_read_root`
        ;;; directory, rejecting symlinks, FIFOs, and path escapes.
        read-file: String -> Result String String can Read-File = path ->
            Read-File path

        ;;; Reads raw non-UTF-8 bytes relative to the host's jailed
        ;;; `with_read_root` directory, rejecting symlinks, FIFOs, and escapes.
        read-bytes: String -> Result Bytes String can Read-Bytes = path ->
            Read-Bytes path

        ;;; Performs symlink-safe `lstat` relative to the host's jailed
        ;;; `with_read_root` directory without following the final component.
        lstat: String -> Result Fs-Stat String can Fs-Lstat = path ->
            Fs-Lstat path

        ;;; Reads `count` cryptographically secure random bytes from the OS
        ;;; CSPRNG (`/dev/urandom`, capped at 64 KiB per call).
        csprng-bytes: Int -> Result Bytes String can Csprng-Bytes = count ->
            Csprng-Bytes count

        ;;; Queries real and effective process user IDs (`uid`, `euid`).
        uid: () -> Result Os-Uid-Info String can Os-Uid = () ->
            Os-Uid ()

        ;;; Queries current process octal `umask` bits without mutating state.
        umask: () -> Result Int String can Os-Umask = () ->
            Os-Umask ()

        ;;; Atomically creates a `0o700` staging directory under the host's
        ;;; configured mktemp base directory, returning `{ path, dir }`.
        mktemp-dir: String -> Result { path: String, dir: UserData } String can Fs-Mktemp-Dir = prefix ->
            Fs-Mktemp-Dir prefix

        ;;; Reads a UTF-8 file inside a jailed `Dir-Cap` handle.
        dir-read-file: UserData -> String -> Result String String can Dir-Read-File = dir path ->
            Dir-Read-File { dir: dir, path: path }

        ;;; Reads raw non-UTF-8 bytes inside a jailed `Dir-Cap` handle.
        dir-read-bytes: UserData -> String -> Result Bytes String can Dir-Read-Bytes = dir path ->
            Dir-Read-Bytes { dir: dir, path: path }

        ;;; Atomically writes raw bytes inside a writable jailed `Dir-Cap`
        ;;; handle with default `0o600` mode (`O_NOFOLLOW | O_NONBLOCK`,
        ;;; sibling temp file + fd-level `fchmod` + `rename`).
        dir-write-bytes: UserData -> String -> Bytes -> Result () String can Dir-Write-Bytes = dir path data ->
            Dir-Write-Bytes { dir: dir, path: path, data: data, mode: None }

        ;;; Atomically writes raw bytes inside a writable jailed `Dir-Cap`
        ;;; handle with an explicit POSIX mode in `0..=0o777` (e.g. `420` for
        ;;; `0o644` or `493` for `0o755`; setuid/setgid/sticky bits forbidden).
        dir-write-bytes-mode: Int -> UserData -> String -> Bytes -> Result () String can Dir-Write-Bytes = mode dir path data ->
            Dir-Write-Bytes { dir: dir, path: path, data: data, mode: Some mode }

        ;;; Performs symlink-safe `lstat` on an entry inside a jailed `Dir-Cap`.
        dir-lstat: UserData -> String -> Result Fs-Stat String can Dir-Lstat = dir path ->
            Dir-Lstat { dir: dir, path: path }

        ;;; Lists deterministically sorted entry names inside a jailed `Dir-Cap`.
        dir-list: UserData -> String -> Result [String] String can Dir-List = dir path ->
            Dir-List { dir: dir, path: path }

        ;;; Creates a directory inside a writable jailed `Dir-Cap` with an
        ;;; atomic POSIX mode in `0..=0o777`.
        dir-mkdir: Int -> UserData -> String -> Result () String can Dir-Mkdir = mode dir path ->
            Dir-Mkdir { dir: dir, path: path, mode: mode }

        ;;; Applies a POSIX mode (`0..=0o777`) via fd-level `fchmod` to a
        ;;; non-symlink file or directory inside a writable jailed `Dir-Cap`.
        dir-chmod: Int -> UserData -> String -> Result () String can Dir-Chmod = mode dir path ->
            Dir-Chmod { dir: dir, path: path, mode: mode }

        ;;; Removes a single file, symlink, or empty directory inside a writable
        ;;; jailed `Dir-Cap` (non-recursive; never removes capability root).
        dir-remove: UserData -> String -> Result () String can Dir-Remove = dir path ->
            Dir-Remove { dir: dir, path: path }
    }
}
