;;;; Optional host-backed TCP networking module (`std.net`).
;;;;
;;;; Lazily loaded when a script references `std.net`, TCP effects
;;;; (`Tcp-Open`, `Tcp-Write`, `Tcp-Try-Read`, `Tcp-Close`), or TCP
;;;; request/response types (`Tcp-Read`, `Tcp-Read-Str`, `Tcp-Target`,
;;;; `Tcp-Write-Req`, `Tcp-Read-Req`). All TCP effects remain denied by
;;;; default in `Host::new` and `Host::sandbox` unless explicitly allowlisted
;;;; via `Host::with_tcp_allowlist` or handled locally with `on-effect`.

;;; Non-blocking binary TCP read outcome returned by `Tcp-Try-Read` and `tcp-try-read`.
type Tcp-Read =
    | Tcp-Data Bytes
    | Tcp-Eof
    | Tcp-Would-Block
    | Tcp-Err String

;;; Non-blocking fail-closed UTF-8 TCP read outcome returned by `tcp-try-read-str`.
type Tcp-Read-Str =
    | Tcp-Str-Data String
    | Tcp-Str-Eof
    | Tcp-Str-Would-Block
    | Tcp-Str-Err String

record Tcp-Target = {
    host :: String,
    port :: Int,
}

;;; Payload for `Tcp-Write-Req`, supporting both plain `Bytes` (`Tcp-Bytes`)
;;; and zeroize-on-drop `Secret-Bytes` (`Tcp-Secret`).
type Tcp-Write-Data =
    | Tcp-Bytes Bytes
    | Tcp-Secret Secret-Bytes

record Tcp-Write-Req = {
    handle :: UserData,
    data :: Tcp-Write-Data,
}

record Tcp-Read-Req = {
    handle :: UserData,
    max-bytes :: Int,
}

std = module do
    @pub { net }
    net = module do
        @pub {
            Tcp-Open, Tcp-Write, Tcp-Try-Read, Tcp-Close,
            tcp-open, tcp-write, tcp-write-str, tcp-write-secret,
            tcp-try-read, tcp-try-read-str, tcp-close,
        }

        effect Tcp-Open
        effect Tcp-Write
        effect Tcp-Try-Read
        effect Tcp-Close

        ;;; Opens a non-blocking TCP connection to `host` on `port`.
        tcp-open :: String -> Int -> Result[UserData, String] can Tcp-Open
        tcp-open = host port -> Tcp-Open (Tcp-Target { host = host, port = port })

        ;;; Writes raw binary `data` bytes to an open TCP `conn`.
        tcp-write :: UserData -> Bytes -> Result[Int, String] can Tcp-Write
        tcp-write = conn data -> Tcp-Write (Tcp-Write-Req { handle = conn, data = Tcp-Bytes data })

        ;;; Encodes `text` as UTF-8 bytes and writes them to an open TCP `conn`.
        tcp-write-str :: UserData -> String -> Result[Int, String] can Tcp-Write
        tcp-write-str = conn text -> tcp-write conn (bytes-from-str text)

        ;;; Writes zeroize-on-drop `Secret-Bytes` directly to an open TCP `conn`
        ;;; without copying through plain `Bytes`.
        tcp-write-secret :: UserData -> Secret-Bytes -> Result[Int, String] can Tcp-Write
        tcp-write-secret = conn secret ->
            Tcp-Write (Tcp-Write-Req { handle = conn, data = Tcp-Secret secret })

        ;;; Performs a single non-blocking binary read of up to `max-bytes` from `conn`.
        tcp-try-read :: UserData -> Int -> Tcp-Read can Tcp-Try-Read
        tcp-try-read = conn max-bytes ->
            Tcp-Try-Read (Tcp-Read-Req { handle = conn, max-bytes = max-bytes })

        ;;; Performs a single non-blocking read of up to `max-bytes` from `conn`,
        ;;; decoding bytes as strict UTF-8 and failing closed with `Tcp-Str-Err`
        ;;; on invalid byte sequences (never substituting U+FFFD).
        tcp-try-read-str :: UserData -> Int -> Tcp-Read-Str can Tcp-Try-Read
        tcp-try-read-str = conn max-bytes -> match tcp-try-read conn max-bytes do
            | Tcp-Data bs -> match bytes-to-str bs do
                | Ok text -> Tcp-Str-Data text
                | Err msg -> Tcp-Str-Err msg
            end
            | Tcp-Eof -> Tcp-Str-Eof
            | Tcp-Would-Block -> Tcp-Str-Would-Block
            | Tcp-Err msg -> Tcp-Str-Err msg
        end

        ;;; Closes an open TCP `conn`.
        tcp-close :: UserData -> () can Tcp-Close
        tcp-close = conn -> Tcp-Close conn
    end
end
