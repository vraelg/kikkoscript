;;;; Optional host-backed TCP networking module (`std.net`).
;;;;
;;;; Lazily loaded when a script references `std.net` or TCP request/response
;;;; types (`Tcp-Read`, `Tcp-Target`, `Tcp-Write-Req`, `Tcp-Read-Req`). All TCP
;;;; effects remain denied by default in `Host::new` and `Host::sandbox` unless
;;;; explicitly allowlisted via `Host::with_tcp_allowlist` or handled locally
;;;; with `on-effect`.

type Tcp-Read =
    | Tcp-Data String
    | Tcp-Eof
    | Tcp-Would-Block
    | Tcp-Err String

record Tcp-Target = {
    host :: String,
    port :: Int,
}

record Tcp-Write-Req = {
    handle :: UserData,
    data :: String,
}

record Tcp-Read-Req = {
    handle :: UserData,
    max-bytes :: Int,
}

std = mod do
    @pub { net }
    net = mod do
        @pub {
            Tcp-Open, Tcp-Write, Tcp-Try-Read, Tcp-Close,
            tcp-open, tcp-write, tcp-try-read, tcp-close,
        }

        effect Tcp-Open
        effect Tcp-Write
        effect Tcp-Try-Read
        effect Tcp-Close

        ;;; Opens a non-blocking TCP connection to `host` on `port`.
        tcp-open :: String -> Int -> Result[UserData, String] can Tcp-Open
        tcp-open = host port -> Tcp-Open (Tcp-Target { host = host, port = port })

        ;;; Writes UTF-8 `data` to an open TCP `conn`.
        tcp-write :: String -> UserData -> Result[Int, String] can Tcp-Write
        tcp-write = data conn -> Tcp-Write (Tcp-Write-Req { handle = conn, data = data })

        ;;; Performs a single non-blocking read of up to `max-bytes` from `conn`.
        tcp-try-read :: Int -> UserData -> Tcp-Read can Tcp-Try-Read
        tcp-try-read = max-bytes conn ->
            Tcp-Try-Read (Tcp-Read-Req { handle = conn, max-bytes = max-bytes })

        ;;; Closes an open TCP `conn`.
        tcp-close :: UserData -> () can Tcp-Close
        tcp-close = conn -> Tcp-Close conn
    end
end
