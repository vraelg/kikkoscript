; Example 2: Cooperative Multi-Endpoint TCP Health Checker CLI
;
; Demonstrates:
; - Zero-opcode structured concurrency (`std.concurrency.scope`, `fork`, `await`, `yield`)
; - Capability-gated non-blocking TCP sockets (`Tcp-Open`, `Tcp-Write`, `Tcp-Try-Read`, `Tcp-Close`)
; - Capability-gated monotonic latency timing (`Clock-Monotonic`)
; - Combining `std.concurrency` AND `std.json` seamlessly in one module

use std.concurrency.{ scope, fork, await, yield }
use std.json.{ stringify }

effect Tcp-Open
effect Tcp-Write
effect Tcp-Try-Read
effect Tcp-Close
effect Clock-Monotonic

record Health-Result = {
    name :: String,
    ok :: Bool,
    body :: String,
    elapsed-ms :: Int,
}

read-response = s sock acc attempts ->
    if attempts <= 0 then
        if str-len acc > 0 then acc else "timeout"
    else match Tcp-Try-Read (Tcp-Read-Req { handle = sock, max-bytes = 512 }) do
        | Tcp-Data chunk  -> do
            next = acc + chunk
            if str-contains "\n" next then next
            else read-response s sock next (attempts - 1)
        end
        | Tcp-Eof         -> acc
        | Tcp-Err msg     -> "err:" + msg
        | Tcp-Would-Block -> do
            yield s
            read-response s sock acc (attempts - 1)
        end
    end

probe-endpoint = s target -> do
    t0 = Clock-Monotonic ()
    match Tcp-Open (Tcp-Target { host = target.host, port = target.port }) do
        | Err msg -> Health-Result {
            name = target.name,
            ok = False,
            body = msg,
            elapsed-ms = Clock-Monotonic () - t0,
        }
        | Ok sock -> do
            defer do Tcp-Close sock end
            _ = Tcp-Write (Tcp-Write-Req { handle = sock, data = "PING ${target.name}\n" })
            body = read-response s sock "" 64
            Health-Result {
                name = target.name,
                ok = str-contains "PONG" body,
                body = str-trim body,
                elapsed-ms = Clock-Monotonic () - t0,
            }
        end
    end
end

run-health-checks = targets -> do
    results = scope (s -> do
        tasks = map (t -> fork s (-> probe-endpoint s t)) targets
        map (task -> await s task) tasks
    end)
    json-items = map (r -> Json-Obj {
        "name" (Json-Str r.name)
        "ok" (Json-Bool r.ok)
        "body" (Json-Str r.body)
        "elapsed_ms" (Json-Num (int-to-float r.elapsed-ms))
    }) results
    stringify (Json-Arr json-items)
end

run-health-checks
