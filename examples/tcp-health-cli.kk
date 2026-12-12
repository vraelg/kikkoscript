# Example 2: Cooperative Multi-Endpoint TCP Health Checker CLI
#
# Demonstrates:
# - Zero-opcode structured concurrency (`std.concurrency.scope`, `fork`, `await`, `yield`)
# - Capability-gated non-blocking TCP sockets (`Tcp-Open`, `Tcp-Write`, `Tcp-Try-Read`, `Tcp-Close`)
# - Capability-gated monotonic latency timing (`Clock-Monotonic`)
# - Combining `std.concurrency` AND `std.json` seamlessly in one module

use std.concurrency.{scope, fork, await, yield}
use std.json.{stringify}

effect Tcp-Open
effect Tcp-Write
effect Tcp-Try-Read
effect Tcp-Close
effect Clock-Monotonic

read-response = s sock acc attempts ->
    if attempts <= 0 then
        if str-len acc > 0 then acc else "timeout"
    else match Tcp-Try-Read { handle: sock, max-bytes: 512 } {
        | Tcp-Data chunk  -> {
            next = acc + chunk
            if str-contains "\n" next then next
            else read-response s sock next (attempts - 1)
        }
        | Tcp-Eof         -> acc
        | Tcp-Err msg     -> "err:" + msg
        | Tcp-Would-Block -> {
            yield s
            read-response s sock acc (attempts - 1)
        }
    }

probe-endpoint = s target -> {
    t0 = Clock-Monotonic ()
    match Tcp-Open { host: target.host, port: target.port } {
        | Err msg -> {
            name: target.name,
            ok: False,
            body: msg,
            elapsed-ms: Clock-Monotonic () - t0,
        }
        | Ok sock -> {
            defer { Tcp-Close sock }
            _ = Tcp-Write { handle: sock, data: "PING " + target.name + "\n" }
            body = read-response s sock "" 64
            {
                name: target.name,
                ok: str-contains "PONG" body,
                body: str-trim body,
                elapsed-ms: Clock-Monotonic () - t0,
            }
        }
    }
}

run-health-checks = targets -> {
    results = scope (s -> {
        tasks = map (t -> fork s (do { probe-endpoint s t })) targets
        map (task -> await s task) tasks
    })
    json-items = map (r -> Json-Obj (
        map-empty ()
            |> map-assoc "name" (Json-Str r.name)
            |> map-assoc "ok" (Json-Bool r.ok)
            |> map-assoc "body" (Json-Str r.body)
            |> map-assoc "elapsed_ms" (Json-Num (int-to-float r.elapsed-ms))
    )) results
    stringify (Json-Arr json-items)
}

run-health-checks
