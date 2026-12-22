; Consumer 2 (Wave 7): Real `std.term` Kikko Fleet Monitor TUI Utility
;
; Combines:
; - `std.concurrency` (`scope`, `fork`, `await`, `make-queue`, `try-recv`, `yield`)
;   for background telemetry producers pushing updates over a bounded channel.
; - `std.stream` (`collect`, `collect-queue`, `filtering`, `mapping`, `then-flow`,
;   `sink-both`, `to-sum`, `to-count`, `to-list`) + `trait Arith` for single-pass
;   exact `Rat` CPU and `Int` memory aggregation.
; - `std.term` (`with-tui`, `run-app`, `term-size`, `draw-box`, `render-list`,
;   `render-table`, `render-status-bar`, `render-progress`, `style-fg`,
;   `style-bold`, `clear-screen`, `with-mock-term`) with pure headless testing.

use std.concurrency.{ scope, fork, await, yield, make-queue, try-recv }
use std.stream.{
    collect, collect-queue, filtering, mapping, then-flow,
    sink-both, to-sum, to-count, to-list,
}
use std.term.{
    with-tui, with-mock-term, run-app, term-size,
    style-bold, style-fg, clear-screen,
    draw-box, render-list, render-table, render-status-bar, render-progress,
}

record Host-Telemetry = {
    name :: String,
    region :: String,
    healthy :: Bool,
    cpu-load :: Rat,
    mem-mib :: Int,
    latency-ms :: Int,
}

record Tui-Model = {
    cols :: Int,
    rows :: Int,
    no-color :: Bool,
    selected :: Int,
    filter-mode :: Keyword,
    hosts :: List[Host-Telemetry],
    ticks :: Int,
    ingested :: Int,
}

record Tui-Run-Summary = {
    final-selected :: Int,
    final-filter :: Keyword,
    host-count :: Int,
    healthy-count :: Int,
    total-cpu :: Rat,
    total-mem-mib :: Int,
    ticks :: Int,
    ingested :: Int,
    frame-count :: Int,
    last-frame :: String,
}

filter-label = mode -> match mode do
    | :filter/all -> "ALL"
    | :filter/degraded -> "DEGRADED"
    | :filter/healthy -> "HEALTHY"
    | _ -> "ALL"
end

next-filter = mode -> match mode do
    | :filter/all -> :filter/degraded
    | :filter/degraded -> :filter/healthy
    | _ -> :filter/all
end

visible-hosts = model -> match model.filter-mode do
    | :filter/degraded -> filter (h -> not h.healthy) model.hosts
    | :filter/healthy -> filter .healthy model.hosts
    | _ -> model.hosts
end

upsert-host = incoming hosts -> do
    exists = any (h -> h.name == incoming.name) hosts
    if exists do
        map (h -> if h.name == incoming.name do incoming else h end) hosts
    else
        [..hosts, incoming]
    end
end

drain-available = (queue, hosts, limit, acc-count) -> if limit <= 0 do
    (hosts, acc-count)
else
    match try-recv queue do
        | Some ev -> drain-available (queue, upsert-host ev hosts, limit - 1, acc-count + 1)
        | None -> (hosts, acc-count)
    end
end

render-dashboard = model -> do
    w = max 48 model.cols
    shown = visible-hosts model
    shown-len = count shown
    sel = if shown-len == 0 do 0 else clamp 0 (shown-len - 1) model.selected end

    ; Single-pass `std.stream` + `trait Arith` summary over all fleet hosts.
    (total-cpu, (total-mem, healthy-n)) = collect (
        sink-both (mapping .cpu-load to-sum) (sink-both (mapping .mem-mib to-sum) (filtering .healthy to-count))
    ) identity model.hosts
    total-n = count model.hosts

    header = render-status-bar model.no-color w "Kikko Fleet Monitor" "filter:${filter-label model.filter-mode}  ticks:${model.ticks}  events:${model.ingested}"
    health-bar = "Health " ~ render-progress 12 healthy-n (max 1 total-n) ~ " (${healthy-n}/${total-n})  CPU:${total-cpu}  MEM:${total-mem}MiB"

    list-items = if shown-len == 0 do
        ["(no hosts match filter)"]
    else
        map (h -> do
            badge = if h.healthy do "[OK]" else "[DEGRADED]" end
            "${badge} ${h.name} (${h.region}) ${h.latency-ms}ms"
        end) shown
    end
    list-lines = render-list model.no-color sel (w - 4) list-items
    list-box = draw-box w "Fleet Hosts" list-lines

    table-rows = map (h -> [
        h.name,
        h.region,
        if h.healthy do "up" else "degraded" end,
        to-string h.cpu-load,
        "${h.mem-mib}MiB",
    ]) shown
    table-lines = render-table ["Host", "Region", "State", "CPU", "Mem"] [14, 8, 8, 6, 8] table-rows
    table-box = draw-box w "Telemetry" table-lines

    footer = style-bold model.no-color (style-fg model.no-color :gray "j/k:move  f:filter  q:quit")
    clear-screen ~ str-join "\n" [header, health-bar, list-box, table-box, footer]
end

run-fleet-tui-with-queue = no-color initial-hosts queue on-tick -> with-tui (-> do
    (cols, rows) = term-size ()
    init-model = Tui-Model {
        cols = cols,
        rows = rows,
        no-color = no-color,
        selected = 0,
        filter-mode = :filter/all,
        hosts = initial-hosts,
        ticks = 0,
        ingested = 0,
    }
    update = model ev -> do
        shown = visible-hosts model
        max-idx = max 0 (count shown - 1)
        match ev do
            | Ev-Key Key-Down -> Some (Tui-Model { ..model, selected = min max-idx (model.selected + 1) })
            | Ev-Key (Key-Char "j") -> Some (Tui-Model { ..model, selected = min max-idx (model.selected + 1) })
            | Ev-Key Key-Up -> Some (Tui-Model { ..model, selected = max 0 (model.selected - 1) })
            | Ev-Key (Key-Char "k") -> Some (Tui-Model { ..model, selected = max 0 (model.selected - 1) })
            | Ev-Key Key-Home -> Some (Tui-Model { ..model, selected = 0 })
            | Ev-Key Key-End -> Some (Tui-Model { ..model, selected = max-idx })
            | Ev-Key (Key-Char "f") -> Some (Tui-Model { ..model, filter-mode = next-filter model.filter-mode, selected = 0 })
            | Ev-Resize (new-cols, new-rows) -> Some (Tui-Model { ..model, cols = new-cols, rows = new-rows })
            | Ev-Timeout -> do
                on-tick ()
                (next-hosts, added) = drain-available (queue, model.hosts, 16, 0)
                Some (Tui-Model {
                    ..model,
                    hosts = next-hosts,
                    ticks = model.ticks + 1,
                    ingested = model.ingested + added,
                })
            end
            | Ev-Key (Key-Char "q") -> None
            | Ev-Key Key-Esc -> None
            | Ev-Eof -> None
            | _ -> Some model
        end
    end
    run-app 50 init-model render-dashboard update
end)

; Runs the full concurrent producer + `std.stream` queue aggregation + headless
; `with-mock-term` TUI simulation purely with zero real TTY or host IO.
run-headless-demo :: () -> Tui-Run-Summary can Condition
run-headless-demo = () -> do
    seed-hosts = [
        Host-Telemetry {
            name = "edge-gw-01",
            region = "tyo",
            healthy = true,
            cpu-load = 0.75,
            mem-mib = 2048,
            latency-ms = 12,
        },
        Host-Telemetry {
            name = "api-node-01",
            region = "tyo",
            healthy = false,
            cpu-load = 1.5,
            mem-mib = 4096,
            latency-ms = 148,
        },
    ]

    live-updates = [
        Host-Telemetry {
            name = "api-node-01",
            region = "tyo",
            healthy = true,
            cpu-load = 0.5,
            mem-mib = 4096,
            latency-ms = 19,
        },
        Host-Telemetry {
            name = "db-replica-02",
            region = "osa",
            healthy = false,
            cpu-load = 2.25,
            mem-mib = 8192,
            latency-ms = 230,
        },
    ]

    ; First exercise `std.stream.collect-queue` over a `std.concurrency` bounded queue
    ; to pre-filter incoming telemetry updates in a single pass.
    filtered-updates = scope (s -> do
        q-in = make-queue s 4
        producer = fork s (-> do
            _ = map (ev -> q-in.send ev) live-updates
            q-in.close ()
        end)
        consumer = fork s (-> collect-queue to-list (filtering (h -> h.mem-mib >= 1024)) q-in)
        _ = await s producer
        await s consumer
    end)

    ; Now run the live Elm TUI inside a `std.concurrency.scope` while a background
    ; producer task feeds telemetry updates across yields into the TUI queue.
    (final-model, frames) = scope (s -> do
        q-live = make-queue s 4
        feeder = fork s (-> do
            _ = map (ev -> do
                yield s
                q-live.send ev
            end) filtered-updates
            q-live.close ()
        end)
        ui-task = fork s (-> with-mock-term (72, 24) [
            Ev-Timeout,
            Ev-Key (Key-Char "j"),
            Ev-Timeout,
            Ev-Key (Key-Char "f"),
            Ev-Resize (80, 28),
            Ev-Key (Key-Char "q"),
        ] (-> run-fleet-tui-with-queue true seed-hosts q-live (-> yield s)))
        res = await s ui-task
        _ = await s feeder
        res
    end)

    (total-cpu, (total-mem, healthy-n)) = collect (
        sink-both (mapping .cpu-load to-sum) (sink-both (mapping .mem-mib to-sum) (filtering .healthy to-count))
    ) identity final-model.hosts

    last-frame = match reverse frames do
        | [f, .._] -> f
        | [] -> ""
    end

    Tui-Run-Summary {
        final-selected = final-model.selected,
        final-filter = final-model.filter-mode,
        host-count = count final-model.hosts,
        healthy-count = healthy-n,
        total-cpu = total-cpu,
        total-mem-mib = total-mem,
        ticks = final-model.ticks,
        ingested = final-model.ingested,
        frame-count = count frames,
        last-frame = last-frame,
    }
end

mod do
    @pub { run-demo, run-with-queue }
    run-demo = () -> run-headless-demo ()
    run-with-queue = (no-color, hosts, queue, on-tick) -> run-fleet-tui-with-queue no-color hosts queue on-tick
end
