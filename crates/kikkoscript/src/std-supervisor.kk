;;;; KikkoScript OTP-Inspired Supervision Trees (`std.supervisor`).
;;;;
;;;; Import with `use std.supervisor.{..}` or
;;;; `use std.supervisor.{ supervise, supervise-strict, default-supervisor-opts, child-spec }`.
;;;;
;;;; Built strictly as a pure, zero-`mut` library on top of `std.concurrency`
;;;; nurseries and bounded queues. Supports `One-For-One`, `One-For-All`, and
;;;; `Rest-For-One` restart strategies, `Permanent` / `Transient` / `Temporary`
;;;; child policies, sliding-window restart-intensity circuit breaking, and
;;;; reverse-order clean shutdown with full LIFO `defer` execution.

type Restart-Strategy =
    | One-For-One
    | One-For-All
    | Rest-For-One

type Child-Policy =
    | Permanent
    | Transient
    | Temporary

record Child-Spec[f] = {
    id :: String,
    policy :: Child-Policy,
    start :: f,
}

record Supervisor-Opts = {
    strategy :: Restart-Strategy,
    max-restarts :: Int,
    window-ticks :: Int,
}

type Child-Outcome[a] =
    | Child-Ok a
    | Child-Failed String
    | Child-Cancelled

record Supervisor-Report[a] = {
    restarts :: Int,
    results :: Map[String, Child-Outcome[a]],
    intensity-exceeded :: Bool,
}

std = mod do
    @pub { supervisor }
    supervisor = mod do
        use concurrency.protocol.{
            Coop-Protocol, Coop-Yield, Coop-Fork, Coop-Wait, Coop-Cancel, Coop-Park, Coop-Wake,
            Coop-Check,
        }

        @pub {
            default-supervisor-opts, child-spec, supervise, supervise-strict,
        }

        type Sup-Event[a] =
            | Sup-Child-Exited (Int, Int, Child-Outcome[a])

        type Child-Slot[h, a] =
            | Slot-Running (Int, h)
            | Slot-Finished Child-Outcome[a]

        ;;; Default supervisor configuration: `One-For-One` strategy, up to 3
        ;;; restarts within a sliding window of 10 supervisor ticks.
        default-supervisor-opts :: Supervisor-Opts
        default-supervisor-opts = Supervisor-Opts {
            strategy = One-For-One,
            max-restarts = 3,
            window-ticks = 10,
        }

        ;;; Constructs a `Child-Spec` with identifier `id`, restart `policy`,
        ;;; and scoped worker entry point `start`.
        child-spec :: String -> Child-Policy -> f -> Child-Spec[f]
        child-spec = id policy start -> Child-Spec {
            id = id,
            policy = policy,
            start = start,
        }

        should-restart = (policy, outcome) -> match (policy, outcome) do
            | (Permanent, Child-Ok _ | Child-Failed _)
            | (Transient, Child-Failed _) -> true
            | (Permanent, Child-Cancelled)
            | (Transient | Temporary, _) -> false
        end

        all-finished = slots -> match slots do
            | [] -> true
            | [Slot-Finished _, ..more] -> all-finished more
            | [Slot-Running _, .._] -> false
        end

        collect-results = (specs, slots) -> do
            go = (sp-rem, sl-rem, acc) -> match (sp-rem, sl-rem) do
                | ([sp, ..sp-more], [sl, ..sl-more]) -> match sl do
                    | Slot-Finished out -> go (sp-more, sl-more, map-assoc sp.id out acc)
                    | Slot-Running _ -> go (sp-more, sl-more, map-assoc sp.id Child-Cancelled acc)
                end
                | _ -> acc
            end
            go (specs, slots, {})
        end

        ;;; Runs `specs` under an OTP-inspired supervisor inside a structured
        ;;; `std.concurrency.scope`. Returns a `Supervisor-Report` once all
        ;;; children complete cleanly or when the sliding-window restart
        ;;; intensity breaker trips (`intensity-exceeded = true`).
        supervise :: Supervisor-Opts -> List[Child-Spec[Scope-Handle[(() -> () can (Condition, Coop-Protocol, ..e), () -> () can (Coop-Protocol, ..e), err -> () can (Coop-Protocol, ..e)) -> Int can (raise :std/scope-closed, raise :std/task-cancelled, Coop-Fork), () -> () can (Condition, Coop-Yield), Int -> () can (Condition, Coop-Wait), Int -> () can (Condition, Coop-Cancel), () -> Int can (Condition, Coop-Check), Int -> () can (Condition, Coop-Park, Coop-Wake), Int -> () can (Condition, Coop-Park, Coop-Wake), Int -> () can (Condition, Coop-Park, Coop-Wake), () -> () can (Condition, Coop-Check)] -> a can (Condition, Coop-Protocol, ..e)]] -> Supervisor-Report[a] can (Condition, ..e)
        supervise = opts specs -> if is-empty specs do
            Supervisor-Report {
                restarts = 0,
                results = {},
                intensity-exceeded = false,
            }
        else
            concurrency.scope (s -> do
                n = count specs
                events = concurrency.make-queue s (max 8 (n * 4))

                spawn-one = (idx, gen, spec) -> do
                    th = concurrency.fork s (-> do
                        handle do
                            val = concurrency.sub-scope s spec.start
                            events.send (Sup-Child-Exited (idx, gen, Child-Ok val))
                        end with do
                            | raise :std/task-cancelled -> do
                                events.send (Sup-Child-Exited (idx, gen, Child-Cancelled))
                            end
                            | raise err -> do
                                events.send (Sup-Child-Exited (idx, gen, Child-Failed (inspect err)))
                            end
                        end
                    end)
                    Slot-Running (gen, th)
                end

                ;; Start all children in forward specification order (0 .. n-1).
                start-initial = (idx, rem, gen, acc) -> match rem do
                    | [] -> (list-reverse acc, gen)
                    | [sp, ..more] -> do
                        slot = spawn-one (idx, gen, sp)
                        start-initial (idx + 1, more, gen + 1, [slot] ++ acc)
                    end
                end

                ;; Cancel running slots at indices `>= from-idx` in reverse order (OTP style).
                cancel-range = (from-idx, skip-idx, slots) -> do
                    indexed = do
                        go = (i, rem, acc) -> match rem do
                            | [] -> acc
                            | [sl, ..more] -> go (i + 1, more, [(i, sl)] ++ acc)
                        end
                        go (0, slots, [])
                    end
                    walk = rem -> match rem do
                        | [] -> ()
                        | [(i, sl), ..more] -> do
                            when (i >= from-idx and i != skip-idx) do
                                match sl do
                                    | Slot-Running (_, th) -> concurrency.cancel-task s th
                                    | Slot-Finished _ -> ()
                                end
                            end
                            walk more
                        end
                    end
                    walk indexed
                end

                ;; Respawn slots in `[from-idx .. n)` in forward order (skipping already-finished
                ;; `Temporary` children unless they are `trigger-idx`).
                respawn-range = (from-idx, trigger-idx, specs-list, slots, next-gen) -> do
                    go = (i, sp-rem, sl-rem, gen, acc) -> match (sp-rem, sl-rem) do
                        | ([sp, ..sp-more], [sl, ..sl-more]) -> if i < from-idx do
                            go (i + 1, sp-more, sl-more, gen, [sl] ++ acc)
                        else if i == trigger-idx do
                            new-sl = spawn-one (i, gen, sp)
                            go (i + 1, sp-more, sl-more, gen + 1, [new-sl] ++ acc)
                        else
                            match (sp.policy, sl) do
                                | (Temporary, Slot-Finished _) ->
                                    go (i + 1, sp-more, sl-more, gen, [sl] ++ acc)
                                | _ -> do
                                    new-sl = spawn-one (i, gen, sp)
                                    go (i + 1, sp-more, sl-more, gen + 1, [new-sl] ++ acc)
                                end
                            end
                        end
                        | _ -> (list-reverse acc, gen)
                    end
                    go (0, specs-list, slots, next-gen, [])
                end

                (init-slots, init-gen) = start-initial (0, specs, 1, [])
                max-r = max 0 opts.max-restarts
                win = max 1 opts.window-ticks

                loop = (slots, next-gen, tick, restart-ticks, total-restarts) -> if all-finished slots do
                    events.close ()
                    Supervisor-Report {
                        restarts = total-restarts,
                        results = collect-results (specs, slots),
                        intensity-exceeded = false,
                    }
                else
                    match events.recv () do
                        | None -> Supervisor-Report {
                            restarts = total-restarts,
                            results = collect-results (specs, slots),
                            intensity-exceeded = false,
                        }
                        | Some (Sup-Child-Exited (idx, ev-gen, outcome)) ->
                            match list-get idx slots do
                                | Some (Slot-Running (cur-gen, _)) if cur-gen == ev-gen -> do
                                    next-tick = tick + 1
                                    ;; `idx` is verified in-bounds by the enclosing `list-get` match, so
                                    ;; dropping the fallback reference lets Vaporization update `slots` in place.
                                    updated-slots = list-set idx (Slot-Finished outcome) slots |> option-or []
                                    match list-get idx specs do
                                        | Some sp if should-restart (sp.policy, outcome) -> do
                                            recent = filter (t -> next-tick - t < win) restart-ticks
                                            if count recent >= max-r do
                                                cancel-range (0, idx, updated-slots)
                                                events.close ()
                                                Supervisor-Report {
                                                    restarts = total-restarts,
                                                    results = collect-results (specs, updated-slots),
                                                    intensity-exceeded = true,
                                                }
                                            else
                                                next-restarts = [..recent, next-tick]
                                                match opts.strategy do
                                                    | One-For-One -> do
                                                        restarted = spawn-one (idx, next-gen, sp)
                                                        ;; `idx` is verified in-bounds by the enclosing `list-get` match, so
                                                        ;; dropping the fallback reference lets Vaporization update `updated-slots` in place.
                                                        next-slots = list-set idx restarted updated-slots |> option-or []
                                                        loop (next-slots, next-gen + 1, next-tick, next-restarts, total-restarts + 1)
                                                    end
                                                    | One-For-All -> do
                                                        cancel-range (0, idx, updated-slots)
                                                        (next-slots, g2) = respawn-range (0, idx, specs, updated-slots, next-gen)
                                                        loop (next-slots, g2, next-tick, next-restarts, total-restarts + 1)
                                                    end
                                                    | Rest-For-One -> do
                                                        cancel-range (idx + 1, idx, updated-slots)
                                                        (next-slots, g2) = respawn-range (idx, idx, specs, updated-slots, next-gen)
                                                        loop (next-slots, g2, next-tick, next-restarts, total-restarts + 1)
                                                    end
                                                end
                                            end
                                        end
                                        | _ -> loop (updated-slots, next-gen, next-tick, restart-ticks, total-restarts)
                                    end
                                end
                                ;; Ignore stale exit events from superseded generations.
                                | _ -> loop (slots, next-gen, tick, restart-ticks, total-restarts)
                            end
                    end
                end

                loop (init-slots, init-gen, 0, [], 0)
            end)
        end

        ;;; Like `supervise`, but raises `:std/supervisor-intensity-exceeded` if
        ;;; the sliding-window restart limit is exceeded.
        supervise-strict :: Supervisor-Opts -> List[Child-Spec[Scope-Handle[(() -> () can (Condition, Coop-Protocol, ..e), () -> () can (Coop-Protocol, ..e), err -> () can (Coop-Protocol, ..e)) -> Int can (raise :std/scope-closed, raise :std/task-cancelled, Coop-Fork), () -> () can (Condition, Coop-Yield), Int -> () can (Condition, Coop-Wait), Int -> () can (Condition, Coop-Cancel), () -> Int can (Condition, Coop-Check), Int -> () can (Condition, Coop-Park, Coop-Wake), Int -> () can (Condition, Coop-Park, Coop-Wake), Int -> () can (Condition, Coop-Park, Coop-Wake), () -> () can (Condition, Coop-Check)] -> a can (Condition, Coop-Protocol, ..e)]] -> Supervisor-Report[a] can (Condition, ..e)
        supervise-strict = opts specs -> do
            report = supervise opts specs
            when (report.intensity-exceeded) do
                raise :std/supervisor-intensity-exceeded (Cond-Msg {
                    message = "Supervisor exceeded maximum restart intensity within sliding window",
                })
            end
            report
        end
    end
end
