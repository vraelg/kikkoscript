; KikkoScript Standard Concurrency Module (`std.concurrency`)
;
; Import with `use std.concurrency.{..}` or `use std.concurrency.{ scope, fork, await, yield, race, make-queue }`.

record Task-Handle f = {
    id :: Int,
    read :: f,
}

record Scope-Handle sp yd wt cn ns pk wk wa = {
    spawn :: sp,
    yield :: yd,
    wait :: wt,
    cancel :: cn,
    new-signal :: ns,
    park :: pk,
    wake :: wk,
    wake-all :: wa,
}

record Queue s r c = {
    send :: s,
    recv :: r,
    close :: c,
}

std = mod do
    concurrency = mod do
        ; --- Structured Cooperative Concurrency (Zero-Opcode Algebraic Effects) ------
        ;
        ; Built strictly as a pure KikkoScript library on top of single-stack segmented
        ; continuations (`handle`/`resume`) and LIFO `defer` cleanup — zero new VM
        ; opcodes and zero Go keywords.

        type Coop-Sig =
            | Coop-Continue
            | Coop-Abort

        type Task-State a e =
            | Task-Pending
            | Task-Done a
            | Task-Cancelled-State
            | Task-Failed e

        type Coop-Step t e =
            | Coop-Step-Done
            | Coop-Step-Aborted
            | Coop-Step-Fail e
            | Coop-Step-Yield (Coop-Sig -> Coop-Step t e)
            | Coop-Step-Fork (t, Int -> Coop-Step t e)
            | Coop-Step-Wait (Int, Coop-Sig -> Coop-Step t e)
            | Coop-Step-Cancel (Int, Coop-Sig -> Coop-Step t e)
            | Coop-Step-Park (Int, Coop-Sig -> Coop-Step t e)
            | Coop-Step-Wake (Int, Bool, () -> Coop-Step t e)

        ; Yields control to sibling tasks inside `s` (also a cancellation checkpoint
        ; that unwinds nested `defer` cleanups in LIFO order when cancelled).
        yield = s -> s.yield ()

        ; Spawns a typed concurrent task inside lexical nursery `s`. Different tasks in
        ; the same `scope` may return completely different types.
        fork = s thunk -> do
            mut slot = Task-Pending ()
            tid = s.spawn (-> handle do
                res = thunk ()
                slot := Task-Done res
                ()
            end with k do
                | raise :std/task-cancelled -> do
                    slot := Task-Cancelled-State ()
                    k.decline ()
                end
                | raise err -> do
                    slot := Task-Failed err
                    k.decline ()
                end
            end)
            Task-Handle { id = tid, read = -> slot }
        end

        ; Cooperatively waits for `task` to finish and returns its typed value.
        await = s task -> do
            go = -> match task.read () do
                | Task-Done val           -> val
                | Task-Failed err         -> raise err
                | Task-Cancelled-State () -> raise :std/task-cancelled
                | Task-Pending ()         -> do
                    s.wait task.id
                    ; If the task finished/cancelled before its body ever started, its
                    ; slot is still `Task-Pending ()` after `s.wait` unblocks.
                    match task.read () do
                        | Task-Pending () -> raise :std/task-cancelled
                        | _               -> go ()
                    end
                end
            end
            go ()
        end

        ; Cooperatively cancels a running, queued, or waiting task inside `s`, firing
        ; its `defer` cleanups in LIFO order. Calling `cancel-task` on the currently
        ; executing task immediately aborts it via `:std/task-cancelled`.
        cancel-task = s task -> s.cancel task.id

        ; Lexically scoped structured concurrency nursery (Trio ethos).
        ; - No child task can outlive `scope`.
        ; - If any task raises an unhandled condition, all remaining siblings are
        ;   cancelled (running their `defer` cleanups LIFO) before re-raising the error.
        ; - Mutual `await` or empty-queue cycles raise `:std/scope-deadlock` after running all `defer`s.
        scope = body -> do
            effect Coop-Yield
            effect Coop-Fork
            effect Coop-Wait
            effect Coop-Cancel
            effect Coop-Park
            effect Coop-Wake

            run-task = thunk -> handle do
                handle do
                    thunk ()
                    Coop-Step-Done
                end with do
                    | raise :std/task-cancelled -> Coop-Step-Aborted
                    | raise err                 -> Coop-Step-Fail err
                end
            end with k do
                | Coop-Yield ()        -> Coop-Step-Yield (sig -> k.resume sig)
                | Coop-Fork child      -> Coop-Step-Fork (child, tid -> k.resume tid)
                | Coop-Wait tid        -> Coop-Step-Wait (tid, sig -> k.resume sig)
                | Coop-Cancel tid      -> Coop-Step-Cancel (tid, sig -> k.resume sig)
                | Coop-Park key        -> Coop-Step-Park (key, sig -> k.resume sig)
                | Coop-Wake (key, all) -> Coop-Step-Wake (key, all, -> k.resume ())
            end

            mut next-sig = -2
            s = Scope-Handle {
                spawn = child -> Coop-Fork child,
                yield = -> match Coop-Yield () do
                    | Coop-Continue -> ()
                    | Coop-Abort    -> raise :std/task-cancelled
                end,
                wait = tid -> match Coop-Wait tid do
                    | Coop-Continue -> ()
                    | Coop-Abort    -> raise :std/task-cancelled
                end,
                cancel = tid -> match Coop-Cancel tid do
                    | Coop-Continue -> ()
                    | Coop-Abort    -> raise :std/task-cancelled
                end,
                new-signal = -> do
                    sig-id = next-sig
                    next-sig := next-sig - 1
                    sig-id
                end,
                park = key -> match Coop-Park key do
                    | Coop-Continue -> ()
                    | Coop-Abort    -> raise :std/task-cancelled
                end,
                wake = key -> Coop-Wake (key, False),
                wake-all = key -> Coop-Wake (key, True),
            }

            mut root-result = None
            root-thunk = -> do
                val = body s
                root-result := Some val
                ()
            end

            mut next-id = 1
            ; Two-slice Perceus FIFO queue: `ready-front` advances in O(1) zero-copy via
            ; `ListSlice::slice_from`, while `ready-back` appends in-place in O(1)
            ; amortized via unique-owner `Opcode::Move` at offset 0.
            mut ready-front = [(0, sig -> match sig do
                | Coop-Continue -> run-task root-thunk
                | Coop-Abort    -> Coop-Step-Aborted
            end)]
            mut ready-back = []
            mut waiters = {}
            ; `-1` represents a task forked during cancellation teardown so awaiting it
            ; unblocks immediately into `Task-Cancelled ()`.
            mut done-ids = set-conj (-1) (set-empty ())
            mut first-err = None
            mut root-cancelled = False

            push-ready = item -> do
                b = ready-back
                ready-back := []
                ready-back := [..b, item]
                ()
            end

            push-ready-all = items -> do
                b = ready-back
                ready-back := []
                ready-back := b + items
                ()
            end

            pop-ready = -> match ready-front do
                | [item, ..rest] -> do
                    ready-front := rest
                    Some item
                end
                | [] -> match ready-back do
                    | [] -> None
                    | [item, ..rest] -> do
                        ready-back := []
                        ready-front := rest
                        Some item
                    end
                end
            end

            ready-is-empty = -> is-empty ready-front and is-empty ready-back

            wake-waiters = tid -> do
                done-ids := set-conj tid done-ids
                match map-get tid waiters do
                    | Some ws -> do
                        waiters := map-dissoc tid waiters
                        push-ready-all ws
                    end
                    | None -> ()
                end
            end

            wake-signal = (key, wake-all-flag) -> match map-get key waiters do
                | None -> ()
                | Some ws -> if wake-all-flag then do
                    waiters := map-dissoc key waiters
                    push-ready-all ws
                end else do
                    match ws do
                        | [] -> do
                            waiters := map-dissoc key waiters
                            ()
                        end
                        | [first-w, ..rest-w] -> do
                            if is-empty rest-w then do
                                waiters := map-dissoc key waiters
                            end else do
                                waiters := map-assoc key rest-w waiters
                            end
                            push-ready first-w
                        end
                    end
                end
            end

            drain-cancel-loop = step -> match step do
                | Coop-Step-Done               -> ()
                | Coop-Step-Aborted            -> ()
                | Coop-Step-Fail _             -> ()
                | Coop-Step-Yield k            -> drain-cancel-loop (k Coop-Abort)
                | Coop-Step-Wait (_, k)        -> drain-cancel-loop (k Coop-Abort)
                | Coop-Step-Park (_, k)        -> drain-cancel-loop (k Coop-Abort)
                | Coop-Step-Fork (_, k)        -> drain-cancel-loop (k (-1))
                | Coop-Step-Cancel (_, k)      -> drain-cancel-loop (k Coop-Abort)
                | Coop-Step-Wake (key, all, k) -> do
                    wake-signal (key, all)
                    drain-cancel-loop (k ())
                end
            end
            drain-cancel = step -> handle (drain-cancel-loop step) with do
                | raise :std/task-cancelled -> ()
            end

            cancel-by-id = target-id -> if set-has target-id done-ids then do
                ()
            end else do
                kept-front = filter ((tid, _) -> tid != target-id) ready-front
                hit-front = filter ((tid, _) -> tid == target-id) ready-front
                kept-back = filter ((tid, _) -> tid != target-id) ready-back
                hit-back = filter ((tid, _) -> tid == target-id) ready-back
                ready-front := kept-front
                ready-back := kept-back
                hit-ready = hit-front + hit-back

                mut hit-wait = []
                mut new-waiters = {}
                walk-waiters = entries -> match entries do
                    | [] -> ()
                    | [(wtid, wlist), ..more] -> do
                        kept-w = filter ((tid, _) -> tid != target-id) wlist
                        matched-w = filter ((tid, _) -> tid == target-id) wlist
                        hit-wait := hit-wait + matched-w
                        when (count kept-w > 0) do
                            new-waiters := map-assoc wtid kept-w new-waiters
                        end
                        walk-waiters more
                    end
                end
                walk-waiters (map-entries waiters)
                waiters := new-waiters

                run-cancels = items -> match items do
                    | [] -> ()
                    | [(_, k), ..more] -> do
                        drain-cancel (k Coop-Abort)
                        run-cancels more
                    end
                end
                run-cancels hit-ready
                run-cancels hit-wait
                wake-waiters target-id
            end

            cancel-all = -> do
                drain-list = items -> match items do
                    | [] -> ()
                    | [(tid, k), ..more] -> do
                        drain-cancel (k Coop-Abort)
                        done-ids := set-conj tid done-ids
                        drain-list more
                    end
                end
                drain-groups = groups -> match groups do
                    | [] -> ()
                    | [grp, ..more] -> do
                        drain-list grp
                        drain-groups more
                    end
                end
                ; Loop until both `ready` and `waiters` are empty so any task woken
                ; or enqueued during cancellation teardown is also cancelled.
                drain-until-empty = -> if ready-is-empty () and map-count waiters == 0 then do
                    ()
                end else do
                    pending-front = ready-front
                    pending-back = ready-back
                    ready-front := []
                    ready-back := []
                    drain-list pending-front
                    drain-list pending-back

                    pending-waiter-groups = map-vals waiters
                    waiters := {}
                    drain-groups pending-waiter-groups
                    drain-until-empty ()
                end
                drain-until-empty ()
            end

            handle-step = (cur-id, step) -> match step do
                | Coop-Step-Done    -> wake-waiters cur-id
                | Coop-Step-Aborted -> if cur-id == 0 then do
                    root-cancelled := True
                    wake-waiters cur-id
                    cancel-all ()
                end else do
                    wake-waiters cur-id
                end
                | Coop-Step-Fail err -> do
                    done-ids := set-conj cur-id done-ids
                    match first-err do
                        | None   -> do first-err := Some err end
                        | Some _ -> ()
                    end
                    cancel-all ()
                end
                | Coop-Step-Yield k -> push-ready (cur-id, k)
                | Coop-Step-Fork (child-thunk, k-id) -> do
                    child-id = next-id
                    next-id := next-id + 1
                    push-ready (child-id, sig -> match sig do
                        | Coop-Continue -> run-task child-thunk
                        | Coop-Abort    -> Coop-Step-Aborted
                    end)
                    handle-step (cur-id, k-id child-id)
                end
                | Coop-Step-Wait (target-id, k) -> if set-has target-id done-ids then do
                    handle-step (cur-id, k Coop-Continue)
                end else do
                    existing = match map-get target-id waiters do
                        | Some ws -> ws
                        | None    -> []
                    end
                    waiters := map-assoc target-id [..existing, (cur-id, k)] waiters
                    ()
                end
                | Coop-Step-Cancel (target-id, k-sig) -> if target-id == cur-id then do
                    when (cur-id == 0) do
                        root-cancelled := True
                    end
                    drain-cancel (k-sig Coop-Abort)
                    wake-waiters cur-id
                    when (cur-id == 0) do
                        cancel-all ()
                    end
                end else if target-id == 0 then do
                    root-cancelled := True
                    cancel-by-id 0
                    drain-cancel (k-sig Coop-Abort)
                    wake-waiters cur-id
                    cancel-all ()
                end else do
                    cancel-by-id target-id
                    handle-step (cur-id, k-sig Coop-Continue)
                end
                | Coop-Step-Park (key, k) -> do
                    existing = match map-get key waiters do
                        | Some ws -> ws
                        | None    -> []
                    end
                    waiters := map-assoc key [..existing, (cur-id, k)] waiters
                    ()
                end
                | Coop-Step-Wake (key, wake-all-flag, k-unit) -> do
                    wake-signal (key, wake-all-flag)
                    handle-step (cur-id, k-unit ())
                end
            end

            sched-loop = -> match pop-ready () do
                | None -> if map-count waiters > 0 then do
                    cancel-all ()
                    raise :std/scope-deadlock (Cond-Msg {
                        message = "All remaining tasks in `scope` are mutually blocked on `await` or queues",
                    })
                end else do
                    ()
                end
                | Some (cur-id, k) -> do
                    handle-step (cur-id, k Coop-Continue)
                    sched-loop ()
                end
            end

            sched-loop ()

            match first-err do
                | Some err -> raise err
                | None     -> match root-result do
                    | Some val -> val
                    | None     -> if root-cancelled then do
                        raise :std/task-cancelled
                    end else do
                        raise :std/scope-aborted (Cond-Msg {
                            message = "Structured `scope` exited without producing a value",
                        })
                    end
                end
            end
        end

        ; Runs two scoped tasks concurrently in an isolated `scope`, returning the first
        ; value produced and cleanly cancelling the slower task (firing its `defer`s LIFO).
        ; Parks on a real waiter signal (zero busy-polling), immediately cancels the
        ; losing branch on first completion so late loser failures cannot poison a won
        ; race, and raises `:std/task-cancelled` if both branches cancel without producing
        ; a value.
        race = fn-a fn-b -> scope (s -> do
            done-sig = s.new-signal ()
            mut winner = None
            mut cancelled-count = 0
            mut peer-a = -1
            mut peer-b = -1
            run-branch = (branch-fn, get-peer) -> do
                handle do
                    val = branch-fn s
                    match winner do
                        | None -> do
                            winner := Some val
                            s.wake-all done-sig
                            peer-id = get-peer ()
                            when (peer-id >= 0) do
                                s.cancel peer-id
                            end
                        end
                        | Some _ -> ()
                    end
                    ()
                end with k do
                    | raise :std/task-cancelled -> do
                        cancelled-count := cancelled-count + 1
                        when (cancelled-count >= 2) do
                            s.wake-all done-sig
                        end
                        k.decline ()
                    end
                    | raise _ -> match winner do
                        | Some _ -> ()
                        | None   -> k.decline ()
                    end
                end
            end
            t-a = fork s (-> run-branch (fn-a, -> peer-b))
            t-b = fork s (-> run-branch (fn-b, -> peer-a))
            peer-a := t-a.id
            peer-b := t-b.id
            wait-winner = -> match winner do
                | Some val -> do
                    cancel-task s t-a
                    cancel-task s t-b
                    val
                end
                | None -> if cancelled-count >= 2 then do
                    raise :std/task-cancelled
                end else do
                    s.park done-sig
                    wait-winner ()
                end
            end
            wait-winner ()
        end)

        ; Bounded cooperative backpressure queue scoped to nursery `s`, using real
        ; parked waiter lists (zero busy-polling, automatic `:std/scope-deadlock` detection)
        ; and a two-slice Perceus FIFO buffer for O(1) amortized `send` and `recv`.
        ; - `send item` parks while full; raises `:std/queue-closed` if closed.
        ; - `recv ()` parks while empty; returns `Some item` or `None` once drained & closed.
        ; - `close ()` marks the queue closed and wakes all waiting senders and receivers.
        make-queue = s capacity -> do
            cap = max 1 capacity
            not-full = s.new-signal ()
            not-empty = s.new-signal ()
            mut front = []
            mut back = []
            mut len = 0
            mut closed = False
            Queue {
                send = item -> do
                    go = -> if closed then do
                        raise :std/queue-closed (Cond-Msg {
                            message = "Cannot send to a closed queue",
                        })
                    end else if len < cap then do
                        b = back
                        back := []
                        back := [..b, item]
                        len := len + 1
                        s.wake not-empty
                        ()
                    end else do
                        s.park not-full
                        go ()
                    end
                    go ()
                end,
                recv = -> do
                    go = -> match front do
                        | [item, ..rest-items] -> do
                            front := rest-items
                            len := len - 1
                            s.wake not-full
                            Some item
                        end
                        | [] -> match back do
                            | [item, ..rest-items] -> do
                                back := []
                                front := rest-items
                                len := len - 1
                                s.wake not-full
                                Some item
                            end
                            | [] -> if closed then do
                                None
                            end else do
                                s.park not-empty
                                go ()
                            end
                        end
                    end
                    go ()
                end,
                close = -> do
                    closed := True
                    s.wake-all not-empty
                    s.wake-all not-full
                    ()
                end,
            }
        end
    end
end
