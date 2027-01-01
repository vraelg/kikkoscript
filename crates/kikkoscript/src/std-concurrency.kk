;;;; KikkoScript Standard Concurrency Module (`std.concurrency`).
;;;;
;;;; Import with `use std.concurrency.{..}` or
;;;; `use std.concurrency.{ scope, sub-scope, fork, await, await-all, yield, cancel-task, race, race-all, make-queue, try-send, try-recv }`.
;;;;
;;;; Built strictly as a pure KikkoScript library on top of single-stack segmented
;;;; continuations (`handle`/`resume`) and LIFO `defer` cleanup with zero extra VM
;;;; opcodes.

record Task-Handle[f] = {
    id :: Int,
    read :: f,
}

record Scope-Handle[sp, yd, wt, cn, ns, pk, wk, wa, ck] = {
    spawn :: sp,
    yield :: yd,
    wait :: wt,
    cancel :: cn,
    new-signal :: ns,
    park :: pk,
    wake :: wk,
    wake-all :: wa,
    check :: ck,
}

record Async-Queue[s, r, c, ts, tr] = {
    send :: s,
    recv :: r,
    close :: c,
    try-send :: ts,
    try-recv :: tr,
}

std = module do
    @pub { concurrency }
    concurrency = module do
        @pub {
            scope, sub-scope, fork, await, await-all, yield, cancel-task,
            race, race-all, make-queue, try-send, try-recv, protocol,
        }

        q-empty = queue.empty
        q-singleton = queue.singleton
        q-to-list = queue.to-list
        q-is-empty = queue.is-empty
        q-push = queue.push
        q-push-all = queue.push-all
        q-pop = queue.pop
        q-filter = queue.filter

        ;;; Exported protocol submodule hosting the internal cooperative scheduler
        ;;; effect handles (`Coop-Yield`..`Coop-Check`) required in inferred effect
        ;;; rows. Direct external calls are blocked statically by the private
        ;;; `opaque type Scope-Token` capability and dynamically by each scope's
        ;;; write-to-private-cell identity probe.
        protocol = module do
            @pub {
                Coop-Yield, Coop-Fork, Coop-Wait, Coop-Cancel, Coop-Park, Coop-Wake,
                Coop-Check, Coop-Protocol,
            }
            effect Coop-Yield
            effect Coop-Fork
            effect Coop-Wait
            effect Coop-Cancel
            effect Coop-Park
            effect Coop-Wake
            effect Coop-Check
            effect Coop-Protocol = (
                Coop-Yield, Coop-Fork, Coop-Wait, Coop-Cancel, Coop-Park, Coop-Wake,
                Coop-Check,
            )
        end

        opaque type Scope-Token =
            | Scope-Token (Int -> () can ())

        opaque type Coop-Sig =
            | Coop-Continue
            | Coop-Abort
            | Coop-Foreign

        opaque type Coop-Fork-Res =
            | Coop-Fork-Ok Int
            | Coop-Fork-Abort
            | Coop-Fork-Foreign

        ;; Pre-sealed nullary signal constants so cooperative checkpoints reuse
        ;; immutable opaque tags instead of reallocating and sealing on every tick.
        coop-continue = Coop-Continue
        coop-abort = Coop-Abort
        coop-foreign = Coop-Foreign
        coop-fork-abort = Coop-Fork-Abort
        coop-fork-foreign = Coop-Fork-Foreign

        type Task-State[a, e] =
            | Task-Pending
            | Task-Done a
            | Task-Cancelled-State
            | Task-Failed e

        type Coop-Scope[th, ab, fl] = Scope-Handle[
            (th, ab, fl) -> Int can (raise :std/scope-closed, raise :std/task-cancelled, Coop-Fork),
            () -> () can (Condition, Coop-Yield),
            Int -> () can (Condition, Coop-Wait),
            Int -> () can (Condition, Coop-Cancel),
            () -> Int can (Condition, Coop-Check),
            Int -> () can (Condition, Coop-Park, Coop-Wake),
            Int -> () can (Condition, Coop-Park, Coop-Wake),
            Int -> () can (Condition, Coop-Park, Coop-Wake),
            () -> () can (Condition, Coop-Check),
        ]

        ;;; Yields control to sibling tasks inside `s` (also a cancellation checkpoint
        ;;; that unwinds nested `defer` cleanups in LIFO order when cancelled).
        yield :: { yield :: () -> a can e, .. } -> a can e
        yield = s -> s.yield ()

        ;;; Spawns a typed concurrent task inside lexical nursery `s`. Different tasks in
        ;;; the same `scope` may return completely different types.
        fork :: { spawn :: (() -> () can e, () -> (), err -> ()) -> Int can e1, .. } -> (() -> a can e) -> Task-Handle[() -> Task-State[a, err]] can e1
        fork = s thunk -> do
            mut slot = Task-Pending ()
            tid = s.spawn (
                -> do
                    res = thunk ()
                    slot := Task-Done res
                    ()
                end,
                -> do
                    slot := Task-Cancelled-State ()
                    ()
                end,
                err -> do
                    slot := Task-Failed err
                    ()
                end,
            )
            Task-Handle { id = tid, read = -> slot }
        end

        ;;; Cooperatively waits for `task` to finish and returns its typed value.
        await :: { wait :: id -> r can (Condition, ..e), .. } -> { id :: id, read :: () -> Task-State[a, err] can (Condition, ..e), .. } -> a can (Condition, ..e)
        await = s task -> do
            poll = -> match task.read () do
                | Task-Done val -> val
                | Task-Failed err -> raise err
                | Task-Cancelled-State () -> raise :std/task-cancelled
                | Task-Pending () -> do
                    s.wait task.id
                    match task.read () do
                        | Task-Pending () -> raise :std/task-cancelled
                        | _ -> poll ()
                    end
                end
            end
            poll ()
        end

        ;;; Awaits a list of homogeneous task handles in order and returns their values.
        await-all :: { wait :: id -> r can (Condition, ..e), .. } -> List[{ id :: id, read :: () -> Task-State[a, err] can (Condition, ..e), .. }] -> List[a] can (Condition, ..e)
        await-all = s tasks -> map (t -> await s t) tasks

        ;;; Cooperatively cancels a running, queued, or waiting task inside `s`, firing
        ;;; its `defer` cleanups in LIFO order. Calling `cancel-task` on the currently
        ;;; executing task immediately aborts it via `:std/task-cancelled`.
        cancel-task :: { cancel :: id -> r can e, .. } -> { id :: id, .. } -> r can e
        cancel-task = s task -> s.cancel task.id

        scope-core = is-sub on-tick body -> do
            type Coop-Step[t, e, ks, kf] =
                | Coop-Step-Done
                | Coop-Step-Aborted
                | Coop-Step-Fail e
                | Coop-Step-Yield ks
                | Coop-Step-Fork (t, kf)
                | Coop-Step-Wait (Int, ks)
                | Coop-Step-Cancel (Int, ks)
                | Coop-Step-Park (Int, ks)
                | Coop-Step-Wake (Int, Bool, ks)

            ;; Call-local handoff slot storing the next suspended scheduler step
            ;; so `k.resume` returns `()` rather than a recursive `Coop-Step`,
            ;; keeping `Coop-Step` non-recursive and open to arbitrary user
            ;; effects `..e` while immediately dropping continuation ownership
            ;; on every `take-step ()`.
            mut step-slot = Coop-Step-Done
            take-step = -> do
                st = step-slot
                step-slot := Coop-Step-Done
                st
            end
            ;; Call-local handoff slot for `s.spawn` so `protocol.Coop-Fork`
            ;; carries only `Scope-Token` (strictly monomorphic) instead of
            ;; unifying child-task effect rows across unrelated scopes.
            mut pending-fork = None

            ;; Call-local unspoofable write-to-private-cell scope identity probe
            ;; (zero module-level `mut` so `Host::par_call` remains pure and
            ;; bit-for-bit deterministic) wrapped in private `opaque Scope-Token`
            ;; and paired with a `defer`-armed closed flag rejecting any post-exit
            ;; leaked handle use. Only `my-probe` closes over lexical `scope-marker`.
            mut scope-marker = 0
            my-probe :: Int -> () can ()
            my-probe = v -> do
                scope-marker := v
                ()
            end
            my-token = Scope-Token my-probe
            is-my-scope :: Scope-Token -> Bool can ()
            is-my-scope = tok -> match tok do
                | Scope-Token probe -> do
                    scope-marker := 0
                    probe 1
                    a = scope-marker
                    probe 2
                    b = scope-marker
                    scope-marker := 0
                    a == 1 and b == 2
                end
            end
            mut scope-closed = false
            ensure-open = -> when scope-closed do
                raise :std/scope-closed (Cond-Msg {
                    message = "Cannot use a `std.concurrency` scope handle after its `scope` has exited",
                })
            end
            raise-foreign-scope = -> raise :std/scope-closed (Cond-Msg {
                message = "Cannot use a foreign or closed `std.concurrency` scope handle",
            })

            mut root-cancelled = false
            note-parent-abort = sig -> when (match sig do
                | Coop-Abort -> true
                | _ -> false
            end) do
                root-cancelled := true
            end

            run-task = (thunk, on-abort, notify-fail) -> handle (handle do
                thunk ()
                step-slot := Coop-Step-Done
                ()
            end with do
                | raise :std/task-cancelled -> do
                    on-abort ()
                    step-slot := Coop-Step-Aborted
                    ()
                end
                | raise err -> do
                    notify-fail err
                    step-slot := Coop-Step-Fail err
                    ()
                end
            end) with k do
                | protocol.Coop-Check probe -> cond do
                    | (match probe do
                        | Scope-Token p -> do
                            scope-marker := 0
                            p 1
                            a = scope-marker
                            p 2
                            b = scope-marker
                            scope-marker := 0
                            a == 1 and b == 2
                        end
                    end) -> k.resume coop-continue
                    | is-sub -> do
                        res = protocol.Coop-Check probe
                        note-parent-abort res
                        k.resume res
                    end
                    | else -> k.resume coop-foreign
                end
                | protocol.Coop-Park (probe, key) -> cond do
                    | is-my-scope probe -> do
                        step-slot := Coop-Step-Park (key, sig -> k.resume sig)
                        ()
                    end
                    | is-sub -> do
                        res = protocol.Coop-Park (probe, key)
                        note-parent-abort res
                        k.resume res
                    end
                    | else -> k.resume coop-foreign
                end
                | protocol.Coop-Wake (probe, key, all) -> cond do
                    | is-my-scope probe -> do
                        step-slot := Coop-Step-Wake (key, all, sig -> k.resume sig)
                        ()
                    end
                    | is-sub -> do
                        res = protocol.Coop-Wake (probe, key, all)
                        note-parent-abort res
                        k.resume res
                    end
                    | else -> k.resume coop-foreign
                end
                | protocol.Coop-Yield probe -> cond do
                    | is-my-scope probe -> do
                        step-slot := Coop-Step-Yield (sig -> k.resume sig)
                        ()
                    end
                    | is-sub -> do
                        res = protocol.Coop-Yield probe
                        note-parent-abort res
                        k.resume res
                    end
                    | else -> k.resume coop-foreign
                end
                | protocol.Coop-Fork probe -> cond do
                    | is-my-scope probe -> match pending-fork do
                        | Some child -> do
                            pending-fork := None
                            step-slot := Coop-Step-Fork (child, res -> k.resume res)
                            ()
                        end
                        | None -> k.resume coop-fork-foreign
                    end
                    | is-sub -> do
                        res = protocol.Coop-Fork probe
                        when (match res do
                            | Coop-Fork-Abort -> true
                            | _ -> false
                        end) do
                            root-cancelled := true
                        end
                        k.resume res
                    end
                    | else -> k.resume coop-fork-foreign
                end
                | protocol.Coop-Wait (probe, tid) -> cond do
                    | is-my-scope probe -> do
                        step-slot := Coop-Step-Wait (tid, sig -> k.resume sig)
                        ()
                    end
                    | is-sub -> do
                        res = protocol.Coop-Wait (probe, tid)
                        note-parent-abort res
                        k.resume res
                    end
                    | else -> k.resume coop-foreign
                end
                | protocol.Coop-Cancel (probe, tid) -> cond do
                    | is-my-scope probe -> do
                        step-slot := Coop-Step-Cancel (tid, sig -> k.resume sig)
                        ()
                    end
                    | is-sub -> do
                        res = protocol.Coop-Cancel (probe, tid)
                        note-parent-abort res
                        k.resume res
                    end
                    | else -> k.resume coop-foreign
                end
            end

            mut next-sig = -2
            do-check :: () -> () can (Coop-Check, Condition)
            do-check = -> do
                when scope-closed do
                    ensure-open ()
                end
                match protocol.Coop-Check my-token do
                    | Coop-Continue -> ()
                    | Coop-Abort -> raise :std/task-cancelled
                    | Coop-Foreign -> raise-foreign-scope ()
                end
            end
            do-yield :: () -> () can (Coop-Yield, Condition)
            do-yield = -> do
                ensure-open ()
                match protocol.Coop-Yield my-token do
                    | Coop-Continue -> ()
                    | Coop-Abort -> raise :std/task-cancelled
                    | Coop-Foreign -> raise-foreign-scope ()
                end
            end
            do-wait :: Int -> () can (Coop-Wait, Condition)
            do-wait = tid -> do
                ensure-open ()
                match protocol.Coop-Wait (my-token, tid) do
                    | Coop-Continue -> ()
                    | Coop-Abort -> raise :std/task-cancelled
                    | Coop-Foreign -> raise-foreign-scope ()
                end
            end
            do-cancel :: Int -> () can (Coop-Cancel, Condition)
            do-cancel = tid -> do
                ensure-open ()
                match protocol.Coop-Cancel (my-token, tid) do
                    | Coop-Continue -> ()
                    | Coop-Abort -> raise :std/task-cancelled
                    | Coop-Foreign -> raise-foreign-scope ()
                end
            end
            do-new-signal :: () -> Int can (Coop-Check, Condition)
            do-new-signal = -> do
                do-check ()
                sig-id = next-sig
                next-sig := next-sig - 1
                sig-id
            end
            do-park :: Int -> () can (Coop-Park, Coop-Wake, Condition)
            do-park = key -> do
                ensure-open ()
                match protocol.Coop-Park (my-token, key) do
                    | Coop-Continue -> ()
                    | Coop-Abort -> raise :std/task-cancelled
                    | Coop-Foreign -> raise-foreign-scope ()
                end
            end
            do-wake :: Int -> () can (Coop-Park, Coop-Wake, Condition)
            do-wake = key -> do
                ensure-open ()
                match protocol.Coop-Wake (my-token, key, false) do
                    | Coop-Continue -> ()
                    | Coop-Abort -> raise :std/task-cancelled
                    | Coop-Foreign -> raise-foreign-scope ()
                end
            end
            do-wake-all :: Int -> () can (Coop-Park, Coop-Wake, Condition)
            do-wake-all = key -> do
                ensure-open ()
                match protocol.Coop-Wake (my-token, key, true) do
                    | Coop-Continue -> ()
                    | Coop-Abort -> raise :std/task-cancelled
                    | Coop-Foreign -> raise-foreign-scope ()
                end
            end
            s = Scope-Handle {
                spawn = child -> do
                    ensure-open ()
                    pending-fork := Some child
                    match protocol.Coop-Fork my-token do
                        | Coop-Fork-Ok tid -> tid
                        | Coop-Fork-Abort -> do
                            pending-fork := None
                            raise :std/task-cancelled
                        end
                        | Coop-Fork-Foreign -> do
                            pending-fork := None
                            raise-foreign-scope ()
                        end
                    end
                end,
                yield = do-yield,
                wait = do-wait,
                cancel = do-cancel,
                new-signal = do-new-signal,
                park = do-park,
                wake = do-wake,
                wake-all = do-wake-all,
                check = do-check,
            }

            mut root-result = None
            root-thunk = -> do
                val = body s
                root-result := Some val
                ()
            end

            mut next-id = 1
            mut live-ids = set-conj 0 (set-empty ())
            empty-ready = q-empty ()
            mut ready = q-singleton (0, sig -> match sig do
                | Coop-Continue -> run-task (root-thunk, -> (), _ -> ())
                | Coop-Abort -> do
                    step-slot := Coop-Step-Aborted
                    ()
                end
                | Coop-Foreign -> do
                    step-slot := Coop-Step-Aborted
                    ()
                end
            end)
            ;; Separate waiter namespaces prevent task-ID (`>= 0`) and signal (`<= -2`) collisions.
            mut task-waiters = {}
            mut sig-waiters = {}
            mut first-err = None
            ;; Clear closed state, handoff slots, and scheduler queues on scope exit
            ;; so an aborted scope never pins suspended continuations or thunks.
            defer do
                scope-closed := true
                step-slot := Coop-Step-Done
                pending-fork := None
                ready := empty-ready
                task-waiters := {}
                sig-waiters := {}
            end

            record-err = err -> match first-err do
                | None -> do first-err := Some err end
                | Some _ -> ()
            end

            push-ready = item -> do
                q = ready
                ready := empty-ready
                ready := q-push item q
                ()
            end

            push-ready-all = items -> do
                q = ready
                ready := empty-ready
                ready := q-push-all items q
                ()
            end

            pop-ready = -> do
                q = ready
                ready := empty-ready
                match q-pop q do
                    | Some (item, next-q) -> do
                        ready := next-q
                        Some item
                    end
                    | None -> None
                end
            end

            ready-is-empty = -> q-is-empty ready
            has-waiters = -> map-count task-waiters > 0 or map-count sig-waiters > 0

            wake-waiters = tid -> do
                live-ids := set-disj tid live-ids
                match map-get tid task-waiters do
                    | Some ws -> do
                        task-waiters := map-dissoc tid task-waiters
                        push-ready-all ws
                    end
                    | None -> ()
                end
            end

            wake-signal = key wake-all-flag -> match map-get key sig-waiters do
                | None -> ()
                | Some ws -> if wake-all-flag do
                    sig-waiters := map-dissoc key sig-waiters
                    push-ready-all ws
                else
                    match ws do
                        | [] -> do
                            sig-waiters := map-dissoc key sig-waiters
                            ()
                        end
                        | [first-w, ..rest-w] -> do
                            if is-empty rest-w do
                                sig-waiters := map-dissoc key sig-waiters
                            else
                                sig-waiters := map-assoc key rest-w sig-waiters
                            end
                            push-ready first-w
                        end
                    end
                end
            end

            drain-cancel-loop = step -> match step do
                | Coop-Step-Done -> ()
                | Coop-Step-Aborted -> ()
                | Coop-Step-Fail err -> record-err err
                | Coop-Step-Yield k -> do
                    k coop-abort
                    drain-cancel-loop (take-step ())
                end
                | Coop-Step-Wait (_, k) -> do
                    k coop-abort
                    drain-cancel-loop (take-step ())
                end
                | Coop-Step-Park (_, k) -> do
                    k coop-abort
                    drain-cancel-loop (take-step ())
                end
                | Coop-Step-Fork (_, k) -> do
                    k coop-fork-abort
                    drain-cancel-loop (take-step ())
                end
                | Coop-Step-Cancel (_, k) -> do
                    k coop-abort
                    drain-cancel-loop (take-step ())
                end
                | Coop-Step-Wake (key, all, k) -> do
                    wake-signal key all
                    k coop-continue
                    drain-cancel-loop (take-step ())
                end
            end
            drain-cancel = step -> do
                handle (drain-cancel-loop step) with do
                    | raise :std/task-cancelled -> ()
                    | raise err -> record-err err
                end
                ;; Keep `drain-cancel`'s monomorphic row aligned with `scope-core` (`Condition`).
                when false do
                    raise ()
                end
            end

            extract-from-waiters = target-id wmap -> do
                mut hits = []
                mut kept-map = {}
                walk = entries -> match entries do
                    | [] -> ()
                    | [(wkey, wlist), ..more] -> do
                        kept-w = filter ((tid, _) -> tid != target-id) wlist
                        matched-w = filter ((tid, _) -> tid == target-id) wlist
                        hits := hits ++ matched-w
                        when (count kept-w > 0) do
                            kept-map := map-assoc wkey kept-w kept-map
                        end
                        walk more
                    end
                end
                walk (map-entries wmap)
                (kept-map, hits)
            end

            cancel-by-id = target-id -> if not (set-has target-id live-ids) do
                ()
            else
                q = ready
                ready := empty-ready
                hit-ready = filter ((tid, _) -> tid == target-id) (q-to-list q)
                ready := q-filter ((tid, _) -> tid != target-id) q

                (new-tw, hit-tw) = extract-from-waiters target-id task-waiters
                task-waiters := new-tw
                (new-sw, hit-sw) = extract-from-waiters target-id sig-waiters
                sig-waiters := new-sw

                run-cancels = items -> match items do
                    | [] -> ()
                    | [(_, k), ..more] -> do
                        k coop-abort
                        drain-cancel (take-step ())
                        run-cancels more
                    end
                end
                run-cancels hit-ready
                run-cancels hit-tw
                run-cancels hit-sw
                wake-waiters target-id
            end

            cancel-all = -> do
                drain-list = items -> match items do
                    | [] -> ()
                    | [(tid, k), ..more] -> do
                        k coop-abort
                        drain-cancel (take-step ())
                        live-ids := set-disj tid live-ids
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
                drain-until-empty = -> if ready-is-empty () and not (has-waiters ()) do
                    ()
                else
                    pending-ready = ready
                    ready := empty-ready
                    drain-list (q-to-list pending-ready)

                    pending-tw = map-vals task-waiters
                    task-waiters := {}
                    drain-groups pending-tw

                    pending-sw = map-vals sig-waiters
                    sig-waiters := {}
                    drain-groups pending-sw
                    drain-until-empty ()
                end
                drain-until-empty ()
            end

            handle-step = cur-id step -> if root-cancelled do
                drain-cancel step
                wake-waiters cur-id
                cancel-all ()
            else
                match step do
                    | Coop-Step-Done -> wake-waiters cur-id
                    | Coop-Step-Aborted -> if cur-id == 0 do
                        root-cancelled := true
                        wake-waiters cur-id
                        cancel-all ()
                    else
                        wake-waiters cur-id
                    end
                    | Coop-Step-Fail err -> do
                        live-ids := set-disj cur-id live-ids
                        record-err err
                        cancel-all ()
                    end
                    | Coop-Step-Yield k -> push-ready (cur-id, k)
                    | Coop-Step-Fork (child-spec, k-id) -> do
                        child-id = next-id
                        next-id := next-id + 1
                        live-ids := set-conj child-id live-ids
                        push-ready (child-id, sig -> match sig do
                            | Coop-Continue -> run-task child-spec
                            | Coop-Abort -> do
                                step-slot := Coop-Step-Aborted
                                ()
                            end
                            | Coop-Foreign -> do
                                step-slot := Coop-Step-Aborted
                                ()
                            end
                        end)
                        k-id (Coop-Fork-Ok child-id)
                        handle-step cur-id (take-step ())
                    end
                    | Coop-Step-Wait (target-id, k) -> if not (set-has target-id live-ids) do
                        k coop-continue
                        handle-step cur-id (take-step ())
                    else
                        existing = match map-get target-id task-waiters do
                            | Some ws -> ws
                            | None -> []
                        end
                        task-waiters := map-assoc target-id [..existing, (cur-id, k)] task-waiters
                        ()
                    end
                    | Coop-Step-Cancel (target-id, k-sig) -> if target-id == cur-id do
                        when (cur-id == 0) do
                            root-cancelled := true
                        end
                        k-sig coop-abort
                        drain-cancel (take-step ())
                        wake-waiters cur-id
                        when (cur-id == 0) do
                            cancel-all ()
                        end
                    else if target-id == 0 do
                        root-cancelled := true
                        cancel-by-id 0
                        k-sig coop-abort
                        drain-cancel (take-step ())
                        wake-waiters cur-id
                        cancel-all ()
                    else
                        cancel-by-id target-id
                        k-sig coop-continue
                        handle-step cur-id (take-step ())
                    end
                    | Coop-Step-Park (key, k) -> do
                        existing = match map-get key sig-waiters do
                            | Some ws -> ws
                            | None -> []
                        end
                        sig-waiters := map-assoc key [..existing, (cur-id, k)] sig-waiters
                        ()
                    end
                    | Coop-Step-Wake (key, wake-all-flag, k-unit) -> do
                        wake-signal key wake-all-flag
                        k-unit coop-continue
                        handle-step cur-id (take-step ())
                    end
                end
            end

            sched-loop = -> match pop-ready () do
                | None -> if has-waiters () do
                    cancel-all ()
                    raise :std/scope-deadlock (Cond-Msg {
                        message = "All remaining tasks in `scope` are mutually blocked on `await` or queues",
                    })
                else
                    ()
                end
                | Some (cur-id, k) -> do
                    when is-sub do
                        handle (on-tick ()) with k-sub do
                            | raise :std/task-cancelled -> do
                                root-cancelled := true
                                push-ready (cur-id, k)
                                cancel-all ()
                                k-sub.decline ()
                            end
                            | raise _ -> do
                                push-ready (cur-id, k)
                                cancel-all ()
                                k-sub.decline ()
                            end
                        end
                    end
                    k coop-continue
                    handle-step cur-id (take-step ())
                    sched-loop ()
                end
            end

            sched-loop ()
            scope-closed := true

            match first-err do
                | Some err -> raise err
                | None -> if root-cancelled do
                    raise :std/task-cancelled
                else
                    match root-result do
                        | Some val -> val
                        | None -> raise :std/scope-aborted (Cond-Msg {
                            message = "Structured `scope` exited without producing a value",
                        })
                    end
                end
            end
        end

        ;;; Lexically scoped structured concurrency nursery (Trio ethos).
        ;;; - No child task can outlive `scope`.
        ;;; - If any task raises an unhandled condition, all remaining siblings are
        ;;;   cancelled (running their `defer` cleanups LIFO) before re-raising the error.
        ;;; - Mutual `await` or empty-queue cycles raise `:std/scope-deadlock` after running all `defer`s.
        scope :: (Coop-Scope[() -> () can (Condition, Coop-Protocol, ..e), () -> () can (Condition, Coop-Protocol, ..e), (not Never) -> () can (Condition, Coop-Protocol, ..e)] -> a can (Condition, Coop-Protocol, ..e)) -> a can (Condition, ..e)
        scope = body -> handle (scope-core false (-> ()) body) with do
            | protocol.Coop-Yield _ -> raise :std/scope-closed (Cond-Msg {
                message = "Cannot use a foreign or closed `std.concurrency` scope handle",
            })
            | protocol.Coop-Fork _ -> raise :std/scope-closed (Cond-Msg {
                message = "Cannot use a foreign or closed `std.concurrency` scope handle",
            })
            | protocol.Coop-Wait _ -> raise :std/scope-closed (Cond-Msg {
                message = "Cannot use a foreign or closed `std.concurrency` scope handle",
            })
            | protocol.Coop-Cancel _ -> raise :std/scope-closed (Cond-Msg {
                message = "Cannot use a foreign or closed `std.concurrency` scope handle",
            })
            | protocol.Coop-Park _ -> raise :std/scope-closed (Cond-Msg {
                message = "Cannot use a foreign or closed `std.concurrency` scope handle",
            })
            | protocol.Coop-Wake _ -> raise :std/scope-closed (Cond-Msg {
                message = "Cannot use a foreign or closed `std.concurrency` scope handle",
            })
            | protocol.Coop-Check _ -> raise :std/scope-closed (Cond-Msg {
                message = "Cannot use a foreign or closed `std.concurrency` scope handle",
            })
        end

        ;;; Nested child nursery inside `parent-s`: interleaves cooperatively with
        ;;; sibling tasks in `parent-s` and cancels its entire child subtree LIFO
        ;;; if the enclosing task in `parent-s` is cancelled.
        sub-scope :: { yield :: () -> () can (Condition, Coop-Protocol, ..e), .. } -> (Coop-Scope[() -> () can (Condition, Coop-Protocol, ..e), () -> () can (Condition, Coop-Protocol, ..e), (not Never) -> () can (Condition, Coop-Protocol, ..e)] -> a can (Condition, Coop-Protocol, ..e)) -> a can (Condition, Coop-Protocol, ..e)
        sub-scope = parent-s body -> scope-core true (-> yield parent-s) body

        ;;; Runs a list of concurrent branches in isolated nested `sub-scope`s,
        ;;; returning the first result produced and cleanly cancelling all losing
        ;;; branches (together with any child tasks they spawned, firing all `defer`s LIFO).
        race-all :: List[Coop-Scope[() -> () can (Condition, Coop-Protocol, ..e), () -> () can (Condition, Coop-Protocol, ..e), (not Never) -> () can (Condition, Coop-Protocol, ..e)] -> a can (Condition, Coop-Protocol, ..e)] -> a can (Condition, ..e)
        race-all = branches -> if is-empty branches do
            raise :std/race-empty (Cond-Msg {
                message = "`race-all` requires at least one branch",
            })
        else
            scope (s -> do
                total = count branches
                done-sig = s.new-signal ()
                mut winner = None
                mut cancelled-count = 0
                mut task-ids = []

                cancel-others = my-idx -> do
                    walk = i ids -> match ids do
                        | [] -> ()
                        | [tid, ..rest] -> do
                            when (i != my-idx and tid >= 0) do
                                s.cancel tid
                            end
                            walk (i + 1) rest
                        end
                    end
                    walk 0 task-ids
                end

                run-branch = idx branch-fn -> handle do
                    val = sub-scope s branch-fn
                    match winner do
                        | None -> do
                            winner := Some val
                            s.wake-all done-sig
                            cancel-others idx
                        end
                        | Some _ -> ()
                    end
                    ()
                end with k do
                    | raise :std/task-cancelled -> do
                        cancelled-count := cancelled-count + 1
                        when (cancelled-count >= total) do
                            s.wake-all done-sig
                        end
                        k.decline ()
                    end
                    | raise _ -> match winner do
                        | Some _ -> ()
                        | None -> k.decline ()
                    end
                end

                spawn-all = idx remaining acc-handles acc-ids -> match remaining do
                    | [] -> (acc-handles, acc-ids)
                    | [bfn, ..more] -> do
                        th = fork s (-> run-branch idx bfn)
                        spawn-all (idx + 1) more [..acc-handles, th] [..acc-ids, th.id]
                    end
                end
                (handles, ids) = spawn-all 0 branches [] []
                task-ids := ids

                cancel-all-handles = hs -> match hs do
                    | [] -> ()
                    | [h, ..more] -> do
                        cancel-task s h
                        cancel-all-handles more
                    end
                end

                wait-winner = -> match winner do
                    | Some val -> do
                        cancel-all-handles handles
                        val
                    end
                    | None -> if cancelled-count >= total do
                        raise :std/task-cancelled
                    else
                        s.park done-sig
                        wait-winner ()
                    end
                end
                wait-winner ()
            end)
        end

        ;;; Runs two scoped tasks concurrently in isolated nested `sub-scope`s,
        ;;; returning the first value produced and cleanly cancelling the slower task
        ;;; along with any child tasks it spawned.
        race :: (Coop-Scope[() -> () can (Condition, Coop-Protocol, ..e), () -> () can (Condition, Coop-Protocol, ..e), (not Never) -> () can (Condition, Coop-Protocol, ..e)] -> a can (Condition, Coop-Protocol, ..e)) -> (Coop-Scope[() -> () can (Condition, Coop-Protocol, ..e), () -> () can (Condition, Coop-Protocol, ..e), (not Never) -> () can (Condition, Coop-Protocol, ..e)] -> a can (Condition, Coop-Protocol, ..e)) -> a can (Condition, ..e)
        race = fn-a fn-b -> race-all [fn-a, fn-b]

        ;;; Bounded cooperative backpressure queue scoped to nursery `s`, using real
        ;;; parked waiter lists, waiter-count fast paths (zero wake overhead when no
        ;;; peer is parked), cancel-wakeup guards preventing lost wakeups, and
        ;;; `std.queue`'s two-slice Perceus FIFO buffer for O(1) amortized `send`
        ;;; and `recv`.
        make-queue :: { check :: () -> () can e, new-signal :: () -> sig can e1, park :: sig -> r can e, wake :: sig -> () can e, wake-all :: sig -> () can e, .. } -> Int -> Async-Queue[a -> () can (raise :std/queue-closed, raise :std/scope-closed, raise :std/task-cancelled, ..e), () -> Option[a] can (raise :std/queue-closed, raise :std/scope-closed, raise :std/task-cancelled, ..e), () -> () can (raise :std/queue-closed, raise :std/scope-closed, raise :std/task-cancelled, ..e), a -> Bool can (raise :std/queue-closed, raise :std/scope-closed, raise :std/task-cancelled, ..e), () -> Option[a] can (raise :std/queue-closed, raise :std/scope-closed, raise :std/task-cancelled, ..e)] can e1
        make-queue = s capacity -> do
            cap = max 1 capacity
            s-check = s.check
            s-park = s.park
            s-wake = s.wake
            s-wake-all = s.wake-all
            not-full = s.new-signal ()
            not-empty = s.new-signal ()
            empty-buf = q-empty ()
            mut buf = empty-buf
            mut len = 0
            mut closed = false
            mut waiters-send = 0
            mut pending-wake-send = 0
            mut waiters-recv = 0
            mut pending-wake-recv = 0

            wake-one-recv = -> when (waiters-recv > pending-wake-recv) do
                pending-wake-recv := pending-wake-recv + 1
                s-wake not-empty
            end

            wake-one-send = -> when (waiters-send > pending-wake-send) do
                pending-wake-send := pending-wake-send + 1
                s-wake not-full
            end

            enqueue = item -> do
                q = buf
                buf := empty-buf
                buf := q-push item q
                len := len + 1
                wake-one-recv ()
                ()
            end

            dequeue = -> do
                q = buf
                buf := empty-buf
                match q-pop q do
                    | Some (item, next-q) -> do
                        buf := next-q
                        len := len - 1
                        wake-one-send ()
                        Some item
                    end
                    | None -> None
                end
            end

            send-loop = item -> if closed do
                raise :std/queue-closed (Cond-Msg {
                    message = "Cannot send to a closed queue",
                })
            else if len < cap do
                enqueue item
            else
                waiters-send := waiters-send + 1
                handle do
                    s-park not-full
                    waiters-send := waiters-send - 1
                    when (pending-wake-send > 0) do
                        pending-wake-send := pending-wake-send - 1
                    end
                end with k do
                    | raise :std/task-cancelled -> do
                        waiters-send := waiters-send - 1
                        when (pending-wake-send > 0) do
                            pending-wake-send := pending-wake-send - 1
                        end
                        when (len < cap) do
                            wake-one-send ()
                        end
                        k.decline ()
                    end
                    | raise :std/scope-closed -> do
                        waiters-send := waiters-send - 1
                        k.decline ()
                    end
                end
                send-loop item
            end

            recv-loop = -> match dequeue () do
                | Some item -> Some item
                | None -> if closed do
                    None
                else
                    waiters-recv := waiters-recv + 1
                    handle do
                        s-park not-empty
                        waiters-recv := waiters-recv - 1
                        when (pending-wake-recv > 0) do
                            pending-wake-recv := pending-wake-recv - 1
                        end
                    end with k do
                        | raise :std/task-cancelled -> do
                            waiters-recv := waiters-recv - 1
                            when (pending-wake-recv > 0) do
                                pending-wake-recv := pending-wake-recv - 1
                            end
                            when (len > 0) do
                                wake-one-recv ()
                            end
                            k.decline ()
                        end
                        | raise :std/scope-closed -> do
                            waiters-recv := waiters-recv - 1
                            k.decline ()
                        end
                    end
                    recv-loop ()
                end
            end

            Async-Queue {
                send = item -> if closed do
                    s-check ()
                    raise :std/queue-closed (Cond-Msg {
                        message = "Cannot send to a closed queue",
                    })
                else if len < cap do
                    if waiters-recv > pending-wake-recv do
                        s-wake not-empty
                        pending-wake-recv := pending-wake-recv + 1
                    else
                        s-check ()
                    end
                    q = buf
                    buf := empty-buf
                    buf := q-push item q
                    len := len + 1
                    ()
                else
                    send-loop item
                end,
                recv = -> if len > 0 do
                    if waiters-send > pending-wake-send do
                        s-wake not-full
                        pending-wake-send := pending-wake-send + 1
                    else
                        s-check ()
                    end
                    q = buf
                    buf := empty-buf
                    match q-pop q do
                        | Some (item, next-q) -> do
                            buf := next-q
                            len := len - 1
                            Some item
                        end
                        | None -> None
                    end
                else if closed do
                    s-check ()
                    None
                else
                    recv-loop ()
                end,
                close = -> do
                    s-check ()
                    closed := true
                    when (waiters-recv > 0) do
                        pending-wake-recv := waiters-recv
                        s-wake-all not-empty
                    end
                    when (waiters-send > 0) do
                        pending-wake-send := waiters-send
                        s-wake-all not-full
                    end
                    ()
                end,
                try-send = item -> do
                    s-check ()
                    if closed or len >= cap do
                        false
                    else
                        enqueue item
                        true
                    end
                end,
                try-recv = -> do
                    s-check ()
                    dequeue ()
                end,
            }
        end

        ;;; Non-blocking send on queue `q`: returns `true` if enqueued, `false` if full or closed.
        try-send :: { try-send :: a -> r can e, .. } -> a -> r can e
        try-send = q item -> q.try-send item

        ;;; Non-blocking receive on queue `q`: returns `Some item` if ready, `None` if empty.
        try-recv :: { try-recv :: () -> r can e, .. } -> r can e
        try-recv = q -> q.try-recv ()
    end
end
