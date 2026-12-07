# KikkoScript Standard Concurrency Module (`std.concurrency`)
#
# Import with `use std.concurrency.{..}` or `use std.concurrency.{ scope, fork, await, yield, race, make-queue }`.

std = mod {
    concurrency = mod {
        # --- Structured Cooperative Concurrency (Zero-Opcode Algebraic Effects) ------
        #
        # Built strictly as a pure KikkoScript library on top of single-stack segmented
        # continuations (`handle`/`resume`) and LIFO `defer` cleanup — zero new VM
        # opcodes and zero Go keywords.

        type Coop-Sig =
            | Coop-Continue
            | Coop-Abort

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

        # Yields control to sibling tasks inside `s` (also a cancellation checkpoint
        # that unwinds nested `defer` cleanups in LIFO order when cancelled).
        yield = s -> s.yield ()

        # Spawns a typed concurrent task inside lexical nursery `s`. Different tasks in
        # the same `scope` may return completely different types.
        fork = (s, thunk) -> {
            mut slot = Task-Pending ()
            tid = s.spawn (() -> {
                handle {
                    res = thunk ()
                    slot := Task-Done res
                    ()
                } {
                    | Task-Cancelled () -> {
                        slot := Task-Cancelled-State ()
                        decline ()
                    }
                    | Condition err -> {
                        slot := Task-Failed err
                        decline ()
                    }
                }
            })
            { id: tid, read: () -> slot }
        }

        # Cooperatively waits for `task` to finish and returns its typed value.
        await = (s, task) -> {
            go = () -> match task.read () {
                | Task-Done val           -> val
                | Task-Failed err         -> raise err
                | Task-Cancelled-State () -> raise (Task-Cancelled ())
                | Task-Pending ()         -> {
                    s.wait task.id
                    # If the task finished/cancelled before its body ever started, its
                    # slot is still `Task-Pending ()` after `s.wait` unblocks.
                    match task.read () {
                        | Task-Pending () -> raise (Task-Cancelled ())
                        | _               -> go ()
                    }
                }
                | _ -> raise (Scope-Error {
                    message: "Unexpected internal task state in `await`",
                })
            }
            go ()
        }

        # Cooperatively cancels a running, queued, or waiting task inside `s`, firing
        # its `defer` cleanups in LIFO order. Calling `cancel-task` on the currently
        # executing task immediately aborts it via `Task-Cancelled ()`.
        cancel-task = (s, task) -> s.cancel task.id

        # Lexically scoped structured concurrency nursery (Trio ethos).
        # - No child task can outlive `scope`.
        # - If any task raises an unhandled condition, all remaining siblings are
        #   cancelled (running their `defer` cleanups LIFO) before re-raising the error.
        # - Mutual `await` or empty-queue cycles raise `Scope-Deadlock` after running all `defer`s.
        scope = body -> {
            effect Coop-Yield
            effect Coop-Fork
            effect Coop-Wait
            effect Coop-Cancel
            effect Coop-Park
            effect Coop-Wake

            run-task = thunk -> handle {
                handle {
                    thunk ()
                    Coop-Step-Done
                } {
                    | Task-Cancelled () -> Coop-Step-Aborted
                    | Condition err     -> Coop-Step-Fail err
                }
            } {
                | Coop-Yield ()        -> Coop-Step-Yield (sig -> resume sig)
                | Coop-Fork child      -> Coop-Step-Fork (child, tid -> resume tid)
                | Coop-Wait tid        -> Coop-Step-Wait (tid, sig -> resume sig)
                | Coop-Cancel tid      -> Coop-Step-Cancel (tid, sig -> resume sig)
                | Coop-Park key        -> Coop-Step-Park (key, sig -> resume sig)
                | Coop-Wake (key, all) -> Coop-Step-Wake (key, all, () -> resume ())
            }

            mut next-sig = -2
            s = {
                spawn: child -> Coop-Fork child,
                yield: () -> match Coop-Yield () {
                    | Coop-Continue -> ()
                    | Coop-Abort    -> raise (Task-Cancelled ())
                },
                wait: tid -> match Coop-Wait tid {
                    | Coop-Continue -> ()
                    | Coop-Abort    -> raise (Task-Cancelled ())
                },
                cancel: tid -> match Coop-Cancel tid {
                    | Coop-Continue -> ()
                    | Coop-Abort    -> raise (Task-Cancelled ())
                },
                new-signal: () -> {
                    sig-id = next-sig
                    next-sig := next-sig - 1
                    sig-id
                },
                park: key -> match Coop-Park key {
                    | Coop-Continue -> ()
                    | Coop-Abort    -> raise (Task-Cancelled ())
                },
                wake: key -> Coop-Wake (key, False),
                wake-all: key -> Coop-Wake (key, True),
            }

            mut root-result = None
            root-thunk = () -> {
                val = body s
                root-result := Some val
                ()
            }

            mut next-id = 1
            mut ready = [(0, sig -> match sig {
                | Coop-Continue -> run-task root-thunk
                | Coop-Abort    -> Coop-Step-Aborted
            })]
            mut waiters = map-empty ()
            # `-1` represents a task forked during cancellation teardown so awaiting it
            # unblocks immediately into `Task-Cancelled ()`.
            mut done-ids = set-conj (set-empty (), -1)
            mut first-err = None
            mut root-cancelled = False

            wake-waiters = tid -> {
                done-ids := set-conj (done-ids, tid)
                match map-get (waiters, tid) {
                    | Some ws -> {
                        waiters := map-dissoc (waiters, tid)
                        ready := ready + ws
                        ()
                    }
                    | None -> ()
                }
            }

            wake-signal = (key, wake-all-flag) -> match map-get (waiters, key) {
                | None -> ()
                | Some ws -> if wake-all-flag {
                    waiters := map-dissoc (waiters, key)
                    ready := ready + ws
                    ()
                } else {
                    match ws {
                        | [] -> {
                            waiters := map-dissoc (waiters, key)
                            ()
                        }
                        | [first-w, ..rest-w] -> {
                            if is-empty rest-w {
                                waiters := map-dissoc (waiters, key)
                            } else {
                                waiters := map-assoc (waiters, key, rest-w)
                            }
                            ready := [..ready, first-w]
                            ()
                        }
                    }
                }
            }

            drain-cancel-loop = step -> match step {
                | Coop-Step-Done               -> ()
                | Coop-Step-Aborted            -> ()
                | Coop-Step-Fail _             -> ()
                | Coop-Step-Yield k            -> drain-cancel-loop (k Coop-Abort)
                | Coop-Step-Wait (_, k)        -> drain-cancel-loop (k Coop-Abort)
                | Coop-Step-Park (_, k)        -> drain-cancel-loop (k Coop-Abort)
                | Coop-Step-Fork (_, k)        -> drain-cancel-loop (k (-1))
                | Coop-Step-Cancel (_, k)      -> drain-cancel-loop (k Coop-Abort)
                | Coop-Step-Wake (key, all, k) -> {
                    wake-signal (key, all)
                    drain-cancel-loop (k ())
                }
            }
            drain-cancel = step -> handle (drain-cancel-loop step) {
                | Task-Cancelled () -> ()
            }

            cancel-by-id = target-id -> if set-has (done-ids, target-id) {
                ()
            } else {
                kept-ready = filter ((tid, _) -> tid != target-id, ready)
                hit-ready = filter ((tid, _) -> tid == target-id, ready)
                ready := kept-ready

                mut hit-wait = []
                mut new-waiters = map-empty ()
                walk-waiters = entries -> match entries {
                    | [] -> ()
                    | [(wtid, wlist), ..more] -> {
                        kept-w = filter ((tid, _) -> tid != target-id, wlist)
                        matched-w = filter ((tid, _) -> tid == target-id, wlist)
                        hit-wait := hit-wait + matched-w
                        when (count kept-w > 0) {
                            new-waiters := map-assoc (new-waiters, wtid, kept-w)
                        }
                        walk-waiters more
                    }
                }
                walk-waiters (map-entries waiters)
                waiters := new-waiters

                run-cancels = items -> match items {
                    | [] -> ()
                    | [(_, k), ..more] -> {
                        drain-cancel (k Coop-Abort)
                        run-cancels more
                    }
                }
                run-cancels hit-ready
                run-cancels hit-wait
                wake-waiters target-id
            }

            cancel-all = () -> {
                drain-list = items -> match items {
                    | [] -> ()
                    | [(tid, k), ..more] -> {
                        drain-cancel (k Coop-Abort)
                        done-ids := set-conj (done-ids, tid)
                        drain-list more
                    }
                }
                drain-groups = groups -> match groups {
                    | [] -> ()
                    | [grp, ..more] -> {
                        drain-list grp
                        drain-groups more
                    }
                }
                # Loop until both `ready` and `waiters` are empty so any task woken
                # or enqueued during cancellation teardown is also cancelled.
                drain-until-empty = () -> if and (is-empty ready) (map-count waiters == 0) {
                    ()
                } else {
                    pending-ready = ready
                    ready := []
                    drain-list pending-ready

                    pending-waiter-groups = map-vals waiters
                    waiters := map-empty ()
                    drain-groups pending-waiter-groups
                    drain-until-empty ()
                }
                drain-until-empty ()
            }

            handle-step = (cur-id, step) -> match step {
                | Coop-Step-Done    -> wake-waiters cur-id
                | Coop-Step-Aborted -> if cur-id == 0 {
                    root-cancelled := True
                    wake-waiters cur-id
                    cancel-all ()
                } else {
                    wake-waiters cur-id
                }
                | Coop-Step-Fail err -> {
                    done-ids := set-conj (done-ids, cur-id)
                    match first-err {
                        | None   -> { first-err := Some err }
                        | Some _ -> ()
                    }
                    cancel-all ()
                }
                | Coop-Step-Yield k -> {
                    ready := [..ready, (cur-id, k)]
                    ()
                }
                | Coop-Step-Fork (child-thunk, k-id) -> {
                    child-id = next-id
                    next-id := next-id + 1
                    ready := [..ready, (child-id, sig -> match sig {
                        | Coop-Continue -> run-task child-thunk
                        | Coop-Abort    -> Coop-Step-Aborted
                    })]
                    handle-step (cur-id, k-id child-id)
                }
                | Coop-Step-Wait (target-id, k) -> if set-has (done-ids, target-id) {
                    handle-step (cur-id, k Coop-Continue)
                } else {
                    existing = match map-get (waiters, target-id) {
                        | Some ws -> ws
                        | None    -> []
                    }
                    waiters := map-assoc (waiters, target-id, [..existing, (cur-id, k)])
                    ()
                }
                | Coop-Step-Cancel (target-id, k-sig) -> if target-id == cur-id {
                    drain-cancel (k-sig Coop-Abort)
                    wake-waiters cur-id
                } else {
                    cancel-by-id target-id
                    handle-step (cur-id, k-sig Coop-Continue)
                }
                | Coop-Step-Park (key, k) -> {
                    existing = match map-get (waiters, key) {
                        | Some ws -> ws
                        | None    -> []
                    }
                    waiters := map-assoc (waiters, key, [..existing, (cur-id, k)])
                    ()
                }
                | Coop-Step-Wake (key, wake-all-flag, k-unit) -> {
                    wake-signal (key, wake-all-flag)
                    handle-step (cur-id, k-unit ())
                }
            }

            sched-loop = () -> match ready {
                | [] -> if map-count waiters > 0 {
                    cancel-all ()
                    raise (Scope-Deadlock {
                        message: "All remaining tasks in `scope` are mutually blocked on `await` or queues",
                    })
                } else {
                    ()
                }
                | [(cur-id, k), ..rest-ready] -> {
                    ready := rest-ready
                    handle-step (cur-id, k Coop-Continue)
                    sched-loop ()
                }
            }

            sched-loop ()

            match first-err {
                | Some err -> raise err
                | None     -> match root-result {
                    | Some val -> val
                    | None     -> if root-cancelled {
                        raise (Task-Cancelled ())
                    } else {
                        raise (Scope-Aborted {
                            message: "Structured `scope` exited without producing a value",
                        })
                    }
                }
            }
        }

        # Runs two scoped tasks concurrently in an isolated `scope`, returning the first
        # value produced and cleanly cancelling the slower task (firing its `defer`s LIFO).
        # Parks on a real waiter signal (zero busy-polling) and raises `Task-Cancelled ()`
        # if both branches cancel without producing a value.
        race = (fn-a, fn-b) -> scope (s -> {
            done-sig = s.new-signal ()
            mut winner = None
            mut cancelled-count = 0
            run-branch = branch-fn -> {
                handle {
                    val = branch-fn s
                    match winner {
                        | None -> {
                            winner := Some val
                            s.wake-all done-sig
                        }
                        | Some _ -> ()
                    }
                    ()
                } {
                    | Task-Cancelled () -> {
                        cancelled-count := cancelled-count + 1
                        when (cancelled-count >= 2) {
                            s.wake-all done-sig
                        }
                        decline ()
                    }
                }
            }
            t-a = fork (s, () -> run-branch fn-a)
            t-b = fork (s, () -> run-branch fn-b)
            wait-winner = () -> match winner {
                | Some val -> {
                    cancel-task (s, t-a)
                    cancel-task (s, t-b)
                    val
                }
                | None -> if cancelled-count >= 2 {
                    raise (Task-Cancelled ())
                } else {
                    s.park done-sig
                    wait-winner ()
                }
            }
            wait-winner ()
        })

        # Bounded cooperative backpressure queue scoped to nursery `s`, using real
        # parked waiter lists (zero busy-polling, automatic `Scope-Deadlock` detection).
        # - `send item` parks while full; raises `Queue-Closed` if closed.
        # - `recv ()` parks while empty; returns `Some item` or `None` once drained & closed.
        # - `close ()` marks the queue closed and wakes all waiting senders and receivers.
        make-queue = (s, capacity) -> {
            cap = max (1, capacity)
            not-full = s.new-signal ()
            not-empty = s.new-signal ()
            mut buf = []
            mut closed = False
            {
                send: item -> {
                    go = () -> if closed {
                        raise (Queue-Closed {
                            message: "Cannot send to a closed queue",
                        })
                    } else if count buf < cap {
                        buf := [..buf, item]
                        s.wake not-empty
                        ()
                    } else {
                        s.park not-full
                        go ()
                    }
                    go ()
                },
                recv: () -> {
                    go = () -> match buf {
                        | [item, ..rest-items] -> {
                            buf := rest-items
                            s.wake not-full
                            Some item
                        }
                        | [] -> if closed {
                            None
                        } else {
                            s.park not-empty
                            go ()
                        }
                    }
                    go ()
                },
                close: () -> {
                    closed := True
                    s.wake-all not-empty
                    s.wake-all not-full
                    ()
                },
            }
        }
    }
}
