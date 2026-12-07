# KikkoScript Standard Prelude
#
# Pure KikkoScript core library built on universal kebab-case naming,
# Clojure-inspired value semantics translated cleanly to ML, immutable data,
# hygienic token-tree macros, algebraic effects, and Lisp-grade conditions &
# restarts.

# --- Standard Hygienic Control & Logic Macros --------------------------------

macro when = [cond, body] -> Form [
    Iden "if", cond, body, Iden "else", Block [[Lit ()]],
]

macro unless = [cond, body] -> Form [
    Iden "if", cond, Block [[Lit ()]], Iden "else", body,
]

macro if-not = [cond, then-branch, else-branch] -> Form [
    Iden "if", cond, else-branch, Iden "else", then-branch,
]

macro and = [left, right] -> Form [
    Iden "if", left, Block [[right]], Iden "else", Block [[Lit False]],
]

macro or = [left, right] -> Form [
    Iden "if", left, Block [[Lit True]], Iden "else", Block [[right]],
]

# --- Core Value Combinators & Numeric Helpers --------------------------------

identity = value -> value

constantly = value -> _ -> value
const = constantly

not = flag -> if flag { False } else { True }

complement = pred -> value -> not (pred value)

comp = (outer, inner) -> value -> outer (inner value)
compose = comp

partial = (func, first-arg) -> second-arg -> func (first-arg, second-arg)

inc = n -> n + 1

dec = n -> n - 1

is-zero = n -> n == 0

is-even = n -> n % 2 == 0

is-odd = n -> n % 2 != 0

# --- Immutable Sequence Operations (Vaporized & Tail-Recursive) --------------

is-empty = coll -> match coll {
    | [] -> True
    | _  -> False
}

count = coll -> {
    go = (total, remaining) -> match remaining {
        | []               -> total
        | [_, ..tail-items] -> go (total + 1, tail-items)
    }
    go (0, coll)
}
length = count

reverse = coll -> list-reverse coll

reduce = (init, step, coll) -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> go (step (acc, item), tail-items)
    }
    go (init, coll)
}
fold = reduce

fold-right = (init, step, coll) -> match coll {
    | []                   -> init
    | [item, ..tail-items] -> step (item, fold-right (init, step, tail-items))
}

map = (transform, coll) -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> go ([..acc, transform item], tail-items)
    }
    go ([], coll)
}

filter = (pred, coll) -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> if pred item {
            go ([..acc, item], tail-items)
        } else {
            go (acc, tail-items)
        }
    }
    go ([], coll)
}

remove = (pred, coll) -> filter (complement pred, coll)

keep = (transform, coll) -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> match transform item {
            | Some kept -> go ([..acc, kept], tail-items)
            | None      -> go (acc, tail-items)
        }
    }
    go ([], coll)
}

mapcat = (transform, coll) -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> go (acc + transform item, tail-items)
    }
    go ([], coll)
}
flat-map = mapcat

concat = colls -> reduce ([], (acc, coll) -> acc + coll, colls)

interpose = (sep, coll) -> match coll {
    | []                         -> []
    | [first-item, ..rest-items] -> {
        go = (acc, remaining) -> match remaining {
            | []                   -> acc
            | [item, ..tail-items] -> go ([..acc, sep, item], tail-items)
        }
        go ([first-item], rest-items)
    }
}

some = (pred, coll) -> match coll {
    | []                   -> False
    | [item, ..tail-items] -> if pred item { True } else { some (pred, tail-items) }
}
any = some

every = (pred, coll) -> match coll {
    | []                   -> True
    | [item, ..tail-items] -> if pred item { every (pred, tail-items) } else { False }
}
all = every

find = (pred, coll) -> match coll {
    | []                   -> None
    | [item, ..tail-items] -> if pred item { Some item } else { find (pred, tail-items) }
}

take = (limit, coll) -> {
    go = (rem, acc, remaining) -> if rem <= 0 {
        acc
    } else {
        match remaining {
            | []                   -> acc
            | [item, ..tail-items] -> go (rem - 1, [..acc, item], tail-items)
        }
    }
    go (limit, [], coll)
}

drop = (limit, coll) -> if limit <= 0 {
    coll
} else {
    match coll {
        | []                -> []
        | [_, ..tail-items] -> drop (limit - 1, tail-items)
    }
}

range = (start, end) -> {
    go = (current, acc) -> if current >= end {
        acc
    } else {
        go (current + 1, [..acc, current])
    }
    go (start, [])
}

zip = (left, right) -> {
    go = (acc, left-rem, right-rem) -> match (left-rem, right-rem) {
        | ([left-item, ..left-tail], [right-item, ..right-tail]) ->
            go ([..acc, (left-item, right-item)], left-tail, right-tail)
        | _ -> acc
    }
    go ([], left, right)
}

sum = nums -> reduce (0, (acc, n) -> acc + n, nums)

product = nums -> reduce (1, (acc, n) -> acc * n, nums)

# --- Condition-First Partial Accessors (with Named Restarts) -----------------

first = coll -> restart (match coll {
    | [item, .._] -> item
    | []          -> raise (Empty-List {
        op: "first",
        message: "Cannot take `first` of an empty list",
    })
}) {
    | use-value value -> value
}
head = first

rest = coll -> restart (match coll {
    | [_, ..tail-items] -> tail-items
    | []                -> raise (Empty-List {
        op: "rest",
        message: "Cannot take `rest` of an empty list",
    })
}) {
    | use-value value -> value
}
tail = rest

nth = (index, coll) -> restart ({
    go = (remaining-idx, remaining) -> match remaining {
        | [] -> raise (Index-Out-Of-Bounds {
            index: index,
            message: "List index out of bounds",
        })
        | [item, ..tail-items] -> if remaining-idx == 0 {
            item
        } else {
            go (remaining-idx - 1, tail-items)
        }
    }
    if index < 0 {
        raise (Index-Out-Of-Bounds {
            index: index,
            message: "List index cannot be negative",
        })
    } else {
        go (index, coll)
    }
}) {
    | use-value value -> value
}
at = nth

# --- Option & Result Predicates & Helpers ------------------------------------

is-some = opt -> match opt {
    | Some _ -> True
    | None   -> False
}

is-none = opt -> match opt {
    | None   -> True
    | Some _ -> False
}

is-ok = res -> match res {
    | Ok _  -> True
    | Err _ -> False
}

is-err = res -> match res {
    | Err _ -> True
    | Ok _  -> False
}

unwrap-option = (fallback, opt) -> match opt {
    | Some inner -> inner
    | None       -> fallback
}

unwrap-ok = (fallback, res) -> match res {
    | Ok inner -> inner
    | Err _    -> fallback
}

unwrap-or = (fallback, value) -> match value {
    | Some inner -> inner
    | Ok inner   -> inner
    | _          -> fallback
}

unwrap = value -> restart (match value {
    | Some inner -> inner
    | Ok inner   -> inner
    | None       -> raise (Unwrap-None {
        message: "Called `unwrap` on `None`",
    })
    | Err reason -> raise (Unwrap-Err {
        error: reason,
        message: "Called `unwrap` on `Err`",
    })
}) {
    | use-value replacement -> replacement
}

map-option = (transform, opt) -> match opt {
    | Some inner -> Some (transform inner)
    | None       -> None
}

map-ok = (transform, res) -> match res {
    | Ok inner   -> Ok (transform inner)
    | Err reason -> Err reason
}

# --- Condition & Warning Combinators -----------------------------------------

# Runs `thunk ()`; if any condition is signaled, invokes its `use-value`
# restart with `fallback` when available, or returns `fallback` directly.
with-default = (fallback, thunk) -> handle (thunk ()) {
    | Condition _ -> if has-restart "use-value" {
        invoke-restart ("use-value", fallback)
    } else {
        fallback
    }
}

# Evaluates `thunk ()` and converts any signaled condition into `Err cond`.
try-condition = thunk -> handle (Ok (thunk ())) {
    | Condition cond -> Err cond
}

# Silences advisory warnings without interfering with serious conditions.
ignore-warnings = thunk -> handle (thunk ()) {
    | Warning _ -> resume ()
}

# Promotes every advisory `warn` into a serious `raise` condition.
strict-warnings = thunk -> handle (thunk ()) {
    | Warning warning -> raise warning
}

# Evaluates `thunk ()`, returning `(result, collected-warnings)`.
collect-warnings = thunk -> {
    mut collected = []
    result = handle (thunk ()) {
        | Warning warning -> {
            collected := collected + [warning]
            resume ()
        }
    }
    (result, collected)
}

# --- Pure Algebraic State Combinator -----------------------------------------

effect State-Get
effect State-Put

get-state = () -> State-Get ()
put-state = next-state -> State-Put next-state
modify-state = update -> State-Put (update (State-Get ()))

# Runs a pure stateful computation `(init, thunk)` with zero `mut` bindings,
# returning `(result, final-state)`.
run-state = (init, thunk) -> {
    runner = handle {
        result = thunk ()
        state -> (result, state)
    } {
        | State-Get ()         -> state -> (resume state) state
        | State-Put next-state -> _     -> (resume ()) next-state
    }
    runner init
}

# --- Immutable Map & Set Helpers ---------------------------------------------

map-get-or = (coll, key, fallback) -> unwrap-option (fallback, map-get (coll, key))

map-update = (coll, key, fallback, transform) ->
    map-assoc (coll, key, transform (map-get-or (coll, key, fallback)))

map-filter = (pred, coll) -> map-from (filter (pred, map-entries coll))

map-select-keys = (coll, keys) -> reduce (
    map-empty (),
    (acc, key) -> match map-get (coll, key) {
        | Some value -> map-assoc (acc, key, value)
        | None       -> acc
    },
    keys,
)

set-is-subset = (sub, sup) -> every (item -> set-has (sup, item), set-to-list sub)

# Data-driven boundary map selector (Clojure 1.13 `:select` / `:missing` / `:excess`):
# `spec` is `{ required: [k], defaults: Map k v }` and `coll` is `Map k v`.
# Returns `{ selected: Map k v, missing: [k], excess: Map k v }`.
select-map = (spec, coll) -> {
    default-keys = map-keys spec.defaults
    allowed = set-union (set-from spec.required, set-from default-keys)
    selected = reduce (
        spec.defaults,
        (acc, key) -> match map-get (coll, key) {
            | Some value -> map-assoc (acc, key, value)
            | None       -> acc
        },
        set-to-list allowed,
    )
    missing = filter (
        key -> not (map-has (selected, key)),
        spec.required,
    )
    excess = map-filter (
        (key, _) -> not (set-has (allowed, key)),
        coll,
    )
    { selected: selected, missing: missing, excess: excess }
}

# Data-driven open map selector (Clojure 1.13 `:all` / `:missing`):
# Retains every key in `coll`, fills absent defaults from `spec.defaults`, and
# lists any missing keys from `spec.required`.
select-all-map = (spec, coll) -> {
    merged = map-merge (spec.defaults, coll)
    missing = filter (
        key -> not (map-has (merged, key)),
        spec.required,
    )
    { selected: merged, missing: missing }
}

# --- Pure UTF-8 String Helpers -----------------------------------------------

str-is-empty = text -> str-len text == 0

str-lines = text -> if str-len text == 0 {
    []
} else {
    str-split (text, "\n")
}

str-words = text -> {
    go = (remaining, cur, acc) -> match remaining {
        | [] -> if str-len cur > 0 { [..acc, cur] } else { acc }
        | [ch, ..rest] -> if str-len (str-trim ch) == 0 {
            if str-len cur > 0 {
                go (rest, "", [..acc, cur])
            } else {
                go (rest, "", acc)
            }
        } else {
            go (rest, cur + ch, acc)
        }
    }
    go (str-chars text, "", [])
}

str-repeat = (text, count) -> {
    go = (remaining, acc) -> if remaining <= 0 {
        acc
    } else {
        go (remaining - 1, acc + text)
    }
    go (count, "")
}

# --- Condition-Powered Testing Assertions ------------------------------------

# Signals `Assertion-Failed` (with a `continue` restart) if `cond` is `False`.
assert = (cond, message) -> when (not cond) {
    restart (raise (Assertion-Failed { message: message })) {
        | continue _ -> ()
    }
}

# Signals `Assertion-Failed` with structured `actual` / `expected` fields when
# `actual != expected`.
assert-eq = (actual, expected) -> when (actual != expected) {
    restart (raise (Assertion-Failed {
        actual: actual,
        expected: expected,
        message: "Assertion failed: values are not equal",
    })) {
        | continue _ -> ()
    }
}

# Asserts that evaluating `thunk ()` signals a condition (useful for testing
# custom conditions and error paths).
assert-raises = (thunk, message) -> {
    mut caught = False
    handle {
        thunk ()
        ()
    } {
        | Condition _ -> {
            caught := True
            ()
        }
    }
    assert (caught, message)
}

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
