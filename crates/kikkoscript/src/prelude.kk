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

option-and-then = (transform, opt) -> match opt {
    | Some inner -> transform inner
    | None       -> None
}

map-ok = (transform, res) -> match res {
    | Ok inner   -> Ok (transform inner)
    | Err reason -> Err reason
}

result-and-then = (transform, res) -> match res {
    | Ok inner   -> transform inner
    | Err reason -> Err reason
}

# Stable pure O(N log N) merge sort parameterized by a `<=` predicate `(a, a) -> Bool`.
list-sort-by = (lte, coll) -> {
    merge = (xs, ys, acc) -> match (xs, ys) {
        | ([], _)                -> acc + ys
        | (_, [])                -> acc + xs
        | ([x, ..rx], [y, ..ry]) -> if lte (x, y) {
            merge (rx, ys, [..acc, x])
        } else {
            merge (xs, ry, [..acc, y])
        }
    }
    sort = items -> {
        n = count items
        if n <= 1 {
            items
        } else {
            mid = n / 2
            merge (sort (take (mid, items)), sort (drop (mid, items)), [])
        }
    }
    sort coll
}

# Stable ascending sort over numeric lists (`Num a => [a] -> [a]`).
list-sort = coll -> list-sort-by ((a, b) -> a <= b, coll)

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

map-map = (transform, coll) -> map-from (map ((key, value) -> (key, transform value), map-entries coll))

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

# --- Capability-Gated Subprocess Shell & Exec Effects ------------------------
# Core KikkoScript is `#![no_std]` with zero ambient OS access. `Qx{...}` and
# `QQx{...}` desugar into `Exec-Shell`, which remains sealed in `Host::sandbox`
# unless explicitly granted via `Host::with_shell()` or mocked with `handle`.

effect Exec-Shell
effect Exec

# POSIX-safe single-quoting helper used automatically by `QQx{...}` splices so
# interpolated values cannot inject shell metacharacters.
__shell-quote = raw -> "'" + str-replace (raw, "'", "'\\''") + "'"

# --- Composable Record Grammars & Pure `Actions` Reduction -------------------
# Structured parse tree node returned by `grammar-parse-tree`.
type Parse-Node =
    | Parse-Node {
        rule: String,
        text: String,
        start: Int,
        end: Int,
        captures: Map String String,
        children: [Parse-Node],
    }

# Pure KikkoScript corollary to Raku `Actions`: runs a record of pure
# rule-reduction functions bottom-up over the matched `Parse-Node` tree.
# Each action receives `{ rule, text, start, end, captures, made }` where
# `made: Map String [a]` collects already-reduced child values by rule name.
grammar-parse-with = (grammar, start-rule, input, actions, fallback) -> {
    action-map = record-to-map actions
    reduce-node = node -> match node {
        | Parse-Node info -> {
            mut made = map-empty ()
            walk-kids = kids -> match kids {
                | [] -> ()
                | [kid, ..rest-kids] -> {
                    kid-rule = match kid { | Parse-Node kr -> kr.rule }
                    kid-val = reduce-node kid
                    prev = match map-get (made, kid-rule) {
                        | Some vs -> vs
                        | None    -> []
                    }
                    made := map-assoc (made, kid-rule, [..prev, kid-val])
                    walk-kids rest-kids
                }
            }
            walk-kids info.children
            ctx = {
                rule: info.rule,
                text: info.text,
                start: info.start,
                end: info.end,
                captures: info.captures,
                made: made,
            }
            match map-get (action-map, info.rule) {
                | Some act -> act ctx
                | None     -> fallback ctx
            }
        }
    }
    match grammar-parse-tree (grammar, start-rule, input) {
        | Some root -> Some (reduce-node root)
        | None      -> None
    }
}


