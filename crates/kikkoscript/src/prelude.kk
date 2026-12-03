# KikkoScript Standard Prelude
#
# Pure KikkoScript core library built on kebab-case naming, immutable values,
# hygienic token-tree macros, algebraic effects, and Lisp-grade conditions &
# restarts.

# --- Standard Hygienic Control & Logic Macros --------------------------------

macro when = [cond, body] -> Form [
    Iden "if", cond, body, Iden "else", Block [[Lit ()]],
]

macro unless = [cond, body] -> Form [
    Iden "if", cond, Block [[Lit ()]], Iden "else", body,
]

macro and = [a, b] -> Form [
    Iden "if", a, Block [[b]], Iden "else", Block [[Lit False]],
]

macro or = [a, b] -> Form [
    Iden "if", a, Block [[Lit True]], Iden "else", Block [[b]],
]

# --- Core Combinators --------------------------------------------------------

identity = x -> x

const = x -> _ -> x

not = b -> if b { False } else { True }

compose = (f, g) -> x -> f (g x)

# --- Immutable List Operations (Tail-Recursive) ------------------------------

is-empty = xs -> match xs {
    | [] -> True
    | _  -> False
}

length = xs -> {
    go = (acc, rest) -> match rest {
        | []        -> acc
        | [_, ..tl] -> go (acc + 1, tl)
    }
    go (0, xs)
}

reverse = xs -> {
    go = (acc, rest) -> match rest {
        | []        -> acc
        | [h, ..tl] -> go ([h, ..acc], tl)
    }
    go ([], xs)
}

fold = (init, f, xs) -> {
    go = (acc, rest) -> match rest {
        | []        -> acc
        | [h, ..tl] -> go (f (acc, h), tl)
    }
    go (init, xs)
}

fold-right = (init, f, xs) -> match xs {
    | []        -> init
    | [h, ..tl] -> f (h, fold-right (init, f, tl))
}

map = (f, xs) -> {
    go = (acc, rest) -> match rest {
        | []        -> reverse acc
        | [h, ..tl] -> go ([f h, ..acc], tl)
    }
    go ([], xs)
}

filter = (pred, xs) -> {
    go = (acc, rest) -> match rest {
        | []        -> reverse acc
        | [h, ..tl] -> if pred h {
            go ([h, ..acc], tl)
        } else {
            go (acc, tl)
        }
    }
    go ([], xs)
}

flat-map = (f, xs) -> {
    go = (acc, rest) -> match rest {
        | []        -> acc
        | [h, ..tl] -> go (acc + f h, tl)
    }
    go ([], xs)
}

any = (pred, xs) -> match xs {
    | []        -> False
    | [h, ..tl] -> if pred h { True } else { any (pred, tl) }
}

all = (pred, xs) -> match xs {
    | []        -> True
    | [h, ..tl] -> if pred h { all (pred, tl) } else { False }
}

find = (pred, xs) -> match xs {
    | []        -> None
    | [h, ..tl] -> if pred h { Some h } else { find (pred, tl) }
}

take = (n, xs) -> {
    go = (rem, acc, rest) -> if rem <= 0 {
        reverse acc
    } else {
        match rest {
            | []        -> reverse acc
            | [h, ..tl] -> go (rem - 1, [h, ..acc], tl)
        }
    }
    go (n, [], xs)
}

drop = (n, xs) -> if n <= 0 {
    xs
} else {
    match xs {
        | []        -> []
        | [_, ..tl] -> drop (n - 1, tl)
    }
}

range = (start, end) -> {
    go = (cur, acc) -> if cur >= end {
        reverse acc
    } else {
        go (cur + 1, [cur, ..acc])
    }
    go (start, [])
}

zip = (xs, ys) -> {
    go = (acc, a, b) -> match (a, b) {
        | ([ha, ..ta], [hb, ..tb]) -> go ([(ha, hb), ..acc], ta, tb)
        | _                        -> reverse acc
    }
    go ([], xs, ys)
}

# --- Condition-First Partial Accessors (with Named Restarts) -----------------

head = xs -> restart (match xs {
    | [h, .._] -> h
    | []       -> raise (Empty-List {
        op: "head",
        message: "Cannot take `head` of an empty list",
    })
}) {
    | use-value v -> v
}

tail = xs -> restart (match xs {
    | [_, ..tl] -> tl
    | []        -> raise (Empty-List {
        op: "tail",
        message: "Cannot take `tail` of an empty list",
    })
}) {
    | use-value v -> v
}

at = (idx, xs) -> restart ({
    go = (i, rest) -> match rest {
        | []        -> raise (Index-Out-Of-Bounds {
            index: idx,
            message: "List index out of bounds",
        })
        | [h, ..tl] -> if i == 0 { h } else { go (i - 1, tl) }
    }
    if idx < 0 {
        raise (Index-Out-Of-Bounds {
            index: idx,
            message: "List index cannot be negative",
        })
    } else {
        go (idx, xs)
    }
}) {
    | use-value v -> v
}

# --- Option & Result Helpers -------------------------------------------------

unwrap-or = (fallback, val) -> match val {
    | Some v -> v
    | Ok v   -> v
    | _      -> fallback
}

unwrap = val -> restart (match val {
    | Some v -> v
    | Ok v   -> v
    | None   -> raise (Unwrap-None {
        message: "Called `unwrap` on `None`",
    })
    | Err e  -> raise (Unwrap-Err {
        error: e,
        message: "Called `unwrap` on `Err`",
    })
}) {
    | use-value v -> v
}

map-option = (f, opt) -> match opt {
    | Some v -> Some (f v)
    | None   -> None
}

map-ok = (f, res) -> match res {
    | Ok v  -> Ok (f v)
    | Err e -> Err e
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
    | Condition c -> Err c
}

# Silences advisory warnings without interfering with serious conditions.
ignore-warnings = thunk -> handle (thunk ()) {
    | Warning _ -> resume ()
}

# Promotes every advisory `warn` into a serious `raise` condition.
strict-warnings = thunk -> handle (thunk ()) {
    | Warning w -> raise w
}

# Evaluates `thunk ()`, returning `(result, collected-warnings)`.
collect-warnings = thunk -> {
    mut collected = []
    result = handle (thunk ()) {
        | Warning w -> {
            collected := collected + [w]
            resume ()
        }
    }
    (result, collected)
}

# --- Pure Algebraic State Combinator -----------------------------------------

effect State-Get
effect State-Put

get-state = () -> State-Get ()
put-state = s -> State-Put s
modify-state = f -> State-Put (f (State-Get ()))

# Runs a pure stateful computation `(init, thunk)` with zero `mut` bindings,
# returning `(result, final-state)`.
run-state = (init, thunk) -> {
    runner = handle {
        res = thunk ()
        s -> (res, s)
    } {
        | State-Get () -> s -> (resume s) s
        | State-Put s2 -> _ -> (resume ()) s2
    }
    runner init
}

# --- Condition-Powered Testing Assertions ------------------------------------

# Signals `Assertion-Failed` (with a `continue` restart) if `cond` is `False`.
assert = (cond, msg) -> when (not cond) {
    restart (raise (Assertion-Failed { message: msg })) {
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
assert-raises = (thunk, msg) -> {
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
    assert (caught, msg)
}

