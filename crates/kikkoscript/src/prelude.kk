;;;; KikkoScript Standard Prelude (`prelude.kk`).
;;;;
;;;; Pure zero-`mut` core library built on universal kebab-case naming,
;;;; ML-style currying (operation and config first, data subject last),
;;;; immutable data, hygienic token-tree macros, algebraic effects, and
;;;; Lisp-grade conditions & restarts.

; --- Core Nominal Algebraic Data Types & Records -----------------------------

;;; Optional value representing presence (`Some a`) or absence (`None`).
type Option a =
    | Some a
    | None

;;; Explicit success (`Ok a`) or failure (`Err e`) outcome.
type Result a e =
    | Ok a
    | Err e

;;; Condition payload carrying a human-readable message.
record Cond-Msg = {
    message :: String,
}

;;; Condition payload for partial collection operations (`first`, `rest`).
record Op-Cond = {
    op :: String,
    message :: String,
}

;;; Condition payload for out-of-bounds indexing (`nth`).
record Index-Cond = {
    index :: Int,
    message :: String,
}

;;; Condition payload for failed `unwrap` / `ok-unwrap` on `Err`.
record Unwrap-Err-Cond e = {
    error :: e,
    message :: String,
}

;;; Condition payload for failed `assert-eq` checks.
record Assert-Eq-Cond a = {
    actual :: a,
    expected :: a,
    message :: String,
}

;;; Condition payload raised when a `where` boundary contract fails.
record Contract-Fail a = {
    contract :: String,
    value :: a,
}

;;; Hygienic token-tree AST manipulated by compile-time `macro` functions.
type Token-Tree =
    | Block [[Token-Tree]]
    | Brace [[Token-Tree]]
    | Ns-Brace (String, [[Token-Tree]])
    | List [Token-Tree]
    | Set [Token-Tree]
    | Form [Token-Tree]
    | Iden String
    | Label String
    | Op String
    | Op-Prefix String
    | Op-Tight String
    | Op-Postfix String
    | Lit (Int | Float | Rat | String | Keyword | Bool | () | Regex)

; --- Standard Hygienic Control & Logic Macros --------------------------------

;;; Evaluates `body` when `cond` is `true`, otherwise yields `()`.
macro when = [cond, body] -> Form [
    Iden "if", cond, Iden "then", body, Iden "else", Lit (),
]

;;; Evaluates `body` when `cond` is `false`, otherwise yields `()`.
macro unless = [cond, body] -> Form [
    Iden "if", cond, Iden "then", Lit (), Iden "else", body,
]

;;; Inverted conditional expression: evaluates `then-branch` when `cond` is `false`.
macro if-not = [cond, then-branch, else-branch] -> Form [
    Iden "if", cond, Iden "then", else-branch, Iden "else", then-branch,
]

; --- Core Value Combinators & Numeric Helpers --------------------------------

;;; Returns `value` unchanged.
identity = value -> value

;;; Returns a function that ignores its argument and yields `value`.
constantly = value _ -> value

;;; Reverses the first two curried arguments of `func`.
flip = func first-arg second-arg -> func second-arg first-arg

;;; Boolean negation.
not = flag -> if flag then false else true

;;; Negates a predicate function (`complement pred value == not (pred value)`).
complement = pred value -> not (pred value)

;;; Function composition (`compose outer inner value == outer (inner value)`).
compose = outer inner value -> outer (inner value)

;;; Adds `1` to `n`.
inc = n -> n + 1

;;; Subtracts `1` from `n`.
dec = n -> n - 1

;;; Returns `true` when `n` is divisible by `2`.
is-even = n -> n % 2 == 0

;;; Returns `true` when `n` is not divisible by `2`.
is-odd = n -> n % 2 != 0

; --- Immutable Sequence Operations (Vaporized & Tail-Recursive) --------------

;;; Returns `true` when list `coll` has zero elements.
is-empty = coll -> match coll do
    | [] -> true
    | _ -> false
end

;;; Returns the length of list `coll` in O(1) time.
count = coll -> list-len coll

;;; Reverses list `coll` in O(N) time.
reverse = coll -> list-reverse coll

;;; Tail-recursive left fold over `coll` starting from `init`.
reduce = step init coll -> do
    go = (acc, remaining) -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> go (step acc item, tail-items)
    end
    go (init, coll)
end

;;; Tail-recursive right fold over `coll` starting from `init` (zero stack growth).
reduce-right = step init coll -> reduce (acc item -> step item acc) init (list-reverse coll)

;;; Maps `transform` over every element of `coll` in O(N) time.
map = transform coll -> do
    go = (acc, remaining) -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> go ([..acc, transform item], tail-items)
    end
    go ([], coll)
end

;;; Keeps only elements of `coll` satisfying `pred`.
filter = pred coll -> do
    go = (acc, remaining) -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> if pred item then
            go ([..acc, item], tail-items)
        else
            go (acc, tail-items)
    end
    go ([], coll)
end

;;; Removes elements of `coll` satisfying `pred`.
remove = pred coll -> filter (complement pred) coll

;;; Maps `transform :: a -> Option b` over `coll`, keeping `Some` payloads.
keep = transform coll -> do
    go = (acc, remaining) -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> match transform item do
            | Some kept -> go ([..acc, kept], tail-items)
            | None -> go (acc, tail-items)
        end
    end
    go ([], coll)
end

;;; Maps `transform :: a -> [b]` over `coll` and concatenates results.
flat-map = transform coll -> do
    go = (acc, remaining) -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> go (acc ++ transform item, tail-items)
    end
    go ([], coll)
end

;;; Concatenates a list of lists into a single list.
concat = colls -> reduce (acc coll -> acc ++ coll) [] colls

;;; Inserts `sep` between adjacent elements of `coll`.
interpose = sep coll -> match coll do
    | [] -> []
    | [first-item, ..rest-items] -> do
        go = (acc, remaining) -> match remaining do
            | [] -> acc
            | [item, ..tail-items] -> go ([..acc, sep, item], tail-items)
        end
        go ([first-item], rest-items)
    end
end

;;; Returns `true` if any element of `coll` satisfies `pred` (short-circuiting).
any = pred coll -> do
    go = remaining -> match remaining do
        | [] -> false
        | [item, ..tail-items] -> if pred item then true else go tail-items
    end
    go coll
end

;;; Returns `true` if every element of `coll` satisfies `pred` (short-circuiting).
all = pred coll -> do
    go = remaining -> match remaining do
        | [] -> true
        | [item, ..tail-items] -> if pred item then go tail-items else false
    end
    go coll
end

;;; Returns `Some item` for the first element matching `pred`, or `None`.
find = pred coll -> do
    go = remaining -> match remaining do
        | [] -> None
        | [item, ..tail-items] -> if pred item then Some item else go tail-items
    end
    go coll
end

;;; Returns the first `limit` elements of `coll`.
take = limit coll -> do
    go = (rem, acc, remaining) -> if rem <= 0 then
        acc
    else
        match remaining do
            | [] -> acc
            | [item, ..tail-items] -> go (rem - 1, [..acc, item], tail-items)
        end
    go (limit, [], coll)
end

;;; Drops the first `limit` elements of `coll`.
drop = limit coll -> do
    go = (rem, remaining) -> if rem <= 0 then
        remaining
    else
        match remaining do
            | [] -> []
            | [_, ..tail-items] -> go (rem - 1, tail-items)
        end
    go (limit, coll)
end

;;; Generates the half-open integer list `[start, start + 1, ..., stop - 1]`.
range = start stop -> do
    go = (current, acc) -> if current >= stop then
        acc
    else
        go (current + 1, [..acc, current])
    go (start, [])
end

;;; Pairs corresponding elements of `left` and `right`, stopping at the shorter list.
zip = left right -> do
    go = (acc, left-rem, right-rem) -> match (left-rem, right-rem) do
        | ([left-item, ..left-tail], [right-item, ..right-tail]) ->
            go ([..acc, (left-item, right-item)], left-tail, right-tail)
        | _ -> acc
    end
    go ([], left, right)
end

;;; Sums a list of integers (`0` for `[]`).
sum = nums -> reduce (acc n -> acc + n) 0 nums

;;; Multiplies a list of integers (`1` for `[]`).
product = nums -> reduce (acc n -> acc * n) 1 nums

; --- Condition-First Partial Accessors (with Named Restarts) -----------------

;;; Returns the first element of `coll`, raising `:std/empty-list` with `:use-value` restart if empty.
first = coll -> do
    on-restart do
        | :use-value value -> value
    end
    match coll do
        | [item, .._] -> item
        | [] -> raise :std/empty-list (Op-Cond {
            op = "first",
            message = "Cannot take `first` of an empty list",
        })
    end
end

;;; Returns all elements of `coll` after the first, raising `:std/empty-list` with `:use-value` restart if empty.
rest = coll -> do
    on-restart do
        | :use-value value -> value
    end
    match coll do
        | [_, ..tail-items] -> tail-items
        | [] -> raise :std/empty-list (Op-Cond {
            op = "rest",
            message = "Cannot take `rest` of an empty list",
        })
    end
end

;;; Returns the 0-based `index`-th element of `coll`, raising `:std/index-out-of-bounds` with `:use-value` restart.
nth = index coll -> do
    on-restart do
        | :use-value value -> value
    end
    go = (remaining-idx, remaining) -> match remaining do
        | [] -> raise :std/index-out-of-bounds (Index-Cond {
            index = index,
            message = "List index out of bounds",
        })
        | [item, ..tail-items] -> if remaining-idx == 0 then
            item
        else
            go (remaining-idx - 1, tail-items)
    end
    if index < 0 then
        raise :std/index-out-of-bounds (Index-Cond {
            index = index,
            message = "List index cannot be negative",
        })
    else
        go (index, coll)
end

; --- Option & Result Predicates & Helpers ------------------------------------

;;; Returns `true` when `opt` is `Some _`.
is-some = opt -> match opt do
    | Some _ -> true
    | None -> false
end

;;; Returns `true` when `opt` is `None`.
is-none = opt -> match opt do
    | None -> true
    | Some _ -> false
end

;;; Returns `true` when `res` is `Ok _`.
is-ok = res -> match res do
    | Ok _ -> true
    | Err _ -> false
end

;;; Returns `true` when `res` is `Err _`.
is-err = res -> match res do
    | Err _ -> true
    | Ok _ -> false
end

;;; Extracts the payload of `Some`, or returns `fallback` on `None`.
option-or = fallback opt -> match opt do
    | Some inner -> inner
    | None -> fallback
end

;;; Extracts the payload of `Ok`, or returns `fallback` on `Err`.
ok-or = fallback res -> match res do
    | Ok inner -> inner
    | Err _ -> fallback
end

;;; Unwraps `Some`, raising `:std/unwrap-none` with `:use-value` restart on `None`.
option-unwrap = opt -> do
    on-restart do
        | :use-value replacement -> replacement
    end
    match opt do
        | Some inner -> inner
        | None -> raise :std/unwrap-none (Cond-Msg {
            message = "Called `option-unwrap` on `None`",
        })
    end
end

;;; Unwraps `Ok`, raising `:std/unwrap-err` with `:use-value` restart on `Err`.
ok-unwrap = res -> do
    on-restart do
        | :use-value replacement -> replacement
    end
    match res do
        | Ok inner -> inner
        | Err reason -> raise :std/unwrap-err (Unwrap-Err-Cond {
            error = reason,
            message = "Called `ok-unwrap` on `Err`",
        })
    end
end

;;; Intersection-typed unwrap with fallback across both `Option a` and `Result a e`.
unwrap-or :: a -> ([&] (Option a -> a) (Result a e -> a))
unwrap-or = fallback value -> match value do
    | Some inner -> inner
    | Ok inner -> inner
    | None -> fallback
    | Err _ -> fallback
end

;;; Intersection-typed unwrap across `Option a` and `Result a e` with `:use-value` restart.
unwrap :: ([&] (Option a -> a can raise :std/unwrap-none) (Result a e -> a can raise :std/unwrap-err))
unwrap = value -> do
    on-restart do
        | :use-value replacement -> replacement
    end
    match value do
        | Some inner -> inner
        | Ok inner -> inner
        | None -> raise :std/unwrap-none (Cond-Msg {
            message = "Called `unwrap` on `None`",
        })
        | Err reason -> raise :std/unwrap-err (Unwrap-Err-Cond {
            error = reason,
            message = "Called `unwrap` on `Err`",
        })
    end
end

;;; Maps `transform` over the payload of `Some`, preserving `None`.
map-option = transform opt -> match opt do
    | Some inner -> Some (transform inner)
    | None -> None
end

;;; Flat-maps `transform :: a -> Option b` over `opt`.
option-and-then = transform opt -> match opt do
    | Some inner -> transform inner
    | None -> None
end

;;; Maps `transform` over the payload of `Ok`, preserving `Err`.
map-ok = transform res -> match res do
    | Ok inner -> Ok (transform inner)
    | Err reason -> Err reason
end

;;; Flat-maps `transform :: a -> Result b e` over `res`.
result-and-then = transform res -> match res do
    | Ok inner -> transform inner
    | Err reason -> Err reason
end

;;; Stable pure O(N log N) merge sort parameterized by a curried `<=` predicate `a -> a -> Bool`.
list-sort-by = lte coll -> do
    merge = (xs, ys, acc) -> match (xs, ys) do
        | ([], _) -> acc ++ ys
        | (_, []) -> acc ++ xs
        | ([x, ..rx], [y, ..ry]) -> if lte x y then
            merge (rx, ys, [..acc, x])
        else
            merge (xs, ry, [..acc, y])
    end
    sort = items -> do
        n = count items
        if n <= 1 then
            items
        else do
            mid = n / 2
            merge (sort (take mid items), sort (drop mid items), [])
        end
    end
    sort coll
end

;;; Stable ascending sort over numeric lists (`Num a => [a] -> [a]`).
list-sort = coll -> list-sort-by (a b -> a <= b) coll

; --- Condition & Warning Combinators -----------------------------------------

;;; Runs `thunk ()`; if any condition is signaled, invokes its `:use-value`
;;; restart with `fallback` when available, or returns `fallback` directly.
with-default = fallback thunk -> do
    on-raise err do
        | _ -> err.try-restart :use-value fallback fallback
    end
    thunk ()
end

;;; Evaluates `thunk ()` and converts any signaled condition into `Err cond`.
try-condition = thunk -> do
    on-raise do
        | cond -> Err cond
    end
    Ok (thunk ())
end

;;; Silences advisory warnings without interfering with serious conditions.
ignore-warnings = thunk -> do
    on-warn w do
        | _ -> w.resume ()
    end
    thunk ()
end

;;; Promotes every advisory `warn` into a serious `raise` condition.
strict-warnings = thunk -> do
    on-warn do
        | warning -> raise warning
    end
    thunk ()
end

;;; Composes an inner handler with an outer handler in data-last pipeline order:
;;; `inner |> then-handle outer` runs a thunk inside `inner`, wrapped by `outer`.
then-handle = outer inner thunk -> outer (-> inner thunk)

;;; Evaluates `thunk ()`, returning `(result, collected-warnings)` purely with
;;; zero mutable variables via delimited-continuation state passing.
collect-warnings = thunk -> do
    runner = do
        on-warn w do
            | warning -> acc -> (w.resume ()) [..acc, warning]
        end
        val = thunk ()
        acc -> (val, acc)
    end
    runner []
end

; --- Pure Algebraic State Combinator -----------------------------------------

effect State-Get
effect State-Put

;;; Reads the current state value inside `run-state`.
get-state = -> State-Get ()
;;; Replaces the current state value inside `run-state`.
put-state = next-state -> State-Put next-state
;;; Transforms the current state value inside `run-state` via `update`.
modify-state = update -> State-Put (update (State-Get ()))

;;; Runs a pure stateful computation `run-state init thunk` with zero `mut`
;;; bindings, returning `(result, final-state)`.
run-state = init thunk -> do
    runner = do
        on-effect k do
            | State-Get () -> state -> (k.resume state) state
            | State-Put next-state -> _ -> (k.resume ()) next-state
        end
        result = thunk ()
        state -> (result, state)
    end
    runner init
end

; --- Immutable Map & Set Helpers ---------------------------------------------

;;; Looks up `key` in `coll`, returning `fallback` when absent.
map-get-or = key fallback coll -> option-or fallback (map-get key coll)

;;; Updates `key` in `coll` by applying `transform` to its current value (or `fallback`).
map-update = key fallback transform coll ->
    map-assoc key (transform (map-get-or key fallback coll)) coll

;;; Filters map entries by `pred key value`.
map-filter = pred coll -> map-from (filter ((key, value) -> pred key value) (map-entries coll))

;;; Maps `transform key value` over every value in `coll`, preserving keys.
map-map = transform coll -> map-from (map ((key, value) -> (key, transform value)) (map-entries coll))

;;; Returns a new map containing only keys from `keys` that exist in `coll`.
map-select-keys = keys coll -> reduce (
    acc key -> match map-get key coll do
        | Some value -> map-assoc key value acc
        | None -> acc
    end
) {} keys

;;; Returns `true` when every element of `candidate` is in `superset`
;;; (`candidate |> set-is-subset superset`).
set-is-subset = superset candidate -> all (item -> set-has item superset) (set-to-list candidate)

; --- Pure UTF-8 String Helpers & Static `To-String` Trait --------------------

;;; Returns `true` when `text` has zero Unicode scalar values.
str-is-empty = text -> str-len text == 0

;;; Splits `text` into lines, normalizing `\r\n` to `\n` and returning `[]` for `""`.
str-lines = text -> if str-len text == 0 then [] else str-split "\n" (str-replace "\r\n" "\n" text)

;;; Static user-facing string conversion trait used by string interpolation
;;; (`"${expr}"`), `std.io` (`print`/`println`), and `std.fmt`.
;;; Implement `impl To-String for My-Type do to-string = ... end` for custom types;
;;; sealed `opaque` types refuse interpolation and `to-string` unless explicitly implemented.
;;; For universal bounded diagnostic/debug rendering, use `inspect`.
trait To-String a = do
    to-string :: a -> String
end

impl To-String for () do
    to-string = _ -> "()"
end

impl To-String for Bool do
    to-string = b -> if b then "true" else "false"
end

impl To-String for Int do
    to-string = n -> __prim-to-string n
end

impl To-String for Float do
    to-string = x -> __prim-to-string x
end

impl To-String for Rat do
    to-string = r -> __prim-to-string r
end

impl To-String for String do
    to-string = s -> s
end

impl To-String for Keyword do
    to-string = k -> __prim-to-string k
end

impl To-String for Bytes do
    to-string = b -> __prim-to-string b
end

impl To-String for [a] where To-String a do
    to-string = xs -> "[" ~ str-join ", " (map to-string xs) ~ "]"
end

impl To-String for Option a where To-String a do
    to-string = opt -> match opt do
        | Some x -> "Some " ~ to-string x
        | None -> "None"
    end
end

impl To-String for Result a e where (To-String a, To-String e) do
    to-string = res -> match res do
        | Ok x -> "Ok " ~ to-string x
        | Err err -> "Err " ~ to-string err
    end
end

impl To-String for Set a where To-String a do
    to-string = s -> "#{" ~ str-join ", " (map to-string (set-to-list s)) ~ "}"
end

impl To-String for Map k v where (To-String k, To-String v) do
    to-string = m -> do
        entries = map-entries m
        if is-empty entries then
            "{}"
        else
            "{ " ~ str-join ", " (map ((k, v) -> to-string k ~ " " ~ to-string v) entries) ~ " }"
    end
end

impl To-String for (a, b) where (To-String a, To-String b) do
    to-string = (x, y) -> "(" ~ to-string x ~ ", " ~ to-string y ~ ")"
end

impl To-String for (a, b, c) where (To-String a, To-String b, To-String c) do
    to-string = (x, y, z) -> "(" ~ to-string x ~ ", " ~ to-string y ~ ", " ~ to-string z ~ ")"
end

impl To-String for (a, b, c, d) where (To-String a, To-String b, To-String c, To-String d) do
    to-string = (w, x, y, z) -> "(" ~ to-string w ~ ", " ~ to-string x ~ ", " ~ to-string y ~ ", " ~ to-string z ~ ")"
end

; --- Condition-Powered Testing Assertions ------------------------------------

;;; Signals `:std/assertion-failed` (with a `:continue` restart) if `cond` is `false`.
assert = cond message -> when (not cond) do
    on-restart do
        | :continue -> ()
    end
    raise :std/assertion-failed (Cond-Msg { message = message })
end

;;; Signals `:std/assertion-failed` with structured `actual` / `expected` fields when
;;; `actual != expected`.
assert-eq = actual expected -> when (actual != expected) do
    on-restart do
        | :continue -> ()
    end
    raise :std/assertion-failed (Assert-Eq-Cond {
        actual = actual,
        expected = expected,
        message = "Assertion failed: values are not equal",
    })
end

;;; Asserts that evaluating `thunk ()` signals a condition (useful for testing
;;; custom conditions and error paths).
assert-raises = thunk message -> do
    caught = do
        on-raise do
            | _ -> true
        end
        thunk ()
        false
    end
    assert caught message
end

; --- Capability-Gated Subprocess & Standard Library Modules ------------------
; Core KikkoScript is `#![no_std]` with zero ambient OS access. `Exec-Shell`
; and `Exec` stay sealed by default unless granted on `Host` or `kk run`.
; Domain-specific effects and helpers live in lazy `std.*` modules:
; `std.net`, `std.os`, `std.io`, `std.cli`, `std.term`, `std.path`,
; `std.grammar`, `std.map`, `std.stream`, `std.ord`, `std.json`,
; `std.concurrency`, `std.supervisor`, and `std.par`.
