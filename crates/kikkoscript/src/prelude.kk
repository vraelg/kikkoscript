; KikkoScript Standard Prelude
;
; Pure KikkoScript core library built on universal kebab-case naming,
; ML-style currying (operation and config first, data subject last),
; immutable data, hygienic token-tree macros, algebraic effects, and
; Lisp-grade conditions & restarts.

; --- Core Nominal Algebraic Data Types ---------------------------------------

type Option a =
    | Some a
    | None

type Result a e =
    | Ok a
    | Err e

type Tcp-Read =
    | Tcp-Data String
    | Tcp-Eof
    | Tcp-Would-Block
    | Tcp-Err String

type Token-Tree =
    | Block [[Token-Tree]]
    | List [Token-Tree]
    | Form [Token-Tree]
    | Iden String
    | Label String
    | Op String
    | Lit (Int | Float | Rat | String | Bool | () | Regex)

; --- Standard Hygienic Control & Logic Macros --------------------------------

macro when = [cond, body] -> Form [
    Iden "if", cond, Iden "then", body, Iden "else", Lit (),
]

macro unless = [cond, body] -> Form [
    Iden "if", cond, Iden "then", Lit (), Iden "else", body,
]

macro if-not = [cond, then-branch, else-branch] -> Form [
    Iden "if", cond, Iden "then", else-branch, Iden "else", then-branch,
]

; --- Core Value Combinators & Numeric Helpers --------------------------------

identity = value -> value

constantly = value _ -> value

flip = func first-arg second-arg -> func second-arg first-arg

not = flag -> if flag then False else True

complement = pred value -> not (pred value)

compose = outer inner value -> outer (inner value)

inc = n -> n + 1

dec = n -> n - 1

is-even = n -> n % 2 == 0

is-odd = n -> n % 2 != 0

; --- Immutable Sequence Operations (Vaporized & Tail-Recursive) --------------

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

reverse = coll -> list-reverse coll

reduce = step init coll -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> go (step acc item, tail-items)
    }
    go (init, coll)
}

reduce-right = step init coll -> {
    go = remaining -> match remaining {
        | []                   -> init
        | [item, ..tail-items] -> step item (go tail-items)
    }
    go coll
}

map = transform coll -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> go ([..acc, transform item], tail-items)
    }
    go ([], coll)
}

filter = pred coll -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> if pred item then
            go ([..acc, item], tail-items)
        else
            go (acc, tail-items)
    }
    go ([], coll)
}

remove = pred coll -> filter (complement pred) coll

keep = transform coll -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> match transform item {
            | Some kept -> go ([..acc, kept], tail-items)
            | None      -> go (acc, tail-items)
        }
    }
    go ([], coll)
}

flat-map = transform coll -> {
    go = (acc, remaining) -> match remaining {
        | []                   -> acc
        | [item, ..tail-items] -> go (acc + transform item, tail-items)
    }
    go ([], coll)
}

concat = colls -> reduce (acc coll -> acc + coll) [] colls

interpose = sep coll -> match coll {
    | []                         -> []
    | [first-item, ..rest-items] -> {
        go = (acc, remaining) -> match remaining {
            | []                   -> acc
            | [item, ..tail-items] -> go ([..acc, sep, item], tail-items)
        }
        go ([first-item], rest-items)
    }
}

any = pred coll -> {
    go = remaining -> match remaining {
        | []                   -> False
        | [item, ..tail-items] -> if pred item then True else go tail-items
    }
    go coll
}

all = pred coll -> {
    go = remaining -> match remaining {
        | []                   -> True
        | [item, ..tail-items] -> if pred item then go tail-items else False
    }
    go coll
}

find = pred coll -> {
    go = remaining -> match remaining {
        | []                   -> None
        | [item, ..tail-items] -> if pred item then Some item else go tail-items
    }
    go coll
}

take = limit coll -> {
    go = (rem, acc, remaining) -> if rem <= 0 then
        acc
    else
        match remaining {
            | []                   -> acc
            | [item, ..tail-items] -> go (rem - 1, [..acc, item], tail-items)
        }
    go (limit, [], coll)
}

drop = limit coll -> {
    go = (rem, remaining) -> if rem <= 0 then
        remaining
    else
        match remaining {
            | []                -> []
            | [_, ..tail-items] -> go (rem - 1, tail-items)
        }
    go (limit, coll)
}

range = start end -> {
    go = (current, acc) -> if current >= end then
        acc
    else
        go (current + 1, [..acc, current])
    go (start, [])
}

zip = left right -> {
    go = (acc, left-rem, right-rem) -> match (left-rem, right-rem) {
        | ([left-item, ..left-tail], [right-item, ..right-tail]) ->
            go ([..acc, (left-item, right-item)], left-tail, right-tail)
        | _ -> acc
    }
    go ([], left, right)
}

sum = nums -> reduce (acc n -> acc + n) 0 nums

product = nums -> reduce (acc n -> acc * n) 1 nums

; --- Condition-First Partial Accessors (with Named Restarts) -----------------

first = coll -> {
    on-restart {
        | Use-Value value -> value
    }
    match coll {
        | [item, .._] -> item
        | []          -> raise (Empty-List {
            op: "first",
            message: "Cannot take `first` of an empty list",
        })
    }
}

rest = coll -> {
    on-restart {
        | Use-Value value -> value
    }
    match coll {
        | [_, ..tail-items] -> tail-items
        | []                -> raise (Empty-List {
            op: "rest",
            message: "Cannot take `rest` of an empty list",
        })
    }
}

nth = index coll -> {
    on-restart {
        | Use-Value value -> value
    }
    go = (remaining-idx, remaining) -> match remaining {
        | [] -> raise (Index-Out-Of-Bounds {
            index: index,
            message: "List index out of bounds",
        })
        | [item, ..tail-items] -> if remaining-idx == 0 then
            item
        else
            go (remaining-idx - 1, tail-items)
    }
    if index < 0 then
        raise (Index-Out-Of-Bounds {
            index: index,
            message: "List index cannot be negative",
        })
    else
        go (index, coll)
}

; --- Option & Result Predicates & Helpers ------------------------------------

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

option-or = fallback opt -> match opt {
    | Some inner -> inner
    | None       -> fallback
}

ok-or = fallback res -> match res {
    | Ok inner -> inner
    | Err _    -> fallback
}

option-unwrap = opt -> {
    on-restart {
        | Use-Value replacement -> replacement
    }
    match opt {
        | Some inner -> inner
        | None       -> raise (Unwrap-None {
            message: "Called `option-unwrap` on `None`",
        })
    }
}

ok-unwrap = res -> {
    on-restart {
        | Use-Value replacement -> replacement
    }
    match res {
        | Ok inner   -> inner
        | Err reason -> raise (Unwrap-Err {
            error: reason,
            message: "Called `ok-unwrap` on `Err`",
        })
    }
}

unwrap-or: a -> ([&] (Option a -> a) (Result a e -> a)) = fallback value -> match value {
    | Some inner -> inner
    | Ok inner   -> inner
    | None       -> fallback
    | Err _      -> fallback
}

unwrap: ([&] (Option a -> a can raise Unwrap-None) (Result a e -> a can raise Unwrap-Err)) = value -> {
    on-restart {
        | Use-Value replacement -> replacement
    }
    match value {
        | Some inner -> inner
        | Ok inner   -> inner
        | None       -> raise (Unwrap-None {
            message: "Called `unwrap` on `None`",
        })
        | Err reason -> raise (Unwrap-Err {
            error: reason,
            message: "Called `unwrap` on `Err`",
        })
    }
}

map-option = transform opt -> match opt {
    | Some inner -> Some (transform inner)
    | None       -> None
}

option-and-then = transform opt -> match opt {
    | Some inner -> transform inner
    | None       -> None
}

map-ok = transform res -> match res {
    | Ok inner   -> Ok (transform inner)
    | Err reason -> Err reason
}

result-and-then = transform res -> match res {
    | Ok inner   -> transform inner
    | Err reason -> Err reason
}

; Stable pure O(N log N) merge sort parameterized by a curried `<=` predicate `a -> a -> Bool`.
list-sort-by = lte coll -> {
    merge = (xs, ys, acc) -> match (xs, ys) {
        | ([], _)                -> acc + ys
        | (_, [])                -> acc + xs
        | ([x, ..rx], [y, ..ry]) -> if lte x y then
            merge (rx, ys, [..acc, x])
        else
            merge (xs, ry, [..acc, y])
    }
    sort = items -> {
        n = count items
        if n <= 1 then
            items
        else {
            mid = n / 2
            merge (sort (take mid items), sort (drop mid items), [])
        }
    }
    sort coll
}

; Stable ascending sort over numeric lists (`Num a => [a] -> [a]`).
list-sort = coll -> list-sort-by (a b -> a <= b) coll

; --- Condition & Warning Combinators -----------------------------------------

; Runs `thunk ()`; if any condition is signaled, invokes its `Use-Value`
; restart with `fallback` when available, or returns `fallback` directly.
with-default = fallback thunk -> {
    on-raise err {
        | _ -> err.try-restart (Use-Value fallback) fallback
    }
    thunk ()
}

; Evaluates `thunk ()` and converts any signaled condition into `Err cond`.
try-condition = thunk -> {
    on-raise {
        | cond -> Err cond
    }
    Ok (thunk ())
}

; Silences advisory warnings without interfering with serious conditions.
ignore-warnings = thunk -> {
    on-warn w {
        | _ -> w.resume ()
    }
    thunk ()
}

; Promotes every advisory `warn` into a serious `raise` condition.
strict-warnings = thunk -> {
    on-warn {
        | warning -> raise warning
    }
    thunk ()
}

; Composes an inner handler with an outer handler in data-last pipeline order:
; `inner |> then-handle outer` runs a thunk inside `inner`, wrapped by `outer`.
then-handle = outer inner thunk -> outer (do { inner thunk })

; Evaluates `thunk ()`, returning `(result, collected-warnings)` purely with
; zero mutable variables via delimited-continuation state passing.
collect-warnings = thunk -> {
    runner = {
        on-warn w {
            | warning -> acc -> (w.resume ()) [..acc, warning]
        }
        val = thunk ()
        acc -> (val, acc)
    }
    runner []
}

; --- Pure Algebraic State Combinator -----------------------------------------

effect State-Get
effect State-Put

get-state = () -> State-Get ()
put-state = next-state -> State-Put next-state
modify-state = update -> State-Put (update (State-Get ()))

; Runs a pure stateful computation `run-state init thunk` with zero `mut`
; bindings, returning `(result, final-state)`.
run-state = init thunk -> {
    runner = {
        on-effect k {
            | State-Get ()         -> state -> (k.resume state) state
            | State-Put next-state -> _     -> (k.resume ()) next-state
        }
        result = thunk ()
        state -> (result, state)
    }
    runner init
}

; --- Immutable Map & Set Helpers ---------------------------------------------

map-get-or = key fallback coll -> option-or fallback (map-get key coll)

map-update = key fallback transform coll ->
    map-assoc key (transform (map-get-or key fallback coll)) coll

map-filter = pred coll -> map-from (filter ((key, value) -> pred key value) (map-entries coll))

map-map = transform coll -> map-from (map ((key, value) -> (key, transform value)) (map-entries coll))

map-select-keys = keys coll -> reduce (
    acc key -> match map-get key coll {
        | Some value -> map-assoc key value acc
        | None       -> acc
    }
) (map-empty ()) keys

; Returns True when every element of `candidate` is in `superset`
; (`candidate |> set-is-subset superset`).
set-is-subset = superset candidate -> all (item -> set-has item superset) (set-to-list candidate)

; Data-driven boundary map selector (Clojure 1.13 `:select` / `:missing` / `:excess`):
; `spec` is `{ required: [k], defaults: Map k v }` and `coll` is `Map k v`.
; Returns `{ selected: Map k v, missing: [k], excess: Map k v }`.
select-map = spec coll -> {
    default-keys = map-keys spec.defaults
    allowed = set-union (set-from default-keys) (set-from spec.required)
    selected = reduce (
        acc key -> match map-get key coll {
            | Some value -> map-assoc key value acc
            | None       -> acc
        }
    ) spec.defaults (set-to-list allowed)
    missing = filter (key -> not (map-has key selected)) spec.required
    excess = map-filter (key _ -> not (set-has key allowed)) coll
    { selected: selected, missing: missing, excess: excess }
}

; Data-driven open map selector (Clojure 1.13 `:all` / `:missing`):
; Retains every key in `coll`, fills absent defaults from `spec.defaults`, and
; lists any missing keys from `spec.required`.
select-all-map = spec coll -> {
    merged = map-merge coll spec.defaults
    missing = filter (key -> not (map-has key merged)) spec.required
    { selected: merged, missing: missing }
}

; --- Pure UTF-8 String Helpers -----------------------------------------------

str-is-empty = text -> str-len text == 0

str-lines = text -> if str-len text == 0 then [] else str-split "\n" text

str-words = text -> {
    go = (remaining, cur, acc) -> match remaining {
        | [] -> if str-len cur > 0 then [..acc, cur] else acc
        | [ch, ..rest] -> if str-len (str-trim ch) == 0 then
            if str-len cur > 0 then go (rest, "", [..acc, cur]) else go (rest, "", acc)
        else
            go (rest, cur + ch, acc)
    }
    go (str-chars text, "", [])
}

str-repeat = count text -> {
    go = (remaining, acc) -> if remaining <= 0 then
        acc
    else
        go (remaining - 1, acc + text)
    go (count, "")
}

; --- Condition-Powered Testing Assertions ------------------------------------

; Signals `Assertion-Failed` (with a `Continue` restart) if `cond` is `False`.
assert = cond message -> when (not cond) {
    on-restart {
        | Continue -> ()
    }
    raise (Assertion-Failed { message: message })
}

; Signals `Assertion-Failed` with structured `actual` / `expected` fields when
; `actual != expected`.
assert-eq = actual expected -> when (actual != expected) {
    on-restart {
        | Continue -> ()
    }
    raise (Assertion-Failed {
        actual: actual,
        expected: expected,
        message: "Assertion failed: values are not equal",
    })
}

; Asserts that evaluating `thunk ()` signals a condition (useful for testing
; custom conditions and error paths).
assert-raises = thunk message -> {
    caught = {
        on-raise {
            | _ -> True
        }
        thunk ()
        False
    }
    assert caught message
}

; --- Capability-Gated Subprocess, OS, Crypto & Jailed Dir-Cap ADTs/Effects ---
; Core KikkoScript is `#![no_std]` with zero ambient OS access. All OS,
; filesystem, CSPRNG, and subprocess effects remain sealed in `Host::sandbox`
; unless explicitly granted on `Host` / `kk run` or mocked with `handle`.

type Proc-Output = {
    stdout: Bytes,
    stderr: Bytes,
    exit-code: Int,
}

type Proc-Error =
    | Proc-Denied String
    | Proc-Spawn-Failed String
    | Proc-Timeout String
    | Proc-Output-Limit String
    | Proc-Io-Error String

type Fs-Entry-Kind =
    | Fs-File
    | Fs-Dir
    | Fs-Symlink
    | Fs-Fifo
    | Fs-Socket
    | Fs-Char-Dev
    | Fs-Block-Dev
    | Fs-Other

type Fs-Stat = {
    kind: Fs-Entry-Kind,
    mode: Int,
    size: Int,
}

type Os-Uid-Info = {
    uid: Int,
    euid: Int,
}

effect Exec-Shell
effect Exec
effect Exec-Proc
effect Read-File
effect Read-Bytes
effect Fs-Lstat
effect Csprng-Bytes
effect Os-Uid
effect Os-Umask
effect Fs-Mktemp-Dir
effect Dir-Read-File
effect Dir-Read-Bytes
effect Dir-Write-Bytes
effect Dir-Lstat
effect Dir-List
effect Dir-Mkdir
effect Dir-Chmod
effect Dir-Remove

; POSIX-safe single-quoting helper used automatically by `qqx{...}` splices so
; interpolated values cannot inject shell metacharacters.
__shell-quote = raw -> "'" + str-replace "'" "'\\''" raw + "'"

; --- Composable Record Grammars & Pure `Actions` Reduction -------------------
; Structured parse tree node returned by `grammar-parse-tree`,
; `grammar-parse-result`, and `grammar-parse-opts`.
type Parse-Node =
    | Parse-Node {
        rule: String,
        text: String,
        start: Int,
        end: Int,
        captures: Map String String,
        children: [Parse-Node],
    }

; Zero-copy parse tree node returned by `grammar-parse-spans` and
; `grammar-parse-spans-opts` (stores UTF-8 byte offsets instead of substrings).
type Span-Node =
    | Span-Node {
        rule: String,
        start: Int,
        end: Int,
        captures: Map String (Int, Int),
        children: [Span-Node],
    }

; Structured farthest-failure and resource-bound diagnostic returned as
; `Err err` by `grammar-parse-result`, `grammar-parse-spans`,
; `grammar-parse-opts`, and `grammar-parse-spans-opts`.
type Parse-Error = {
    kind: String,
    offset: Int,
    line: Int,
    col: Int,
    rule: String,
    expected: [String],
    found: String,
    committed: Bool,
    message: String,
}

; Default resource bounds record for `grammar-parse-opts` and
; `grammar-parse-spans-opts` (override selectively via
; `{ ..grammar-default-opts, max-depth: 64, max-bytes: 65536 }`).
grammar-default-opts = {
    max-depth: 96,
    max-steps: 5000000,
    max-bytes: 16777216,
}

; O(1) UTF-8 byte-slice text extraction for a zero-copy `Span-Node`.
span-text = input node -> match node {
    | Span-Node info -> str-byte-slice info.start info.end input
}

; O(1) UTF-8 byte-slice named capture extraction for a zero-copy `Span-Node`.
span-capture = input key node -> match node {
    | Span-Node info -> match map-get key info.captures {
        | Some (s, e) -> Some (str-byte-slice s e input)
        | None        -> None
    }
}

; Internal FBIP helper grouping ordered `(rule, val)` pairs by rule name in
; O(N log K) without quadratic list copying (uses an uncurried 2-tuple loop so
; `acc` is moved via `Opcode::Move` into `map-dissoc` at `strong_count == 1`).
__grammar-group-made = children-made -> {
    go = (acc, remaining) -> match remaining {
        | [] -> acc
        | [(kr, kv), ..rest] -> {
            prev = match map-get kr acc {
                | Some vs -> vs
                | None    -> []
            }
            acc2 = map-dissoc kr acc
            go (map-assoc kr [..prev, kv] acc2, rest)
        }
    }
    go (map-empty (), children-made)
}

; Pure KikkoScript corollary to Raku `Actions`: runs a record of pure
; rule-reduction functions bottom-up over the matched `Parse-Node` tree.
; Each action receives `{ rule, text, start, end, captures, made, children-made }`
; where `made: Map String [a]` groups reduced children by rule name and
; `children-made: [(String, a)]` preserves exact heterogeneous source order.
grammar-parse-with = grammar start-rule actions fallback input -> {
    action-map = record-to-map actions
    reduce-node = node -> match node {
        | Parse-Node info -> {
            children-made = map (kid -> {
                kr = match kid { | Parse-Node k -> k.rule }
                (kr, reduce-node kid)
            }) info.children
            ctx = {
                rule: info.rule,
                text: info.text,
                start: info.start,
                end: info.end,
                captures: info.captures,
                made: __grammar-group-made children-made,
                children-made: children-made,
            }
            match map-get info.rule action-map {
                | Some act -> act ctx
                | None     -> fallback ctx
            }
        }
    }
    match grammar-parse-tree grammar start-rule input {
        | Some root -> Some (reduce-node root)
        | None      -> None
    }
}

; Pure `Result`-returning corollary to `grammar-parse-with`: parses with
; `grammar-parse-result` (zero `Condition` effect) and returns either
; `Ok reduced` or `Err Parse-Error` with farthest-failure / `::` cut details.
grammar-parse-with-result = grammar start-rule actions fallback input -> {
    action-map = record-to-map actions
    reduce-node = node -> match node {
        | Parse-Node info -> {
            children-made = map (kid -> {
                kr = match kid { | Parse-Node k -> k.rule }
                (kr, reduce-node kid)
            }) info.children
            ctx = {
                rule: info.rule,
                text: info.text,
                start: info.start,
                end: info.end,
                captures: info.captures,
                made: __grammar-group-made children-made,
                children-made: children-made,
            }
            match map-get info.rule action-map {
                | Some act -> act ctx
                | None     -> fallback ctx
            }
        }
    }
    match grammar-parse-result grammar start-rule input {
        | Ok root -> Ok (reduce-node root)
        | Err err -> Err err
    }
}

; Pure zero-copy bottom-up `Actions` reducer over a `Span-Node` CST returned by
; `grammar-parse-spans` / `grammar-parse-spans-opts`.
grammar-reduce-spans = actions fallback root -> {
    action-map = record-to-map actions
    reduce-node = node -> match node {
        | Span-Node info -> {
            children-made = map (kid -> {
                kr = match kid { | Span-Node k -> k.rule }
                (kr, reduce-node kid)
            }) info.children
            ctx = {
                rule: info.rule,
                start: info.start,
                end: info.end,
                captures: info.captures,
                made: __grammar-group-made children-made,
                children-made: children-made,
            }
            match map-get info.rule action-map {
                | Some act -> act ctx
                | None     -> fallback ctx
            }
        }
    }
    reduce-node root
}

; Pure top-down + bottom-up contextual walker over a `Parse-Node` CST:
; `enter env info` derives an immutable child environment (e.g. a `let-vars`
; symbol table) before descending, and each action in `actions` receives
; `{ env, rule, text, start, end, captures, made, children-made }`.
grammar-walk-with = env0 enter actions fallback root -> {
    action-map = record-to-map actions
    walk-node = env node -> match node {
        | Parse-Node info -> {
            child-env = enter env info
            children-made = map (kid -> {
                kr = match kid { | Parse-Node k -> k.rule }
                (kr, walk-node child-env kid)
            }) info.children
            ctx = {
                env: child-env,
                rule: info.rule,
                text: info.text,
                start: info.start,
                end: info.end,
                captures: info.captures,
                made: __grammar-group-made children-made,
                children-made: children-made,
            }
            match map-get info.rule action-map {
                | Some act -> act ctx
                | None     -> fallback ctx
            }
        }
    }
    walk-node env0 root
}
