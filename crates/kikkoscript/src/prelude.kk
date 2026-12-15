; KikkoScript Standard Prelude
;
; Pure KikkoScript core library built on universal kebab-case naming,
; ML-style currying (operation and config first, data subject last),
; immutable data, hygienic token-tree macros, algebraic effects, and
; Lisp-grade conditions & restarts.

; --- Core Nominal Algebraic Data Types & Records -----------------------------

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

record Tcp-Target = {
    host :: String,
    port :: Int,
}

record Tcp-Write-Req = {
    handle :: UserData,
    data :: String,
}

record Tcp-Read-Req = {
    handle :: UserData,
    max-bytes :: Int,
}

record Cond-Msg = {
    message :: String,
}

record Op-Cond = {
    op :: String,
    message :: String,
}

record Index-Cond = {
    index :: Int,
    message :: String,
}

record Unwrap-Err-Cond e = {
    error :: e,
    message :: String,
}

record Assert-Eq-Cond a = {
    actual :: a,
    expected :: a,
    message :: String,
}

record Contract-Fail a = {
    contract :: String,
    value :: a,
}

record Map-Select-Spec k v = {
    required :: [k],
    defaults :: Map k v,
}

record Map-Selected k v = {
    selected :: Map k v,
    missing :: [k],
    excess :: Map k v,
}

record Map-Selected-All k v = {
    selected :: Map k v,
    missing :: [k],
}

type Token-Tree =
    | Block [[Token-Tree]]
    | Brace [[Token-Tree]]
    | List [Token-Tree]
    | Form [Token-Tree]
    | Iden String
    | Label String
    | Op String
    | Lit (Int | Float | Rat | String | Keyword | Bool | () | Regex)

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

is-empty = coll -> match coll do
    | [] -> True
    | _  -> False
end

count = coll -> do
    go = (total, remaining) -> match remaining do
        | []               -> total
        | [_, ..tail-items] -> go (total + 1, tail-items)
    end
    go (0, coll)
end

reverse = coll -> list-reverse coll

reduce = step init coll -> do
    go = (acc, remaining) -> match remaining do
        | []                   -> acc
        | [item, ..tail-items] -> go (step acc item, tail-items)
    end
    go (init, coll)
end

reduce-right = step init coll -> do
    go = remaining -> match remaining do
        | []                   -> init
        | [item, ..tail-items] -> step item (go tail-items)
    end
    go coll
end

map = transform coll -> do
    go = (acc, remaining) -> match remaining do
        | []                   -> acc
        | [item, ..tail-items] -> go ([..acc, transform item], tail-items)
    end
    go ([], coll)
end

filter = pred coll -> do
    go = (acc, remaining) -> match remaining do
        | []                   -> acc
        | [item, ..tail-items] -> if pred item then
            go ([..acc, item], tail-items)
        else
            go (acc, tail-items)
    end
    go ([], coll)
end

remove = pred coll -> filter (complement pred) coll

keep = transform coll -> do
    go = (acc, remaining) -> match remaining do
        | []                   -> acc
        | [item, ..tail-items] -> match transform item do
            | Some kept -> go ([..acc, kept], tail-items)
            | None      -> go (acc, tail-items)
        end
    end
    go ([], coll)
end

flat-map = transform coll -> do
    go = (acc, remaining) -> match remaining do
        | []                   -> acc
        | [item, ..tail-items] -> go (acc + transform item, tail-items)
    end
    go ([], coll)
end

concat = colls -> reduce (acc coll -> acc + coll) [] colls

interpose = sep coll -> match coll do
    | []                         -> []
    | [first-item, ..rest-items] -> do
        go = (acc, remaining) -> match remaining do
            | []                   -> acc
            | [item, ..tail-items] -> go ([..acc, sep, item], tail-items)
        end
        go ([first-item], rest-items)
    end
end

any = pred coll -> do
    go = remaining -> match remaining do
        | []                   -> False
        | [item, ..tail-items] -> if pred item then True else go tail-items
    end
    go coll
end

all = pred coll -> do
    go = remaining -> match remaining do
        | []                   -> True
        | [item, ..tail-items] -> if pred item then go tail-items else False
    end
    go coll
end

find = pred coll -> do
    go = remaining -> match remaining do
        | []                   -> None
        | [item, ..tail-items] -> if pred item then Some item else go tail-items
    end
    go coll
end

take = limit coll -> do
    go = (rem, acc, remaining) -> if rem <= 0 then
        acc
    else
        match remaining do
            | []                   -> acc
            | [item, ..tail-items] -> go (rem - 1, [..acc, item], tail-items)
        end
    go (limit, [], coll)
end

drop = limit coll -> do
    go = (rem, remaining) -> if rem <= 0 then
        remaining
    else
        match remaining do
            | []                -> []
            | [_, ..tail-items] -> go (rem - 1, tail-items)
        end
    go (limit, coll)
end

range = start stop -> do
    go = (current, acc) -> if current >= stop then
        acc
    else
        go (current + 1, [..acc, current])
    go (start, [])
end

zip = left right -> do
    go = (acc, left-rem, right-rem) -> match (left-rem, right-rem) do
        | ([left-item, ..left-tail], [right-item, ..right-tail]) ->
            go ([..acc, (left-item, right-item)], left-tail, right-tail)
        | _ -> acc
    end
    go ([], left, right)
end

sum = nums -> reduce (acc n -> acc + n) 0 nums

product = nums -> reduce (acc n -> acc * n) 1 nums

; --- Condition-First Partial Accessors (with Named Restarts) -----------------

first = coll -> do
    on-restart do
        | :use-value value -> value
    end
    match coll do
        | [item, .._] -> item
        | []          -> raise :std/empty-list (Op-Cond {
            op = "first",
            message = "Cannot take `first` of an empty list",
        })
    end
end

rest = coll -> do
    on-restart do
        | :use-value value -> value
    end
    match coll do
        | [_, ..tail-items] -> tail-items
        | []                -> raise :std/empty-list (Op-Cond {
            op = "rest",
            message = "Cannot take `rest` of an empty list",
        })
    end
end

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

is-some = opt -> match opt do
    | Some _ -> True
    | None   -> False
end

is-none = opt -> match opt do
    | None   -> True
    | Some _ -> False
end

is-ok = res -> match res do
    | Ok _  -> True
    | Err _ -> False
end

is-err = res -> match res do
    | Err _ -> True
    | Ok _  -> False
end

option-or = fallback opt -> match opt do
    | Some inner -> inner
    | None       -> fallback
end

ok-or = fallback res -> match res do
    | Ok inner -> inner
    | Err _    -> fallback
end

option-unwrap = opt -> do
    on-restart do
        | :use-value replacement -> replacement
    end
    match opt do
        | Some inner -> inner
        | None       -> raise :std/unwrap-none (Cond-Msg {
            message = "Called `option-unwrap` on `None`",
        })
    end
end

ok-unwrap = res -> do
    on-restart do
        | :use-value replacement -> replacement
    end
    match res do
        | Ok inner   -> inner
        | Err reason -> raise :std/unwrap-err (Unwrap-Err-Cond {
            error = reason,
            message = "Called `ok-unwrap` on `Err`",
        })
    end
end

unwrap-or :: a -> ([&] (Option a -> a) (Result a e -> a))
unwrap-or = fallback value -> match value do
    | Some inner -> inner
    | Ok inner   -> inner
    | None       -> fallback
    | Err _      -> fallback
end

unwrap :: ([&] (Option a -> a can raise :std/unwrap-none) (Result a e -> a can raise :std/unwrap-err))
unwrap = value -> do
    on-restart do
        | :use-value replacement -> replacement
    end
    match value do
        | Some inner -> inner
        | Ok inner   -> inner
        | None       -> raise :std/unwrap-none (Cond-Msg {
            message = "Called `unwrap` on `None`",
        })
        | Err reason -> raise :std/unwrap-err (Unwrap-Err-Cond {
            error = reason,
            message = "Called `unwrap` on `Err`",
        })
    end
end

map-option = transform opt -> match opt do
    | Some inner -> Some (transform inner)
    | None       -> None
end

option-and-then = transform opt -> match opt do
    | Some inner -> transform inner
    | None       -> None
end

map-ok = transform res -> match res do
    | Ok inner   -> Ok (transform inner)
    | Err reason -> Err reason
end

result-and-then = transform res -> match res do
    | Ok inner   -> transform inner
    | Err reason -> Err reason
end

; Stable pure O(N log N) merge sort parameterized by a curried `<=` predicate `a -> a -> Bool`.
list-sort-by = lte coll -> do
    merge = (xs, ys, acc) -> match (xs, ys) do
        | ([], _)                -> acc + ys
        | (_, [])                -> acc + xs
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

; Stable ascending sort over numeric lists (`Num a => [a] -> [a]`).
list-sort = coll -> list-sort-by (a b -> a <= b) coll

; --- Condition & Warning Combinators -----------------------------------------

; Runs `thunk ()`; if any condition is signaled, invokes its `:use-value`
; restart with `fallback` when available, or returns `fallback` directly.
with-default = fallback thunk -> do
    on-raise err do
        | _ -> err.try-restart :use-value fallback fallback
    end
    thunk ()
end

; Evaluates `thunk ()` and converts any signaled condition into `Err cond`.
try-condition = thunk -> do
    on-raise do
        | cond -> Err cond
    end
    Ok (thunk ())
end

; Silences advisory warnings without interfering with serious conditions.
ignore-warnings = thunk -> do
    on-warn w do
        | _ -> w.resume ()
    end
    thunk ()
end

; Promotes every advisory `warn` into a serious `raise` condition.
strict-warnings = thunk -> do
    on-warn do
        | warning -> raise warning
    end
    thunk ()
end

; Composes an inner handler with an outer handler in data-last pipeline order:
; `inner |> then-handle outer` runs a thunk inside `inner`, wrapped by `outer`.
then-handle = outer inner thunk -> outer (-> inner thunk)

; Evaluates `thunk ()`, returning `(result, collected-warnings)` purely with
; zero mutable variables via delimited-continuation state passing.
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

get-state = -> State-Get ()
put-state = next-state -> State-Put next-state
modify-state = update -> State-Put (update (State-Get ()))

; Runs a pure stateful computation `run-state init thunk` with zero `mut`
; bindings, returning `(result, final-state)`.
run-state = init thunk -> do
    runner = do
        on-effect k do
            | State-Get ()         -> state -> (k.resume state) state
            | State-Put next-state -> _     -> (k.resume ()) next-state
        end
        result = thunk ()
        state -> (result, state)
    end
    runner init
end

; --- Immutable Map & Set Helpers ---------------------------------------------

map-get-or = key fallback coll -> option-or fallback (map-get key coll)

map-update = key fallback transform coll ->
    map-assoc key (transform (map-get-or key fallback coll)) coll

map-filter = pred coll -> map-from (filter ((key, value) -> pred key value) (map-entries coll))

map-map = transform coll -> map-from (map ((key, value) -> (key, transform value)) (map-entries coll))

map-select-keys = keys coll -> reduce (
    acc key -> match map-get key coll do
        | Some value -> map-assoc key value acc
        | None       -> acc
    end
) {} keys

; Returns True when every element of `candidate` is in `superset`
; (`candidate |> set-is-subset superset`).
set-is-subset = superset candidate -> all (item -> set-has item superset) (set-to-list candidate)

; Data-driven boundary map selector (Clojure 1.13 `:select` / `:missing` / `:excess`):
; `spec` is `Map-Select-Spec { required = [k], defaults = Map k v }` and `coll` is `Map k v`.
; Returns `Map-Selected { selected, missing, excess }`.
select-map = spec coll -> do
    default-keys = map-keys spec.defaults
    allowed = set-union (set-from default-keys) (set-from spec.required)
    selected = reduce (
        acc key -> match map-get key coll do
            | Some value -> map-assoc key value acc
            | None       -> acc
        end
    ) spec.defaults (set-to-list allowed)
    missing = filter (key -> not (map-has key selected)) spec.required
    excess = map-filter (key _ -> not (set-has key allowed)) coll
    Map-Selected { selected = selected, missing = missing, excess = excess }
end

; Data-driven open map selector (Clojure 1.13 `:all` / `:missing`):
; Retains every key in `coll`, fills absent defaults from `spec.defaults`, and
; lists any missing keys from `spec.required`.
select-all-map = spec coll -> do
    merged = map-merge coll spec.defaults
    missing = filter (key -> not (map-has key merged)) spec.required
    Map-Selected-All { selected = merged, missing = missing }
end

; --- Pure UTF-8 String Helpers -----------------------------------------------

str-is-empty = text -> str-len text == 0

str-lines = text -> if str-len text == 0 then [] else str-split "\n" text

str-words = text -> do
    go = (remaining, cur, acc) -> match remaining do
        | [] -> if str-len cur > 0 then [..acc, cur] else acc
        | [ch, ..rest] -> if str-len (str-trim ch) == 0 then
            if str-len cur > 0 then go (rest, "", [..acc, cur]) else go (rest, "", acc)
        else
            go (rest, cur + ch, acc)
    end
    go (str-chars text, "", [])
end

str-repeat = count text -> do
    go = (remaining, acc) -> if remaining <= 0 then
        acc
    else
        go (remaining - 1, acc + text)
    go (count, "")
end

; --- Condition-Powered Testing Assertions ------------------------------------

; Signals `:std/assertion-failed` (with a `:continue` restart) if `cond` is `False`.
assert = cond message -> when (not cond) do
    on-restart do
        | :continue -> ()
    end
    raise :std/assertion-failed (Cond-Msg { message = message })
end

; Signals `:std/assertion-failed` with structured `actual` / `expected` fields when
; `actual != expected`.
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

; Asserts that evaluating `thunk ()` signals a condition (useful for testing
; custom conditions and error paths).
assert-raises = thunk message -> do
    caught = do
        on-raise do
            | _ -> True
        end
        thunk ()
        False
    end
    assert caught message
end

; --- Capability-Gated Subprocess Effects -------------------------------------
; Core KikkoScript is `#![no_std]` with zero ambient OS access. `Exec-Shell`
; and `Exec` stay sealed by default unless granted on `Host` or `kk run`.
; Additional OS, filesystem, CSPRNG, jailed `Dir-Cap`, and shell-free
; `Exec-Proc` (targeted by backtick syntax) live in the lazy `std.os` module.
effect Exec-Shell
effect Exec

; --- Composable Grammars & Pure `Actions` Reduction --------------------------
; Structured parse tree node returned by `grammar-parse-tree`,
; `grammar-parse-result`, and `grammar-parse-opts`.
type Parse-Node =
    | Parse-Node {
        rule :: String,
        text :: String,
        start :: Int,
        end :: Int,
        captures :: Map String String,
        children :: [Parse-Node],
    }

; Zero-copy parse tree node returned by `grammar-parse-spans` and
; `grammar-parse-spans-opts` (stores UTF-8 byte offsets instead of substrings).
type Span-Node =
    | Span-Node {
        rule :: String,
        start :: Int,
        end :: Int,
        captures :: Map String (Int, Int),
        children :: [Span-Node],
    }

; Structured farthest-failure and resource-bound diagnostic returned as
; `Err err` by `grammar-parse-result`, `grammar-parse-spans`,
; `grammar-parse-opts`, and `grammar-parse-spans-opts`.
record Parse-Error = {
    kind :: String,
    offset :: Int,
    line :: Int,
    col :: Int,
    rule :: String,
    expected :: [String],
    found :: String,
    committed :: Bool,
    message :: String,
}

; Resource bounds record for `grammar-parse-opts` and `grammar-parse-spans-opts`
; (override selectively via `Grammar-Opts { ..default-grammar-opts, max-depth = 64 }`).
record Grammar-Opts = {
    max-depth :: Int,
    max-steps :: Int,
    max-bytes :: Int,
}

default-grammar-opts = Grammar-Opts {
    max-depth = 96,
    max-steps = 5000000,
    max-bytes = 16777216,
}

grammar-default-opts = default-grammar-opts

record Action-Ctx a = {
    rule :: String,
    text :: String,
    start :: Int,
    end :: Int,
    captures :: Map String String,
    made :: Map String [a],
    children-made :: [(String, a)],
}

record Span-Action-Ctx a = {
    rule :: String,
    start :: Int,
    end :: Int,
    captures :: Map String (Int, Int),
    made :: Map String [a],
    children-made :: [(String, a)],
}

record Action-Env-Ctx e a = {
    env :: e,
    rule :: String,
    text :: String,
    start :: Int,
    end :: Int,
    captures :: Map String String,
    made :: Map String [a],
    children-made :: [(String, a)],
}

; O(1) UTF-8 byte-slice text extraction for a zero-copy `Span-Node`.
span-text = input node -> match node do
    | Span-Node info -> str-byte-slice info.start info.end input
end

; O(1) UTF-8 byte-slice named capture extraction for a zero-copy `Span-Node`.
span-capture = input key node -> match node do
    | Span-Node info -> match map-get key info.captures do
        | Some (s, e) -> Some (str-byte-slice s e input)
        | None        -> None
    end
end

; Internal FBIP helper grouping ordered `(rule, val)` pairs by rule name in
; O(N log K) without quadratic list copying (uses an uncurried 2-tuple loop so
; `acc` is moved via `Opcode::Move` into `map-dissoc` at `strong_count == 1`).
__grammar-group-made = children-made -> do
    go = (acc, remaining) -> match remaining do
        | [] -> acc
        | [(kr, kv), ..rest] -> do
            prev = match map-get kr acc do
                | Some vs -> vs
                | None    -> []
            end
            acc2 = map-dissoc kr acc
            go (map-assoc kr [..prev, kv] acc2, rest)
        end
    end
    go ({}, children-made)
end

; Pure KikkoScript corollary to Raku `Actions`: runs a record or map of pure
; rule-reduction functions bottom-up over the matched `Parse-Node` tree.
; Each action receives an `Action-Ctx` record (`rule`, `text`, `start`, `end`,
; `captures`, `made`, `children-made`).
grammar-parse-with = grammar start-rule actions fallback input -> do
    action-map = record-to-map actions
    reduce-node = node -> match node do
        | Parse-Node info -> do
            children-made = map (kid -> do
                kr = match kid do
                    | Parse-Node k -> k.rule
                end
                (kr, reduce-node kid)
            end) info.children
            ctx = Action-Ctx {
                rule = info.rule,
                text = info.text,
                start = info.start,
                end = info.end,
                captures = info.captures,
                made = __grammar-group-made children-made,
                children-made = children-made,
            }
            match map-get info.rule action-map do
                | Some act -> act ctx
                | None     -> fallback ctx
            end
        end
    end
    match grammar-parse-tree grammar start-rule input do
        | Some root -> Some (reduce-node root)
        | None      -> None
    end
end

; Pure `Result`-returning corollary to `grammar-parse-with`: parses with
; `grammar-parse-result` (zero `Condition` effect) and returns either
; `Ok reduced` or `Err Parse-Error` with farthest-failure / `::` cut details.
grammar-parse-with-result = grammar start-rule actions fallback input -> do
    action-map = record-to-map actions
    reduce-node = node -> match node do
        | Parse-Node info -> do
            children-made = map (kid -> do
                kr = match kid do
                    | Parse-Node k -> k.rule
                end
                (kr, reduce-node kid)
            end) info.children
            ctx = Action-Ctx {
                rule = info.rule,
                text = info.text,
                start = info.start,
                end = info.end,
                captures = info.captures,
                made = __grammar-group-made children-made,
                children-made = children-made,
            }
            match map-get info.rule action-map do
                | Some act -> act ctx
                | None     -> fallback ctx
            end
        end
    end
    match grammar-parse-result grammar start-rule input do
        | Ok root -> Ok (reduce-node root)
        | Err err -> Err err
    end
end

; Pure zero-copy bottom-up `Actions` reducer over a `Span-Node` CST returned by
; `grammar-parse-spans` / `grammar-parse-spans-opts`.
grammar-reduce-spans = actions fallback root -> do
    action-map = record-to-map actions
    reduce-node = node -> match node do
        | Span-Node info -> do
            children-made = map (kid -> do
                kr = match kid do
                    | Span-Node k -> k.rule
                end
                (kr, reduce-node kid)
            end) info.children
            ctx = Span-Action-Ctx {
                rule = info.rule,
                start = info.start,
                end = info.end,
                captures = info.captures,
                made = __grammar-group-made children-made,
                children-made = children-made,
            }
            match map-get info.rule action-map do
                | Some act -> act ctx
                | None     -> fallback ctx
            end
        end
    end
    reduce-node root
end

; Pure top-down + bottom-up contextual walker over a `Parse-Node` CST:
; `enter env info` derives an immutable child environment (e.g. a `let-vars`
; symbol table) before descending, and each action in `actions` receives an
; `Action-Env-Ctx` record (`env`, `rule`, `text`, `start`, `end`, `captures`,
; `made`, `children-made`).
grammar-walk-with = env0 enter actions fallback root -> do
    action-map = record-to-map actions
    walk-node = env node -> match node do
        | Parse-Node info -> do
            child-env = enter env info
            children-made = map (kid -> do
                kr = match kid do
                    | Parse-Node k -> k.rule
                end
                (kr, walk-node child-env kid)
            end) info.children
            ctx = Action-Env-Ctx {
                env = child-env,
                rule = info.rule,
                text = info.text,
                start = info.start,
                end = info.end,
                captures = info.captures,
                made = __grammar-group-made children-made,
                children-made = children-made,
            }
            match map-get info.rule action-map do
                | Some act -> act ctx
                | None     -> fallback ctx
            end
        end
    end
    walk-node env0 root
end
