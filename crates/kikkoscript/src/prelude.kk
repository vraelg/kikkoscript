;;;; KikkoScript Standard Prelude (`prelude.kk`).
;;;;
;;;; Pure zero-`mut` core library built on universal kebab-case naming,
;;;; ML-style currying (operation and config first, data subject last),
;;;; immutable data, hygienic token-tree macros, algebraic effects, and
;;;; Lisp-grade conditions & restarts.

; --- Core Nominal Algebraic Data Types & Records -----------------------------

;;; Optional value representing presence (`Some a`) or absence (`None`).
type Option[a] =
    | Some a
    | None

;;; Explicit success (`Ok a`) or failure (`Err e`) outcome.
type Result[a, e] =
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

;;; Condition payload for invalid UTF-8 byte-slice bounds or mid-codepoint offsets (`str-byte-slice`).
record Byte-Slice-Cond = {
    start :: Int,
    end :: Int,
    byte-len :: Int,
    message :: String,
}

;;; Condition payload for failed `unwrap` / `ok-unwrap` on `Err`.
record Unwrap-Err-Cond[e] = {
    error :: e,
    message :: String,
}

;;; Condition payload for failed `assert-eq` checks.
record Assert-Eq-Cond[a] = {
    actual :: a,
    expected :: a,
    message :: String,
}

;;; Condition payload raised when a `where` boundary contract fails.
record Contract-Fail[a] = {
    contract :: String,
    value :: a,
}

;;; Hygienic token-tree AST manipulated by compile-time `macro` functions.
type Token-Tree =
    | Block List[List[Token-Tree]]
    | Brace List[List[Token-Tree]]
    | Ns-Brace (String, List[List[Token-Tree]])
    | List List[Token-Tree]
    | Set List[Token-Tree]
    | Form List[Token-Tree]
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

;;; Discards all arguments at compile time without evaluating or typechecking them,
;;; yielding `()`. Ideal for Clojure-style rich comment blocks (`comment do ... end`).
macro comment = [.._] -> Lit ()

;;; Destructures an `Option` value with optional `else` fallback (defaults to `()`):
;;; `if-let port = map-get :port cfg then port else 8080`
;;; `if-let port = map-get :port cfg do log port end`
macro if-let = [..args] -> do
    split-eq = (toks, acc) -> match toks do
        | [] -> Err "`if-let` expects `<pat> = <expr> then <body> [else <alt>]` or `<pat> = <expr> do <body> end [else <alt>]`"
        | [t, ..more] -> match t.item do
            | Op "=" -> if acc == [] or more == [] then
                Err "`if-let` expects a non-empty pattern before `=` and expression after `=`"
            else
                Ok (acc, more)
            | _ -> split-eq (more, [..acc, t])
        end
    end
    is-op-tok = tok -> match tok.item do
        | Op _ -> true
        | Op-Prefix _ -> true
        | Op-Tight _ -> true
        | Op-Postfix _ -> true
        | _ -> false
    end
    split-kw = (toks, kw, stack, prev-is-op, acc) -> match toks do
        | [] -> None
        | [t, ..more] -> do
            cur-is-op = is-op-tok t
            match (t.item, stack) do
                | (Iden s, []) if s == kw -> Some (acc, more)
                | (Iden "if", _) -> split-kw (more, kw, [:if-head, ..stack], false, [..acc, t])
                | (Iden "if-let", _) -> split-kw (more, kw, [:let-head, ..stack], false, [..acc, t])
                | (Iden "when-match", _) -> split-kw (more, kw, [:let-head, ..stack], false, [..acc, t])
                | (Iden "match", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "handle", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "mod", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "when-pipe", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "some-pipe", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "then", [:if-head, ..rest-s]) -> split-kw (more, kw, [:after-then, ..rest-s], false, [..acc, t])
                | (Iden "then", [:let-head, ..rest-s]) -> split-kw (more, kw, [:after-then, ..rest-s], false, [..acc, t])
                | (Iden "then", [:after-then, ..rest-s]) ->
                    if kw == "then" and rest-s == [] then
                    Some (acc, more)
                else
                    match rest-s do
                        | [:if-head, ..rest2] -> split-kw (more, kw, [:after-then, ..rest2], false, [..acc, t])
                        | [:let-head, ..rest2] -> split-kw (more, kw, [:after-then, ..rest2], false, [..acc, t])
                        | _ -> split-kw (more, kw, rest-s, false, [..acc, t])
                    end
                | (Iden "else", [:after-then, ..rest-s]) -> split-kw (more, kw, rest-s, false, [..acc, t])
                | (Block _, [:block-owner, ..rest-s]) -> split-kw (more, kw, rest-s, false, [..acc, t])
                | (Block _, [:let-head, ..rest-s]) -> do
                    next-is-block = match more do
                        | [nt, .._] -> match nt.item do
                            | Block _ -> true
                            | _ -> false
                        end
                        | [] -> false
                    end
                    next-is-else = match more do
                        | [nt, .._] -> match nt.item do
                            | Iden "else" -> true
                            | _ -> false
                        end
                        | [] -> false
                    end
                    next-stack = if prev-is-op or next-is-block then
                        stack
                    else
                        if next-is-else then [:after-then, ..rest-s] else rest-s
                    split-kw (more, kw, next-stack, false, [..acc, t])
                end
                | _ -> split-kw (more, kw, stack, cur-is-op, [..acc, t])
            end
        end
    end
    split-last = (toks, acc) -> match toks do
        | [] -> None
        | [last] -> Some (acc, last)
        | [t, ..more] -> split-last (more, [..acc, t])
    end
    wrap-expr = toks -> match toks do
        | [single] -> single
        | _ -> Form toks
    end
    parse-branches = rest -> match split-kw (rest, "then", [], true, []) do
        | Some (expr-toks, after-then) ->
            if expr-toks == [] or after-then == [] then
            Err "`if-let` expects an expression before `then` and a body after `then`"
        else
            match split-kw (after-then, "else", [], true, []) do
                | Some (then-toks, else-toks) ->
                    if then-toks == [] or else-toks == [] then
                    Err "`if-let` expects non-empty branches around `else`"
                else
                    Ok (expr-toks, then-toks, else-toks)
                | None -> Ok (expr-toks, after-then, [Lit ()])
            end
        | None -> do
            split-parts = match split-kw (rest, "else", [], true, []) do
                | Some (before-else, else-toks) ->
                    if else-toks == [] then
                    Err "`if-let` expects a fallback expression after `else`"
                else
                    Ok (before-else, else-toks)
                | None -> Ok (rest, [Lit ()])
            end
            match split-parts do
                | Err msg -> Err msg
                | Ok (before-else, else-toks) -> match split-last (before-else, []) do
                    | Some (expr-toks, body-tok) -> match body-tok.item do
                        | Block _ ->
                            if expr-toks == [] then
                            Err "`if-let` expects an `Option` expression before `do ... end`"
                        else
                            Ok (expr-toks, [body-tok], else-toks)
                        | _ -> Err "`if-let` expects `then <body>` or `do <body> end` after the bound expression"
                    end
                    | None -> Err "`if-let` expects an `Option` expression and body"
                end
            end
        end
    end
    match split-eq (args, []) do
        | Err msg -> Err msg
        | Ok (pat-toks, rest) -> match parse-branches rest do
            | Err msg -> Err msg
            | Ok (expr-toks, then-toks, else-toks) -> do
                some-pat = match pat-toks do
                    | [single] -> [Label "Some", single]
                    | _ -> [Label "Some", Form pat-toks]
                end
                Ok (Form [
                    Iden "match",
                    Form expr-toks,
                    Block [
                        [Op "|", ..some-pat, Op "->", wrap-expr then-toks],
                        [Op "|", Label "None", Op "->", wrap-expr else-toks],
                    ],
                ])
            end
        end
    end
end

;;; Matches a single pattern against an expression with optional `else` fallback
;;; (defaults to `()`):
;;; `when-match Ok val = parse-port text then val else 8080`
;;; `when-match [head, .._] = items do handle-head head end`
macro when-match = [..args] -> do
    split-eq = (toks, acc) -> match toks do
        | [] -> Err "`when-match` expects `<pat> = <expr> do <body> end [else <alt>]` or `<pat> = <expr> then <body> [else <alt>]`"
        | [t, ..more] -> match t.item do
            | Op "=" -> if acc == [] or more == [] then
                Err "`when-match` expects a non-empty pattern before `=` and expression after `=`"
            else
                Ok (acc, more)
            | _ -> split-eq (more, [..acc, t])
        end
    end
    is-op-tok = tok -> match tok.item do
        | Op _ -> true
        | Op-Prefix _ -> true
        | Op-Tight _ -> true
        | Op-Postfix _ -> true
        | _ -> false
    end
    split-kw = (toks, kw, stack, prev-is-op, acc) -> match toks do
        | [] -> None
        | [t, ..more] -> do
            cur-is-op = is-op-tok t
            match (t.item, stack) do
                | (Iden s, []) if s == kw -> Some (acc, more)
                | (Iden "if", _) -> split-kw (more, kw, [:if-head, ..stack], false, [..acc, t])
                | (Iden "if-let", _) -> split-kw (more, kw, [:let-head, ..stack], false, [..acc, t])
                | (Iden "when-match", _) -> split-kw (more, kw, [:let-head, ..stack], false, [..acc, t])
                | (Iden "match", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "handle", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "mod", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "when-pipe", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "some-pipe", _) -> split-kw (more, kw, [:block-owner, ..stack], false, [..acc, t])
                | (Iden "then", [:if-head, ..rest-s]) -> split-kw (more, kw, [:after-then, ..rest-s], false, [..acc, t])
                | (Iden "then", [:let-head, ..rest-s]) -> split-kw (more, kw, [:after-then, ..rest-s], false, [..acc, t])
                | (Iden "then", [:after-then, ..rest-s]) ->
                    if kw == "then" and rest-s == [] then
                    Some (acc, more)
                else
                    match rest-s do
                        | [:if-head, ..rest2] -> split-kw (more, kw, [:after-then, ..rest2], false, [..acc, t])
                        | [:let-head, ..rest2] -> split-kw (more, kw, [:after-then, ..rest2], false, [..acc, t])
                        | _ -> split-kw (more, kw, rest-s, false, [..acc, t])
                    end
                | (Iden "else", [:after-then, ..rest-s]) -> split-kw (more, kw, rest-s, false, [..acc, t])
                | (Block _, [:block-owner, ..rest-s]) -> split-kw (more, kw, rest-s, false, [..acc, t])
                | (Block _, [:let-head, ..rest-s]) -> do
                    next-is-block = match more do
                        | [nt, .._] -> match nt.item do
                            | Block _ -> true
                            | _ -> false
                        end
                        | [] -> false
                    end
                    next-is-else = match more do
                        | [nt, .._] -> match nt.item do
                            | Iden "else" -> true
                            | _ -> false
                        end
                        | [] -> false
                    end
                    next-stack = if prev-is-op or next-is-block then
                        stack
                    else
                        if next-is-else then [:after-then, ..rest-s] else rest-s
                    split-kw (more, kw, next-stack, false, [..acc, t])
                end
                | _ -> split-kw (more, kw, stack, cur-is-op, [..acc, t])
            end
        end
    end
    split-last = (toks, acc) -> match toks do
        | [] -> None
        | [last] -> Some (acc, last)
        | [t, ..more] -> split-last (more, [..acc, t])
    end
    wrap-expr = toks -> match toks do
        | [single] -> single
        | _ -> Form toks
    end
    parse-branches = rest -> match split-kw (rest, "then", [], true, []) do
        | Some (expr-toks, after-then) ->
            if expr-toks == [] or after-then == [] then
            Err "`when-match` expects an expression before `then` and a body after `then`"
        else
            match split-kw (after-then, "else", [], true, []) do
                | Some (then-toks, else-toks) ->
                    if then-toks == [] or else-toks == [] then
                    Err "`when-match` expects non-empty branches around `else`"
                else
                    Ok (expr-toks, then-toks, else-toks)
                | None -> Ok (expr-toks, after-then, [Lit ()])
            end
        | None -> do
            split-parts = match split-kw (rest, "else", [], true, []) do
                | Some (before-else, else-toks) ->
                    if else-toks == [] then
                    Err "`when-match` expects a fallback expression after `else`"
                else
                    Ok (before-else, else-toks)
                | None -> Ok (rest, [Lit ()])
            end
            match split-parts do
                | Err msg -> Err msg
                | Ok (before-else, else-toks) -> match split-last (before-else, []) do
                    | Some (expr-toks, body-tok) -> match body-tok.item do
                        | Block _ ->
                            if expr-toks == [] then
                            Err "`when-match` expects an expression before `do ... end`"
                        else
                            Ok (expr-toks, [body-tok], else-toks)
                        | _ -> Err "`when-match` expects `then <body>` or `do <body> end` after the scrutinee expression"
                    end
                    | None -> Err "`when-match` expects an expression and body"
                end
            end
        end
    end
    match split-eq (args, []) do
        | Err msg -> Err msg
        | Ok (pat-toks, rest) -> match parse-branches rest do
            | Err msg -> Err msg
            | Ok (expr-toks, then-toks, else-toks) -> Ok (Form [
                Iden "match",
                Form expr-toks,
                Block [
                    [Op "|", ..pat-toks, Op "->", wrap-expr then-toks],
                    [Op "|", Iden "_", Op "->", wrap-expr else-toks],
                ],
            ])
        end
    end
end

;;; Conditionally threads an initial value through each step whose condition is
;;; `true` (Clojure `cond->>`), evaluating the initial value once and skipping
;;; disabled steps:
;;; `when-pipe xs do | only-evens -> filter is-even | cap -> take 5 end`
macro when-pipe = [..args] -> do
    split-last = (toks, acc) -> match toks do
        | [] -> None
        | [last] -> Some (acc, last)
        | [t, ..more] -> split-last (more, [..acc, t])
    end
    split-bars = (toks, cur, acc, saw-bar) -> match toks do
        | [] ->
            if cur == [] then
            if saw-bar then Err "Unexpected trailing `|` in `when-pipe`" else Ok acc
        else
            Ok [..acc, cur]
        | [t, ..more] -> match t.item do
            | Op "|" ->
                if cur == [] then
                if saw-bar then
                Err "Unexpected empty clause after `|` in `when-pipe`"
            else
                split-bars (more, [], acc, true)
            else
                split-bars (more, [], [..acc, cur], true)
            | _ -> split-bars (more, [..cur, t], acc, saw-bar)
        end
    end
    collect-clauses = (lines, acc) -> match lines do
        | [] -> Ok acc
        | [line, ..more] -> match split-bars (line, [], [], false) do
            | Err msg -> Err msg
            | Ok parts -> collect-clauses (more, acc ++ parts)
        end
    end
    split-arrow = (toks, acc) -> match toks do
        | [] -> Err "Each `when-pipe` clause must have the form `| cond -> fn`"
        | [t, ..more] -> match t.item do
            | Op "->" -> if acc == [] or more == [] then
                Err "Each `when-pipe` clause expects a condition before `->` and a transform after `->`"
            else
                Ok (acc, more)
            | _ -> split-arrow (more, [..acc, t])
        end
    end
    build-steps = (acc, clauses) -> match clauses do
        | [] -> Ok acc
        | [clause, ..more] -> match split-arrow (clause, []) do
            | Err msg -> Err msg
            | Ok (cond-toks, fn-toks) -> do
                step = Form [
                    Form [
                        Iden "__wp",
                        Op "->",
                        Iden "if",
                        Form cond-toks,
                        Iden "then",
                        Form [Form fn-toks, Iden "__wp"],
                        Iden "else",
                        Iden "__wp",
                    ],
                    acc,
                ]
                build-steps (step, more)
            end
        end
    end
    match split-last (args, []) do
        | Some (init-toks, block-tok) -> match block-tok.item do
            | Block lines ->
                if init-toks == [] then
                Err "`when-pipe` expects an initial expression before `do ... end`"
            else
                match collect-clauses (lines, []) do
                    | Err msg -> Err msg
                    | Ok clauses -> build-steps (Form init-toks, clauses)
                end
            | _ -> Err "`when-pipe` expects a trailing `do | cond -> fn ... end` block"
        end
        | None -> Err "`when-pipe` expects an initial expression and a `do ... end` block"
    end
end

;;; Short-circuiting `Option` pipeline macro (Clojure `some->>`), lowering each
;;; step in `do ... end` to left-to-right `|?>` optional chaining:
;;; `some-pipe (map-get :db cfg) do :host ; step 1 ... end`
macro some-pipe = [..args] -> do
    split-last = (toks, acc) -> match toks do
        | [] -> None
        | [last] -> Some (acc, last)
        | [t, ..more] -> split-last (more, [..acc, t])
    end
    split-bars = (toks, cur, acc, saw-bar) -> match toks do
        | [] ->
            if cur == [] then
            if saw-bar then Err "Unexpected trailing `|` in `some-pipe`" else Ok acc
        else
            Ok [..acc, cur]
        | [t, ..more] -> match t.item do
            | Op "|" ->
                if cur == [] then
                if saw-bar then
                Err "Unexpected empty step after `|` in `some-pipe`"
            else
                split-bars (more, [], acc, true)
            else
                split-bars (more, [], [..acc, cur], true)
            | _ -> split-bars (more, [..cur, t], acc, saw-bar)
        end
    end
    collect-steps = (lines, acc) -> match lines do
        | [] -> Ok acc
        | [line, ..more] -> match split-bars (line, [], [], false) do
            | Err msg -> Err msg
            | Ok parts -> collect-steps (more, acc ++ parts)
        end
    end
    build-steps = (acc, steps) -> match steps do
        | [] -> Ok acc
        | [step, ..more] -> build-steps (Form [acc, Op "|?>", Form step], more)
    end
    match split-last (args, []) do
        | Some (init-toks, block-tok) -> match block-tok.item do
            | Block lines ->
                if init-toks == [] then
                Err "`some-pipe` expects an initial `Option` expression before `do ... end`"
            else
                match collect-steps (lines, []) do
                    | Err msg -> Err msg
                    | Ok steps -> build-steps (Form init-toks, steps)
                end
            | _ -> Err "`some-pipe` expects a trailing `do ... end` block of `a -> Option[b]` steps"
        end
        | None -> Err "`some-pipe` expects an initial `Option` expression and a `do ... end` block"
    end
end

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

;;; Open static arithmetic trait (`zero`, `one`, `add`, `sub`, `mul`) covering
;;; `Int`, `Rat`, and `Float`, and backing polymorphic `inc`, `dec`, `sum`,
;;; `product`, and `std.stream.{ to-sum, to-product }`. Custom types can
;;; participate via `impl Arith for My-Type do ... end`.
trait Arith[a] = do
    zero :: a
    one :: a
    add :: a -> a -> a
    sub :: a -> a -> a
    mul :: a -> a -> a
end

impl Arith for Int do
    zero = 0
    one = 1
    add = a b -> a + b
    sub = a b -> a - b
    mul = a b -> a * b
end

impl Arith for Rat do
    zero = 0.0
    one = 1.0
    add = a b -> a + b
    sub = a b -> a - b
    mul = a b -> a * b
end

impl Arith for Float do
    zero = 0.0e0
    one = 1.0e0
    add = a b -> a + b
    sub = a b -> a - b
    mul = a b -> a * b
end

;;; Adds `one` to `n` (`Arith[a] => a -> a`, covering `Int`, `Rat`, `Float`, and custom impls).
inc = n -> add n one

;;; Subtracts `one` from `n` (`Arith[a] => a -> a`, covering `Int`, `Rat`, `Float`, and custom impls).
dec = n -> sub n one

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

;;; Maps `transform :: a -> Option[b]` over `coll`, keeping `Some` payloads.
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

;;; Maps `transform :: a -> List[b]` over `coll` and concatenates results.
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

;;; Pairs each element of `coll` with its integer index starting from `start`
;;; (`enumerate-from 1 ["a", "b"] == [(1, "a"), (2, "b")]`) in a single O(N) pass.
enumerate-from = start coll -> do
    go = (idx, acc, remaining) -> match remaining do
        | [] -> acc
        | [item] -> [..acc, (idx, item)]
        | [item, ..tail-items] -> go (idx + 1, [..acc, (idx, item)], tail-items)
    end
    go (start, [], coll)
end

;;; Pairs each element of `coll` with its 0-based integer index
;;; (`enumerate ["a", "b"] == [(0, "a"), (1, "b")]`) in a single O(N) pass.
enumerate = coll -> enumerate-from 0 coll

;;; Pairs corresponding elements of `left` and `right`, stopping at the shorter list.
;;; Takes arguments in positional `(left, right)` order; in `|>` pipelines where the
;;; piped value is the left list, write `xs |> flip zip ys`.
zip = left right -> do
    go = (acc, left-rem, right-rem) -> match (left-rem, right-rem) do
        | ([left-item, ..left-tail], [right-item, ..right-tail]) ->
            go ([..acc, (left-item, right-item)], left-tail, right-tail)
        | _ -> acc
    end
    go ([], left, right)
end

;;; Combines corresponding elements of `left` and `right` with `combine`,
;;; stopping at the shorter list. Takes lists in positional `(left, right)` order;
;;; when piping the left list into `|>`, write `xs |> flip (zip-with combine) ys`.
zip-with = combine left right -> do
    go = (acc, left-rem, right-rem) -> match (left-rem, right-rem) do
        | ([left-item, ..left-tail], [right-item, ..right-tail]) ->
            go ([..acc, combine left-item right-item], left-tail, right-tail)
        | _ -> acc
    end
    go ([], left, right)
end

;;; Transposes a list of rows into columns, stopping at the shortest row
;;; (`transpose [[1, 2], [3, 4], [5, 6]] == [[1, 3, 5], [2, 4, 6]]`).
transpose = rows -> match rows do
    | [] -> []
    | _ -> do
        peel = (heads, tails, rem) -> match rem do
            | [] -> Some (heads, tails)
            | [[], .._] -> None
            | [[head, ..tail-items], ..more] ->
                peel ([..heads, head], [..tails, tail-items], more)
        end
        go = (acc, cur) -> match peel ([], [], cur) do
            | Some (col, next-rows) -> go ([..acc, col], next-rows)
            | None -> acc
        end
        go ([], rows)
    end
end

;;; Builds a persistent map by pairing corresponding keys and values, stopping at
;;; the shorter list (`map-zip [:a, :b] [1, 2] == { :a 1, :b 2 }`).
map-zip = keys vals -> map-from (zip keys vals)

;;; Splits `coll` into consecutive chunks of length `size`, dropping any trailing
;;; incomplete chunk (`partition 2 [1, 2, 3, 4, 5] == [[1, 2], [3, 4]]`).
;;; Returns `[]` when `size <= 0`.
partition = size coll -> if size <= 0 then
    []
else do
    go = (acc, cur, n, remaining) -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> do
            next-cur = [..cur, item]
            if n + 1 == size then
                go ([..acc, next-cur], [], 0, tail-items)
            else
                go (acc, next-cur, n + 1, tail-items)
        end
    end
    go ([], [], 0, coll)
end

;;; Splits `coll` into consecutive chunks of length `size`, preserving any trailing
;;; partial chunk (`partition-all 2 [1, 2, 3, 4, 5] == [[1, 2], [3, 4], [5]]`).
;;; Returns `[]` when `size <= 0`.
partition-all = size coll -> if size <= 0 then
    []
else do
    go = (acc, cur, n, remaining) -> match remaining do
        | [] -> if n == 0 then acc else [..acc, cur]
        | [item, ..tail-items] -> do
            next-cur = [..cur, item]
            if n + 1 == size then
                go ([..acc, next-cur], [], 0, tail-items)
            else
                go (acc, next-cur, n + 1, tail-items)
        end
    end
    go ([], [], 0, coll)
end

;;; Removes consecutive duplicate elements from `coll` in O(N) time
;;; (`dedupe [1, 1, 2, 2, 1] == [1, 2, 1]`).
dedupe = coll -> do
    go = (prev, acc, remaining) -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> match prev do
            | Some p if p == item -> go (prev, acc, tail-items)
            | _ -> go (Some item, [..acc, item], tail-items)
        end
    end
    go (None, [], coll)
end

;;; Removes duplicate elements from `coll`, preserving first-occurrence order
;;; (`distinct [3, 1, 2, 1, 3] == [3, 1, 2]`).
distinct = coll -> do
    go = (seen, acc, remaining) -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> if set-has item seen then
            go (seen, acc, tail-items)
        else
            go (set-conj item seen, [..acc, item], tail-items)
    end
    go (#{}, [], coll)
end

;;; Returns the first `Some` value produced by applying `probe` across `coll`
;;; (short-circuiting), or `None` if every element yields `None`.
some = probe coll -> do
    go = remaining -> match remaining do
        | [] -> None
        | [item, ..tail-items] -> match probe item do
            | Some found -> Some found
            | None -> go tail-items
        end
    end
    go coll
end

;;; Sums all elements of `nums` (`Arith[a] => List[a] -> a`, returning `zero` on `[]`).
sum = nums -> reduce add zero nums

;;; Multiplies all elements of `nums` (`Arith[a] => List[a] -> a`, returning `one` on `[]`).
product = nums -> reduce mul one nums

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

;;; Returns the 0-based `index`-th element of `coll` in O(1), raising `:std/index-out-of-bounds` with `:use-value` restart.
nth = index coll -> do
    on-restart do
        | :use-value value -> value
    end
    if index < 0 then
        raise :std/index-out-of-bounds (Index-Cond {
            index = index,
            message = "List index cannot be negative",
        })
    else match list-get index coll do
        | Some item -> item
        | None -> raise :std/index-out-of-bounds (Index-Cond {
            index = index,
            message = "List index out of bounds",
        })
    end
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
result-or = fallback res -> match res do
    | Ok inner -> inner
    | Err _ -> fallback
end

;;; Converts `Option[a]` into `Result[a, e]`, mapping `None` to `Err err` (data-last: `opt |> ok-or err`).
ok-or = err opt -> match opt do
    | Some inner -> Ok inner
    | None -> Err err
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

;;; Intersection-typed unwrap with fallback across both `Option[a]` and `Result[a, e]`.
unwrap-or :: a -> ([&] (Option[a] -> a) (Result[a, e] -> a))
unwrap-or = fallback value -> match value do
    | Some inner -> inner
    | Ok inner -> inner
    | None -> fallback
    | Err _ -> fallback
end

;;; Intersection-typed unwrap across `Option[a]` and `Result[a, e]` with `:use-value` restart.
unwrap :: ([&] (Option[a] -> a can raise :std/unwrap-none) (Result[a, e] -> a can raise :std/unwrap-err))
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

;;; Flat-maps `transform :: a -> Option[b]` over `opt`.
option-and-then = transform opt -> match opt do
    | Some inner -> transform inner
    | None -> None
end

;;; Maps `transform` over the payload of `Ok`, preserving `Err`.
map-ok = transform res -> match res do
    | Ok inner -> Ok (transform inner)
    | Err reason -> Err reason
end

;;; Maps `transform` over the payload of `Err`, preserving `Ok`.
map-err = transform res -> match res do
    | Ok inner -> Ok inner
    | Err reason -> Err (transform reason)
end

;;; Flat-maps `transform :: a -> Result[b, e]` over `res`.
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

;;; Stable ascending sort over numeric lists (`Num[a] => List[a] -> List[a]`).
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

;;; Emits an advisory `:tap/value` warning with `val` and returns `val` unchanged.
;;; Composes directly in `|>` pipelines (`xs |> map inc |> tap |> sum`) and integrates
;;; with `collect-warnings`, `ignore-warnings`, and `on-warn`.
tap = val -> do
    warn :tap/value val
    val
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

;;; Counts occurrences of each distinct element in `coll`, returning `Map[a, Int]`.
frequencies = coll -> reduce (acc item -> map-update item 0 inc acc) {} coll

;;; Groups elements of `coll` into a map keyed by `key-fn item`, preserving order
;;; within each group.
group-by = key-fn coll -> reduce (
    acc item -> do
        key = key-fn item
        bucket = map-get-or key [] acc
        acc-without = map-dissoc key acc
        map-assoc key [..bucket, item] acc-without
    end
) {} coll

;;; Indexes elements of `coll` into a map keyed by `key-fn item` (later items
;;; overwrite earlier duplicates).
index-by = key-fn coll -> reduce (acc item -> map-assoc (key-fn item) item acc) {} coll

;;; Filters map entries by `pred key value`.
map-filter = pred coll -> map-from (filter ((key, value) -> pred key value) (map-entries coll))

;;; Maps `transform key value` over every value in `coll`, preserving keys.
map-map = transform coll -> map-from (map ((key, value) -> (key, transform value)) (map-entries coll))

;;; Returns a new map containing only keys from `keys` that exist in `coll`.
select-keys = keys coll -> reduce (
    acc key -> match map-get key coll do
        | Some value -> map-assoc key value acc
        | None -> acc
    end
) {} keys

;;; Backwards-compatible alias for `select-keys`.
map-select-keys = keys coll -> select-keys keys coll

;;; Returns a new map with `key` removed (`cfg |> dissoc :debug`).
dissoc = key coll -> map-dissoc key coll

;;; Returns a new map with every key in `keys` removed (`cfg |> dissoc-keys [:a, :b]`).
dissoc-keys = keys coll -> reduce (acc key -> map-dissoc key acc) coll keys

;;; Renames keys of `coll` according to `kmap` (`{ :old :new }`), preserving
;;; original values cleanly even when swapping keys (`{ :a :b, :b :a }`).
rename-keys = kmap coll -> do
    base = reduce (acc old-k -> map-dissoc old-k acc) coll (map-keys kmap)
    reduce (
        acc (old-k, new-k) -> match map-get old-k coll do
            | Some value -> map-assoc new-k value acc
            | None -> acc
        end
    ) base (map-entries kmap)
end

;;; Merges `override` into `base` (`base |> merge-with combine override`), calling
;;; `combine existing incoming` whenever a key is present in both maps.
merge-with = combine override base -> reduce (
    acc (key, incoming) -> match map-get key acc do
        | Some existing -> map-assoc key (combine existing incoming) acc
        | None -> map-assoc key incoming acc
    end
) base (map-entries override)

;;; Transforms every key of `coll` via `transform`, preserving values.
update-keys = transform coll -> map-from (map ((key, value) -> (transform key, value)) (map-entries coll))

;;; Transforms every value of `coll` via `transform`, preserving keys.
update-vals = transform coll -> map-from (map ((key, value) -> (key, transform value)) (map-entries coll))

;;; Recursively merges nested persistent maps (`base |> deep-merge override`);
;;; when both maps hold a nested map under the same key, merges them recursively,
;;; otherwise `override` replaces `base`.
deep-merge = override base -> __map-deep-merge override base

;;; Looks up a nested key path `path` inside nested persistent maps `coll`,
;;; returning `Some value` or `None` if any segment is absent or not a map.
get-in = path coll -> __map-get-in path coll

;;; Persistently associates `val` at nested key path `path` inside `coll`,
;;; creating intermediate maps for missing path segments.
assoc-in = path val coll -> __map-assoc-in path val coll

;;; Persistently updates the value at nested key path `path` inside `coll`,
;;; falling back to `fallback` when absent and applying `transform`.
update-in = path fallback transform coll -> do
    cur = option-or fallback (__map-get-in path coll)
    __map-assoc-in path (transform cur) coll
end

;;; Returns the intersection of two persistent sets (`a |> set-inter b`).
set-inter = left right -> set-intersect left right

;;; Returns `true` when every element of `candidate` is in `superset`
;;; (`candidate |> set-is-subset superset`).
set-is-subset = superset candidate -> all (item -> set-has item superset) (set-to-list candidate)

;;; Open polymorphic collection-pouring protocol (`source |> into target` or
;;; `into target source`). Built-in impls cover lists, sets, and maps; user
;;; collections can participate by implementing `impl Into for [Target, Source]`.
trait Into[target, source] = do
    into :: target -> source -> target
end

impl Into for [List[a], List[a]] do
    into = target source -> target ++ source
end

impl Into for [List[a], Set[a]] do
    into = target source -> target ++ set-to-list source
end

impl Into for [List[(k, v)], Map[k, v]] do
    into = target source -> target ++ map-entries source
end

impl Into for [Set[a], List[a]] do
    into = target source -> set-union (set-from source) target
end

impl Into for [Set[a], Set[a]] do
    into = target source -> set-union source target
end

impl Into for [Map[k, v], List[(k, v)]] do
    into = target source -> map-merge (map-from source) target
end

impl Into for [Map[k, v], Map[k, v]] do
    into = target source -> map-merge source target
end

; --- Pure UTF-8 String Helpers & Static `To-String` Trait --------------------

;;; Returns `true` when `text` has zero UTF-8 bytes (O(1)).
str-is-empty = text -> str-byte-len text == 0

;;; Zero-copy UTF-8 byte slice `text[start..stop]`.
;;; Raises `:std/invalid-utf8-boundary` with `:use-value` restart when `start`/`stop`
;;; are out of bounds or fall inside a multi-byte UTF-8 scalar.
;;; For total non-raising slicing, use `str-byte-slice-opt`.
str-byte-slice = start stop text -> do
    on-restart do
        | :use-value replacement -> replacement
    end
    match str-byte-slice-opt start stop text do
        | Some sliced -> sliced
        | None -> raise :std/invalid-utf8-boundary (Byte-Slice-Cond {
            start = start,
            end = stop,
            byte-len = str-byte-len text,
            message = "Invalid UTF-8 byte slice bounds [" ~ __prim-to-string start ~ ".." ~ __prim-to-string stop ~ "] for string of byte length " ~ __prim-to-string (str-byte-len text),
        })
    end
end

;;; Returns the `idx`-th UAX #29 Extended Grapheme Cluster of `text` (`Option[String]`).
str-at = str-grapheme-at

;;; Backward-compatible alias for Elixir-style grapheme-first `str-len`.
str-grapheme-len = str-len

;;; Backward-compatible alias for Elixir-style grapheme-first `str-slice`.
str-grapheme-slice = str-slice

;;; Zero-blowup UTF-8 byte-buffer view of `text` (`String -> Bytes`).
str-to-bytes = bytes-from-str

;;; Returns the raw UTF-8 byte values of `text` as `List[Int]`; prefer `str-to-bytes` for `Bytes`.
str-bytes = text -> bytes-to-list (bytes-from-str text)

;;; Reverses `text` by UAX #29 Extended Grapheme Clusters so combining marks stay attached.
str-reverse = text -> str-concat (reverse (str-graphemes text))

;;; Splits `text` into Unicode whitespace-delimited non-empty words.
str-words = text -> map .text (regex-find-all /\S+/ text)

;;; Strips ANSI CSI (`ESC [ ...`), OSC (`ESC ] ... BEL/ST`), and 2-byte ESC sequences.
str-scrub-ansi = text -> regex-replace /\e '[' <[\x30..\x3F]>* <[\x20..\x2F]>* <[\x40..\x7E]> | \e ']' .*? [ '\x07' | '\e\\' ] | \e ./ "" text

;;; Formats a signed 64-bit integer as lowercase hexadecimal (overflow-safe for `i64::MIN`).
int-to-hex = n -> do
    hex-digit = d -> option-or "" (str-byte-slice-opt d (d + 1) "0123456789abcdef")
    go = (v, acc) ->
        if v == 0 then str-concat acc else go (v / 16, [hex-digit (v % 16), ..acc])
    if n == 0 then
        "0"
    else if n < 0 then do
        u = 0 - (n + 1)
        lo = (u % 16) + 1
        if lo == 16 then
            "-" ~ go (u / 16 + 1, ["0"])
        else
            "-" ~ go (u / 16, [hex-digit lo])
    end
    else
        go (n, [])
end

;;; Splits `text` into lines, normalizing `\r\n` to `\n` and returning `[]` for `""`.
str-lines = text -> if str-byte-len text == 0 then [] else str-split "\n" (str-replace "\r\n" "\n" text)

;;; Replaces every non-overlapping match of `rx` in `text` by applying
;;; `transform` to each match record (`{ text, start, end, captures, pos }`).
;;; Effect-polymorphic: `transform` may perform arbitrary algebraic effects (`can e`).
regex-replace-with = rx transform text -> match regex-find-all rx text do
    | [] -> text
    | matches -> do
        len = str-byte-len text
        go = (cursor, acc, rem) -> match rem do
            | [] -> str-concat [..acc, option-or "" (str-byte-slice-opt cursor len text)]
            | [m, ..more] -> do
                seg-start = max cursor m.start
                next-cursor = max seg-start m.end
                prefix = option-or "" (str-byte-slice-opt cursor seg-start text)
                repl = transform m
                go (next-cursor, [..acc, prefix, repl], more)
            end
        end
        go (0, [], matches)
    end
end

;;; Static user-facing string conversion trait used by string interpolation
;;; (`"${expr}"`), `std.io` (`print`/`println`), and `std.fmt`.
;;; Implement `impl To-String for My-Type do to-string = ... end` for custom types;
;;; sealed `opaque` types refuse interpolation and `to-string` unless explicitly implemented.
;;; For universal bounded diagnostic/debug rendering, use `inspect`.
trait To-String[a] = do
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

impl To-String for List[a] where To-String[a] do
    to-string = xs -> "[" ~ str-join ", " (map to-string xs) ~ "]"
end

impl To-String for Option[a] where To-String[a] do
    to-string = opt -> match opt do
        | Some x -> "Some " ~ to-string x
        | None -> "None"
    end
end

impl To-String for Result[a, e] where (To-String[a], To-String[e]) do
    to-string = res -> match res do
        | Ok x -> "Ok " ~ to-string x
        | Err err -> "Err " ~ to-string err
    end
end

impl To-String for Set[a] where To-String[a] do
    to-string = s -> "#{" ~ str-join ", " (map to-string (set-to-list s)) ~ "}"
end

impl To-String for Map[k, v] where (To-String[k], To-String[v]) do
    to-string = m -> do
        entries = map-entries m
        if is-empty entries then
            "{}"
        else
            "{ " ~ str-join ", " (map ((k, v) -> to-string k ~ " " ~ to-string v) entries) ~ " }"
    end
end

impl To-String for (a, b) where (To-String[a], To-String[b]) do
    to-string = (x, y) -> "(" ~ to-string x ~ ", " ~ to-string y ~ ")"
end

impl To-String for (a, b, c) where (To-String[a], To-String[b], To-String[c]) do
    to-string = (x, y, z) -> "(" ~ to-string x ~ ", " ~ to-string y ~ ", " ~ to-string z ~ ")"
end

impl To-String for (a, b, c, d) where (To-String[a], To-String[b], To-String[c], To-String[d]) do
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
; `std.grammar`, `std.map`, `std.pred`, `std.spec`, `std.fmt`, `std.stream`,
; `std.ord`, `std.json`, `std.concurrency`, `std.supervisor`, and `std.par`.
