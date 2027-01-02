;;;; KikkoScript Standard Prelude (`prelude.kk`).
;;;;
;;;; Pure zero-`mut` core library built on universal kebab-case naming,
;;;; ML-style currying (operation and config first, data subject last),
;;;; immutable data, hygienic token-tree macros, algebraic effects, and
;;;; Lisp-grade conditions & restarts.

;; --- Core Nominal Algebraic Data Types & Records -----------------------------

;;; Optional value representing presence (`Some a`) or absence (`None`).
type Option[a] =
    | Some a
    | None

;;; Explicit success (`Ok a`) or failure (`Err e`) outcome.
type Result[a, e] =
    | Ok a
    | Err e

;;; Three-way total ordering result (`LT`, `EQ`, `GT`).
type Ordering =
    | LT
    | EQ
    | GT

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
    | Block List[List[Token-Node]]
    | Brace List[List[Token-Node]]
    | List List[Token-Node]
    | Set List[Token-Node]
    | Form List[Token-Node]
    | Fn-Form List[Token-Node]
    | Iden String
    | Label String
    | Op String
    | Op-Prefix String
    | Op-Tight String
    | Op-Postfix String
    | Placeholder Int
    | Lit (Int | Float | Rat | String | Keyword | Bool | () | Regex)

;;; Spanned token node passed to compile-time `macro` functions,
;;; carrying both the syntax `item` and its caller provenance `span` handle.
record Spanned-Token = {
    item :: Token-Tree,
    span :: Int,
}

;;; Either a bare `Token-Tree` or a `Spanned-Token` node (both accepted by macro expansion).
type Token-Node = Token-Tree | Spanned-Token

;; --- Standard Hygienic Control & Logic Macros --------------------------------

;;; Evaluates `body` when `cond` is `true`, otherwise yields `()`.
macro when = [cond, body] -> Form [
    Iden "if", cond, Block [[body]],
]

;;; Evaluates `body` when `cond` is `false`, otherwise yields `()`.
macro unless = [cond, body] -> Form [
    Iden "if", cond, Block [[Lit ()], [Iden "else"], [body]],
]

;;; Inverted conditional expression: evaluates `then-branch` when `cond` is `false`.
macro if-not = [cond, then-branch, else-branch] -> Form [
    Iden "if", cond, Block [[else-branch], [Iden "else"], [then-branch]],
]

;;; Discards all arguments at compile time without evaluating or typechecking them,
;;; yielding `()`. Ideal for Clojure-style rich comment blocks (`comment do ... end`).
macro comment = [.._] -> Lit ()

;;; Destructures an `Option` value with optional `else` fallback (defaults to `()`):
;;; `if-let port = map-get :port cfg do port else 8080 end`
;;; `if-let port = map-get :port cfg do log port end`
macro if-let = [..args] -> do
    is-op = target tok -> match tok.item do
        | Op s | Op-Tight s | Op-Prefix s | Op-Postfix s -> s == target
        | _ -> false
    end
    split-last = toks -> do
        n = list-len toks
        if n == 0 do
            None
        else
            match list-get (n - 1) toks do
                | Some last -> Some (list-slice 0 (n - 1) toks, last)
                | None -> None
            end
        end
    end
    split-eq = toks acc -> match toks do
        | [] -> Err "`if-let` expects `<pat> = <expr> do <body> [else <alt>] end`"
        | [t, ..more] -> if is-op "=" t do
            if acc == [] or more == [] do
                Err "`if-let` expects a non-empty pattern before `=` and expression after `=`"
            else
                Ok (acc, more)
            end
        else
            split-eq more [..acc, t]
        end
    end
    has-top-else = toks prev-dot -> match toks do
        | [] -> false
        | [t, ..more] -> match t.item do
            | Iden "else" if prev-dot == false -> true
            | _ -> has-top-else more (is-op "." t)
        end
    end
    split-line-else = toks prev-dot acc -> match toks do
        | [] -> Ok None
        | [t, ..more] -> match t.item do
            | Iden "else" if prev-dot == false -> if has-top-else more false do
                Err "Duplicate `else` branch in `if-let`"
            else
                Ok (Some (acc, more))
            end
            | _ -> split-line-else more (is-op "." t) [..acc, t]
        end
    end
    split-else-lines = lines saw-else then-acc else-acc -> match lines do
        | [] -> if saw-else do
            if then-acc == [] do
                Err "`if-let` expects a non-empty body before `else`"
            else if else-acc == [] do
                Err "`if-let` expects a non-empty body after `else`"
            else
                Ok (Block then-acc, Block else-acc)
            end
        else
            Ok (Block then-acc, Lit ())
        end
        | [line, ..more] -> match split-line-else line false [] do
            | Err msg -> Err msg
            | Ok None -> if saw-else do
                split-else-lines more true then-acc [..else-acc, line]
            else
                split-else-lines more false [..then-acc, line] else-acc
            end
            | Ok (Some (before, after)) -> if saw-else do
                Err "Duplicate `else` branch in `if-let`"
            else
                next-then = if before == [] do then-acc else [..then-acc, before] end
                next-else = if after == [] do else-acc else [..else-acc, after] end
                split-else-lines more true next-then next-else
            end
        end
    end
    match split-eq args [] do
        | Err msg -> Err msg
        | Ok (pat-toks, rest) -> match split-last rest do
            | Some (expr-toks, body-tok) -> match body-tok.item do
                | Block lines -> if expr-toks == [] do
                    Err "`if-let` expects an `Option` expression before `do ... end`"
                else
                    match split-else-lines lines false [] [] do
                        | Err msg -> Err msg
                        | Ok (then-body, else-body) -> do
                            some-pat = match pat-toks do
                                | [single] -> [Label "Some", single]
                                | _ -> [Label "Some", Form pat-toks]
                            end
                            Ok (Form [
                                Iden "match",
                                Form expr-toks,
                                Block [
                                    [Op "|", ..some-pat, Op "->", then-body],
                                    [Op "|", Label "None", Op "->", else-body],
                                ],
                            ])
                        end
                    end
                end
                | _ -> Err "`if-let` expects `<pat> = <expr> do <body> [else <alt>] end`"
            end
            | None -> Err "`if-let` expects an `Option` expression and `do ... end` body"
        end
    end
end

;;; Matches a single pattern against an expression with optional `else` fallback
;;; (defaults to `()`):
;;; `when-match Ok val = parse-port text do val else 8080 end`
;;; `when-match [head, .._] = items do handle-head head end`
macro when-match = [..args] -> do
    is-op = target tok -> match tok.item do
        | Op s | Op-Tight s | Op-Prefix s | Op-Postfix s -> s == target
        | _ -> false
    end
    split-last = toks -> do
        n = list-len toks
        if n == 0 do
            None
        else
            match list-get (n - 1) toks do
                | Some last -> Some (list-slice 0 (n - 1) toks, last)
                | None -> None
            end
        end
    end
    split-eq = toks acc -> match toks do
        | [] -> Err "`when-match` expects `<pat> [if <guard>] = <expr> do <body> [else <alt>] end`"
        | [t, ..more] -> if is-op "=" t do
            if acc == [] or more == [] do
                Err "`when-match` expects a non-empty pattern before `=` and expression after `=`"
            else
                Ok (acc, more)
            end
        else
            split-eq more [..acc, t]
        end
    end
    has-top-else = toks prev-dot -> match toks do
        | [] -> false
        | [t, ..more] -> match t.item do
            | Iden "else" if prev-dot == false -> true
            | _ -> has-top-else more (is-op "." t)
        end
    end
    split-line-else = toks prev-dot acc -> match toks do
        | [] -> Ok None
        | [t, ..more] -> match t.item do
            | Iden "else" if prev-dot == false -> if has-top-else more false do
                Err "Duplicate `else` branch in `when-match`"
            else
                Ok (Some (acc, more))
            end
            | _ -> split-line-else more (is-op "." t) [..acc, t]
        end
    end
    split-else-lines = lines saw-else then-acc else-acc -> match lines do
        | [] -> if saw-else do
            if then-acc == [] do
                Err "`when-match` expects a non-empty body before `else`"
            else if else-acc == [] do
                Err "`when-match` expects a non-empty body after `else`"
            else
                Ok (Block then-acc, Block else-acc)
            end
        else
            Ok (Block then-acc, Lit ())
        end
        | [line, ..more] -> match split-line-else line false [] do
            | Err msg -> Err msg
            | Ok None -> if saw-else do
                split-else-lines more true then-acc [..else-acc, line]
            else
                split-else-lines more false [..then-acc, line] else-acc
            end
            | Ok (Some (before, after)) -> if saw-else do
                Err "Duplicate `else` branch in `when-match`"
            else
                next-then = if before == [] do then-acc else [..then-acc, before] end
                next-else = if after == [] do else-acc else [..else-acc, after] end
                split-else-lines more true next-then next-else
            end
        end
    end
    has-op = target toks -> match toks do
        | [] -> false
        | [t, ..more] -> if is-op target t do
            true
        else
            has-op target more
        end
    end
    is-field-op = toks -> match toks do
        | [t, .._] -> is-op "=" t or is-op "::" t
        | [] -> false
    end
    split-guard = toks prev-dot acc -> match toks do
        | [] -> (acc, [])
        | [t, ..more] -> match t.item do
            | Iden "if" | Iden "where" if prev-dot == false and acc != [] and is-field-op more == false -> (acc, toks)
            | _ -> split-guard more (is-op "." t) [..acc, t]
        end
    end
    match split-eq args [] do
        | Err msg -> Err msg
        | Ok (pat-toks, rest) -> match split-last rest do
            | Some (expr-toks, body-tok) -> match body-tok.item do
                | Block lines -> if expr-toks == [] do
                    Err "`when-match` expects an expression before `do ... end`"
                else
                    match split-else-lines lines false [] [] do
                        | Err msg -> Err msg
                        | Ok (then-body, else-body) -> do
                            (pat-part, guard-part) = split-guard pat-toks false []
                            arm-pat = if has-op "::" pat-part and has-op "->" pat-part do
                                [Form pat-part, ..guard-part]
                            else
                                pat-toks
                            end
                            Ok (Form [
                                Iden "match",
                                Form expr-toks,
                                Block [
                                    [Op "|", ..arm-pat, Op "->", then-body],
                                    [Op "|", Iden "_", Op "->", else-body],
                                ],
                            ])
                        end
                    end
                end
                | _ -> Err "`when-match` expects `<pat> [if <guard>] = <expr> do <body> [else <alt>] end`"
            end
            | None -> Err "`when-match` expects an expression and `do ... end` body"
        end
    end
end

;;; Conditionally threads an initial value through each step whose condition is
;;; `true` (Clojure `cond->>`), evaluating the initial value once and skipping
;;; disabled steps:
;;; `when-pipe xs do | only-evens -> filter is-even | cap -> take 5 end`
macro when-pipe = [..args] -> do
    is-op = target tok -> match tok.item do
        | Op s | Op-Tight s | Op-Prefix s | Op-Postfix s -> s == target
        | _ -> false
    end
    split-last = toks -> do
        n = list-len toks
        if n == 0 do
            None
        else
            match list-get (n - 1) toks do
                | Some last -> Some (list-slice 0 (n - 1) toks, last)
                | None -> None
            end
        end
    end
    split-bars = toks cur acc saw-bar -> match toks do
        | [] -> if cur == [] do
            if saw-bar do
                Err "Unexpected trailing `|` in `when-pipe`"
            else
                Ok acc
            end
        else
            Ok [..acc, cur]
        end
        | [t, ..more] -> if is-op "|" t do
            if cur == [] do
                if saw-bar do
                    Err "Unexpected empty clause after `|` in `when-pipe`"
                else
                    split-bars more [] acc true
                end
            else
                split-bars more [] [..acc, cur] true
            end
        else
            split-bars more [..cur, t] acc saw-bar
        end
    end
    collect-items = lines acc -> match lines do
        | [] -> Ok acc
        | [line, ..more] -> match split-bars line [] [] false do
            | Err msg -> Err msg
            | Ok parts -> collect-items more (acc ++ parts)
        end
    end
    split-arrow = toks acc -> match toks do
        | [] -> Err "Each `when-pipe` clause must have the form `| cond -> fn`"
        | [t, ..more] -> if is-op "->" t do
            if acc == [] or more == [] do
                Err "Each `when-pipe` clause expects a condition before `->` and a transform after `->`"
            else
                Ok (acc, more)
            end
        else
            split-arrow more [..acc, t]
        end
    end
    build-steps = acc rest-clauses -> match rest-clauses do
        | [] -> Ok acc
        | [clause, ..more] -> match split-arrow clause [] do
            | Err msg -> Err msg
            | Ok (cond-toks, fn-toks) -> do
                step = Form [
                    Form [
                        Iden "__wp",
                        Op "->",
                        Iden "if",
                        Form cond-toks,
                        Block [
                            [Form [Form fn-toks, Iden "__wp"]],
                            [Iden "else"],
                            [Iden "__wp"],
                        ],
                    ],
                    acc,
                ]
                build-steps step more
            end
        end
    end
    match split-last args do
        | Some (init-toks, block-tok) -> match block-tok.item do
            | Block lines -> if init-toks == [] do
                Err "`when-pipe` expects an initial expression before `do ... end`"
            else
                match collect-items lines [] do
                    | Err msg -> Err msg
                    | Ok items -> build-steps (Form init-toks) items
                end
            end
            | _ -> Err "`when-pipe` expects a trailing `do | cond -> fn ... end` block"
        end
        | None -> Err "`when-pipe` expects an initial expression and a `do ... end` block"
    end
end

;;; Short-circuiting `Option` pipeline macro (Clojure `some->>`), lowering each
;;; step in `do ... end` to left-to-right `|?>` optional chaining:
;;; `some-pipe (map-get :db cfg) do :host ;; step 1 ... end`
macro some-pipe = [..args] -> do
    is-op = target tok -> match tok.item do
        | Op s | Op-Tight s | Op-Prefix s | Op-Postfix s -> s == target
        | _ -> false
    end
    split-last = toks -> do
        n = list-len toks
        if n == 0 do
            None
        else
            match list-get (n - 1) toks do
                | Some last -> Some (list-slice 0 (n - 1) toks, last)
                | None -> None
            end
        end
    end
    split-bars = toks cur acc saw-bar -> match toks do
        | [] -> if cur == [] do
            if saw-bar do
                Err "Unexpected trailing `|` in `some-pipe`"
            else
                Ok acc
            end
        else
            Ok [..acc, cur]
        end
        | [t, ..more] -> if is-op "|" t do
            if cur == [] do
                if saw-bar do
                    Err "Unexpected empty step after `|` in `some-pipe`"
                else
                    split-bars more [] acc true
                end
            else
                split-bars more [] [..acc, cur] true
            end
        else
            split-bars more [..cur, t] acc saw-bar
        end
    end
    collect-items = lines acc -> match lines do
        | [] -> Ok acc
        | [line, ..more] -> match split-bars line [] [] false do
            | Err msg -> Err msg
            | Ok parts -> collect-items more (acc ++ parts)
        end
    end
    build-steps = acc rest-steps -> match rest-steps do
        | [] -> Ok acc
        | [step, ..more] -> build-steps (Form [acc, Op "|?>", Form step]) more
    end
    match split-last args do
        | Some (init-toks, block-tok) -> match block-tok.item do
            | Block lines -> if init-toks == [] do
                Err "`some-pipe` expects an initial `Option` expression before `do ... end`"
            else
                match collect-items lines [] do
                    | Err msg -> Err msg
                    | Ok items -> build-steps (Form init-toks) items
                end
            end
            | _ -> Err "`some-pipe` expects a trailing `do ... end` block of `a -> Option[b]` steps"
        end
        | None -> Err "`some-pipe` expects an initial `Option` expression and a `do ... end` block"
    end
end

;; --- Core Value Combinators & Numeric Helpers --------------------------------

;;; Returns `value` unchanged.
identity = value -> value

;;; Returns a function that ignores its argument and yields `value`.
constantly = value _ -> value

;;; Reverses the first two curried arguments of `func`.
flip = func first-arg second-arg -> func second-arg first-arg

;;; Boolean negation.
not = flag -> if flag do false else true end

;;; Negates a predicate function (`complement pred value == not (pred value)`).
complement = pred value -> not (pred value)

;;; Function composition (`compose outer inner value == outer (inner value)`).
compose = outer inner value -> outer (inner value)

;;; Open static equality trait (`eq :: a -> a -> Bool`) gating the `==` and `!=`
;;; operators. Built-in primitive and container types have canonical impls; non-opaque
;;; records, ADTs, and arbitrary-arity tuples participate structurally, while closures,
;;; `Secret-Bytes`, `UserData`, effect handles, and sealed `opaque` types without an
;;; exported `impl Eq` are statically rejected.
trait Eq[a] = do
    eq :: a -> a -> Bool
end

impl Eq for () do
    eq = __prim-eq
end

impl Eq for Bool do
    eq = __prim-eq
end

impl Eq for Int do
    eq = __prim-eq
end

impl Eq for Float do
    eq = __prim-eq
end

impl Eq for Rat do
    eq = __prim-eq
end

impl Eq for String do
    eq = __prim-eq
end

impl Eq for Keyword do
    eq = __prim-eq
end

impl Eq for Bytes do
    eq = __prim-eq
end

impl Eq for Ordering do
    eq = __prim-eq
end

impl Eq for Option[a] where Eq[a] do
    eq = a b -> match (a, b) do
        | (None, None) -> true
        | (Some x, Some y) -> eq x y
        | _ -> false
    end
end

impl Eq for Result[a, e] where (Eq[a], Eq[e]) do
    eq = a b -> match (a, b) do
        | (Ok x, Ok y) -> eq x y
        | (Err x, Err y) -> eq x y
        | _ -> false
    end
end

impl Eq for List[a] where Eq[a] do
    eq = xs ys -> do
        iter = a b -> match (a, b) do
            | ([], []) -> true
            | ([hx, ..tx], [hy, ..ty]) -> if eq hx hy do iter tx ty else false end
            | _ -> false
        end
        if list-len xs != list-len ys do false else iter xs ys end
    end
end

impl Eq for Set[a] where Eq[a] do
    eq = a b -> if set-count a != set-count b do
        false
    else
        as-list = set-to-list a
        bs-list = set-to-list b
        contains-eq = item target-list -> do
            scan = remaining -> match remaining do
                | [] -> false
                | [y, ..tail] -> if eq item y do true else scan tail end
            end
            scan target-list
        end
        all-in = items target-list -> match items do
            | [] -> true
            | [x, ..rest] -> if contains-eq x target-list do all-in rest target-list else false end
        end
        all-in as-list bs-list and all-in bs-list as-list
    end
end

impl Eq for Map[k, v] where (Eq[k], Eq[v]) do
    eq = a b -> if map-count a != map-count b do
        false
    else
        a-entries = map-entries a
        b-entries = map-entries b
        has-entry = k v target-entries -> do
            scan = remaining -> match remaining do
                | [] -> false
                | [(tk, tv), ..tail] -> if eq k tk and eq v tv do true else scan tail end
            end
            scan target-entries
        end
        all-entries = entries target-entries -> match entries do
            | [] -> true
            | [(k, v), ..rest] -> if has-entry k v target-entries do
                all-entries rest target-entries
            else
                false
            end
        end
        all-entries a-entries b-entries and all-entries b-entries a-entries
    end
end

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
is-even = n -> n mod 2 == 0

;;; Returns `true` when `n` is not divisible by `2`.
is-odd = n -> n mod 2 != 0

;; --- Immutable Sequence Operations (Vaporized & Tail-Recursive) --------------

;;; Returns `true` when list `coll` has zero elements.
is-empty = coll -> match coll do
    | [] -> true
    | _ -> false
end

;;; Returns the length of list `coll` in O(1) time.
count = list-len

;;; Tail-recursive left fold over `coll` starting from `init`.
reduce = step init coll -> do
    iter = acc remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> iter (step acc item) tail-items
    end
    iter init coll
end

;;; Tail-recursive right fold over `coll` starting from `init` (zero stack growth).
reduce-right = step init coll -> reduce (acc item -> step item acc) init (list-reverse coll)

;;; Short-circuiting tail-recursive left fold over `coll` returning `Result[acc, e]`.
try-reduce = step init coll -> do
    iter = acc remaining -> match remaining do
        | [] -> Ok acc
        | [item, ..tail-items] -> match step acc item do
            | Ok next-acc -> iter next-acc tail-items
            | Err err -> Err err
        end
    end
    iter init coll
end

;;; Invokes `action` on every element of `coll` in order for its effects, returning `()`.
for-each = action coll -> do
    iter = remaining -> match remaining do
        | [] -> ()
        | [item, ..tail-items] -> do
            _ = action item
            iter tail-items
        end
    end
    iter coll
end

;;; Maps `transform` over every element of `coll` in O(N) time.
map = transform coll -> do
    iter = acc remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> iter [..acc, transform item] tail-items
    end
    iter [] coll
end

;;; Keeps only elements of `coll` satisfying `pred`.
filter = pred coll -> do
    iter = acc remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> if pred item do
            iter [..acc, item] tail-items
        else
            iter acc tail-items
        end
    end
    iter [] coll
end

;;; Removes elements of `coll` satisfying `pred`.
remove = pred coll -> filter (complement pred) coll

;;; Maps `transform :: a -> Option[b]` over `coll`, keeping `Some` payloads.
keep = transform coll -> do
    iter = acc remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> match transform item do
            | Some kept -> iter [..acc, kept] tail-items
            | None -> iter acc tail-items
        end
    end
    iter [] coll
end

;;; Maps `transform :: a -> List[b]` over `coll` and concatenates results.
flat-map = transform coll -> do
    iter = acc remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> iter (acc ++ transform item) tail-items
    end
    iter [] coll
end

;;; Concatenates a list of lists into a single list.
concat = colls -> reduce (acc coll -> acc ++ coll) [] colls

;;; Inserts `sep` between adjacent elements of `coll`.
interpose = sep coll -> match coll do
    | [] -> []
    | [first-item, ..rest-items] -> do
        iter = acc remaining -> match remaining do
            | [] -> acc
            | [item, ..tail-items] -> iter [..acc, sep, item] tail-items
        end
        iter [first-item] rest-items
    end
end

;;; Returns `true` if any element of `coll` satisfies `pred` (short-circuiting).
any = pred coll -> do
    scan = remaining -> match remaining do
        | [] -> false
        | [item, ..tail-items] -> if pred item do true else scan tail-items end
    end
    scan coll
end

;;; Returns `true` if every element of `coll` satisfies `pred` (short-circuiting).
all = pred coll -> do
    scan = remaining -> match remaining do
        | [] -> true
        | [item, ..tail-items] -> if pred item do scan tail-items else false end
    end
    scan coll
end

;;; Returns `Some item` for the first element matching `pred`, or `None`.
find = pred coll -> do
    scan = remaining -> match remaining do
        | [] -> None
        | [item, ..tail-items] -> if pred item do Some item else scan tail-items end
    end
    scan coll
end

;;; Returns the 0-based index of the first element matching `pred`, or `None`.
find-index = pred coll -> do
    scan = idx remaining -> match remaining do
        | [] -> None
        | [item, ..tail-items] -> if pred item do Some idx else scan (idx + 1) tail-items end
    end
    scan 0 coll
end

;;; Returns the first `limit` elements of `coll`.
take = limit coll -> do
    step = left acc remaining -> if left <= 0 do
        acc
    else
        match remaining do
            | [] -> acc
            | [item, ..tail-items] -> step (left - 1) [..acc, item] tail-items
        end
    end
    step limit [] coll
end

;;; Returns the longest prefix of `coll` whose elements satisfy `pred`.
take-while = pred coll -> do
    step = acc remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> if pred item do step [..acc, item] tail-items else acc end
    end
    step [] coll
end

;;; Drops the first `limit` elements of `coll`.
drop = limit coll -> do
    step = left remaining -> if left <= 0 do
        remaining
    else
        match remaining do
            | [] -> []
            | [_, ..tail-items] -> step (left - 1) tail-items
        end
    end
    step limit coll
end

;;; Drops the longest prefix of `coll` whose elements satisfy `pred`, returning the remaining tail.
drop-while = pred coll -> do
    step = remaining -> match remaining do
        | [] -> []
        | [item, ..tail-items] -> if pred item do step tail-items else remaining end
    end
    step coll
end

;;; Partitions `coll` in a single pass into `(matching, non-matching)` preserving order.
split-by = pred coll -> do
    step = yes no remaining -> match remaining do
        | [] -> (yes, no)
        | [item, ..tail-items] -> if pred item do
            step [..yes, item] no tail-items
        else
            step yes [..no, item] tail-items
        end
    end
    step [] [] coll
end

;;; Generates the half-open integer list `[start, start + 1, ..., stop - 1]`.
range = start stop -> do
    step = current acc -> if current >= stop do
        acc
    else
        step (current + 1) [..acc, current]
    end
    step start []
end

;;; Pairs each element of `coll` with its integer index starting from `start`
;;; (`enumerate-from 1 ["a", "b"] == [(1, "a"), (2, "b")]`) in a single O(N) pass.
enumerate-from = start coll -> do
    iter = idx acc remaining -> match remaining do
        | [] -> acc
        | [item] -> [..acc, (idx, item)]
        | [item, ..tail-items] -> iter (idx + 1) [..acc, (idx, item)] tail-items
    end
    iter start [] coll
end

;;; Pairs each element of `coll` with its 0-based integer index
;;; (`enumerate ["a", "b"] == [(0, "a"), (1, "b")]`) in a single O(N) pass.
enumerate = coll -> enumerate-from 0 coll

;;; Pairs corresponding elements of `left` and `right`, stopping at the shorter list.
;;; Takes arguments in positional `(left, right)` order; in `|>` pipelines where the
;;; piped value is the left list, write `xs |> flip zip ys`.
zip = left right -> do
    iter = acc left-rem right-rem -> match (left-rem, right-rem) do
        | ([left-item, ..left-tail], [right-item, ..right-tail]) ->
            iter [..acc, (left-item, right-item)] left-tail right-tail
        | _ -> acc
    end
    iter [] left right
end

;;; Combines corresponding elements of `left` and `right` with `combine`,
;;; stopping at the shorter list. Takes lists in positional `(left, right)` order;
;;; when piping the left list into `|>`, write `xs |> flip (zip-with combine) ys`.
zip-with = combine left right -> do
    iter = acc left-rem right-rem -> match (left-rem, right-rem) do
        | ([left-item, ..left-tail], [right-item, ..right-tail]) ->
            iter [..acc, combine left-item right-item] left-tail right-tail
        | _ -> acc
    end
    iter [] left right
end

;;; Transposes a list of rows into columns, stopping at the shortest row
;;; (`transpose [[1, 2], [3, 4], [5, 6]] == [[1, 3, 5], [2, 4, 6]]`).
transpose = rows -> match rows do
    | [] -> []
    | _ -> do
        peel = heads tails rest-rows -> match rest-rows do
            | [] -> Some (heads, tails)
            | [[], .._] -> None
            | [[head, ..tail-items], ..more] ->
                peel [..heads, head] [..tails, tail-items] more
        end
        step = acc cur -> match peel [] [] cur do
            | Some (col, next-rows) -> step [..acc, col] next-rows
            | None -> acc
        end
        step [] rows
    end
end

;;; Builds a persistent map by pairing corresponding keys and values, stopping at
;;; the shorter list (`map-zip [:a, :b] [1, 2] == { :a 1, :b 2 }`).
map-zip = keys vals -> map-from (zip keys vals)

;;; Splits `coll` into consecutive chunks of length `size`, dropping any trailing
;;; incomplete chunk (`partition 2 [1, 2, 3, 4, 5] == [[1, 2], [3, 4]]`).
;;; Returns `[]` when `size <= 0`.
partition = size coll -> if size <= 0 do
    []
else
    step = acc cur n remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> do
            next-cur = [..cur, item]
            if n + 1 == size do
                step [..acc, next-cur] [] 0 tail-items
            else
                step acc next-cur (n + 1) tail-items
            end
        end
    end
    step [] [] 0 coll
end

;;; Splits `coll` into consecutive chunks of length `size`, preserving any trailing
;;; partial chunk (`partition-all 2 [1, 2, 3, 4, 5] == [[1, 2], [3, 4], [5]]`).
;;; Returns `[]` when `size <= 0`.
partition-all = size coll -> if size <= 0 do
    []
else
    step = acc cur n remaining -> match remaining do
        | [] -> if n == 0 do acc else [..acc, cur] end
        | [item, ..tail-items] -> do
            next-cur = [..cur, item]
            if n + 1 == size do
                step [..acc, next-cur] [] 0 tail-items
            else
                step acc next-cur (n + 1) tail-items
            end
        end
    end
    step [] [] 0 coll
end

;;; Removes consecutive duplicate elements from `coll` in O(N) time
;;; (`dedupe [1, 1, 2, 2, 1] == [1, 2, 1]`).
dedupe = coll -> do
    step = prev acc remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> match prev do
            | Some p if p == item -> step prev acc tail-items
            | _ -> step (Some item) [..acc, item] tail-items
        end
    end
    step None [] coll
end

;;; Removes duplicate elements from `coll`, preserving first-occurrence order
;;; (`distinct [3, 1, 2, 1, 3] == [3, 1, 2]`).
distinct = coll -> do
    step = seen acc remaining -> match remaining do
        | [] -> acc
        | [item, ..tail-items] -> if set-has item seen do
            step seen acc tail-items
        else
            step (set-conj item seen) [..acc, item] tail-items
        end
    end
    step #{} [] coll
end

;;; Returns the first `Some` value produced by applying `probe` across `coll`
;;; (short-circuiting), or `None` if every element yields `None`.
some = probe coll -> do
    scan = remaining -> match remaining do
        | [] -> None
        | [item, ..tail-items] -> match probe item do
            | Some found -> Some found
            | None -> scan tail-items
        end
    end
    scan coll
end

;;; Sums all elements of `nums` (`Arith[a] => List[a] -> a`, returning `zero` on `[]`).
sum = nums -> reduce add zero nums

;;; Multiplies all elements of `nums` (`Arith[a] => List[a] -> a`, returning `one` on `[]`).
product = nums -> reduce mul one nums

;; --- Condition-First Partial Accessors ---------------------------------------

;;; Returns the first element of `coll`, raising `:std/empty-list` if empty.
first = coll -> match coll do
    | [item, .._] -> item
    | [] -> raise :std/empty-list (Op-Cond {
        op = "first",
        message = "Cannot take `first` of an empty list",
    })
end

;;; Returns all elements of `coll` after the first, raising `:std/empty-list` if empty.
rest = coll -> match coll do
    | [_, ..tail-items] -> tail-items
    | [] -> raise :std/empty-list (Op-Cond {
        op = "rest",
        message = "Cannot take `rest` of an empty list",
    })
end

;;; Returns the 0-based `index`-th element of `coll` in O(1), raising
;;; `:std/index-out-of-bounds` when out of bounds (prefer pure total `list-get`
;;; for `Option[a]` lookup congruent with `map-get` and `str-at`).
nth = index coll -> if index < 0 do
    raise :std/index-out-of-bounds (Index-Cond {
        index = index,
        message = "List index cannot be negative",
    })
else
    match list-get index coll do
        | Some item -> item
        | None -> raise :std/index-out-of-bounds (Index-Cond {
            index = index,
            message = "List index out of bounds",
        })
    end
end

;; --- Option & Result Predicates & Helpers ------------------------------------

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

;;; Unwraps `Some`, raising `:std/unwrap-none` on `None`.
option-unwrap = opt -> match opt do
    | Some inner -> inner
    | None -> raise :std/unwrap-none (Cond-Msg {
        message = "Called `option-unwrap` on `None`",
    })
end

;;; Unwraps `Ok`, raising `:std/unwrap-err` on `Err`.
ok-unwrap = res -> match res do
    | Ok inner -> inner
    | Err reason -> raise :std/unwrap-err (Unwrap-Err-Cond {
        error = reason,
        message = "Called `ok-unwrap` on `Err`",
    })
end

;;; Intersection-typed unwrap with fallback across both `Option[a]` and `Result[a, e]`.
unwrap-or :: a -> Option[a] -> a
unwrap-or :: a -> Result[a, e] -> a
unwrap-or = fallback value -> match value do
    | Some inner | Ok inner -> inner
    | None | Err _ -> fallback
end

;;; Intersection-typed unwrap across `Option[a]` and `Result[a, e]`.
unwrap :: Option[a] -> a can raise :std/unwrap-none
unwrap :: Result[a, e] -> a can raise :std/unwrap-err
unwrap = value -> match value do
    | Some inner | Ok inner -> inner
    | None -> raise :std/unwrap-none (Cond-Msg {
        message = "Called `unwrap` on `None`",
    })
    | Err reason -> raise :std/unwrap-err (Unwrap-Err-Cond {
        error = reason,
        message = "Called `unwrap` on `Err`",
    })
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

;;; Returns the last element of `xs` as `Option[a]` in O(1) time (`None` when empty).
list-last = xs -> list-get (list-len xs - 1) xs

;;; Looks up the 0-based `idx`-th element of `xs` in O(1) time, returning `fallback` when out of bounds.
list-get-or = idx fallback xs -> match list-get idx xs do
    | Some v -> v
    | None -> fallback
end

;;; Updates the 0-based `idx`-th element of `xs` by applying `transform` to its current value,
;;; returning `None` when out of bounds. Reuses uniquely owned lists in place (FBIP) and is
;;; effect-polymorphic (`transform` may perform arbitrary algebraic effects `can e`).
list-update = idx transform xs -> match list-get idx xs do
    | Some v -> list-set idx (transform v) xs
    | None -> None
end

;;; Stable pure O(N log N) merge sort parameterized by a curried `<=` predicate `a -> a -> Bool`.
list-sort-by = lte coll -> do
    merge = xs ys acc -> match (xs, ys) do
        | ([], _) -> acc ++ ys
        | (_, []) -> acc ++ xs
        | ([x, ..rx], [y, ..ry]) -> if lte x y do
            merge rx ys [..acc, x]
        else
            merge xs ry [..acc, y]
        end
    end
    sort = items -> do
        n = count items
        if n <= 1 do
            items
        else
            mid = n / 2
            merge (sort (take mid items)) (sort (drop mid items)) []
        end
    end
    sort coll
end

;;; Open static total-ordering trait (`compare :: a -> a -> Ordering`, returning
;;; `LT`, `EQ`, or `GT`).
;;; Backs polymorphic `list-sort`; custom types can participate via
;;; `impl Ord for My-Type do compare = ... end`.
trait Ord[a] = do
    compare :: a -> a -> Ordering
end

impl Ord for () do
    compare = _ _ -> EQ
end

impl Ord for Bool do
    compare = a b -> match (a, b) do
        | (false, true) -> LT
        | (true, false) -> GT
        | _ -> EQ
    end
end

impl Ord for Int do
    compare = a b -> if a < b do LT else if a > b do GT else EQ end
end

impl Ord for Float do
    compare = a b -> if a < b do LT else if a > b do GT else EQ end
end

impl Ord for Rat do
    compare = a b -> if a < b do LT else if a > b do GT else EQ end
end

impl Ord for String do
    compare = a b -> do
        c = str-compare a b
        if c < 0 do LT else if c > 0 do GT else EQ end
    end
end

impl Ord for Keyword do
    compare = a b -> do
        c = str-compare (__prim-to-string a) (__prim-to-string b)
        if c < 0 do LT else if c > 0 do GT else EQ end
    end
end

impl Ord for Ordering do
    compare = a b -> match (a, b) do
        | (LT, LT) | (EQ, EQ) | (GT, GT) -> EQ
        | (LT, _) | (EQ, GT) -> LT
        | _ -> GT
    end
end

impl Ord for Bytes do
    compare = a b -> do
        la = bytes-len a
        lb = bytes-len b
        n = if la < lb do la else lb end
        scan = idx -> if idx >= n do
            if la < lb do LT else if la > lb do GT else EQ end
        else
            match (bytes-get idx a, bytes-get idx b) do
                | (Some ba, Some bb) -> if ba < bb do
                    LT
                else if ba > bb do
                    GT
                else
                    scan (idx + 1)
                end
                | _ -> EQ
            end
        end
        scan 0
    end
end

impl Ord for Option[a] where Ord[a] do
    compare = a b -> match (a, b) do
        | (None, None) -> EQ
        | (None, Some _) -> LT
        | (Some _, None) -> GT
        | (Some x, Some y) -> compare x y
    end
end

impl Ord for List[a] where Ord[a] do
    compare = xs ys -> match (xs, ys) do
        | ([], []) -> EQ
        | ([], _) -> LT
        | (_, []) -> GT
        | ([hx, ..tx], [hy, ..ty]) -> match compare hx hy do
            | EQ -> compare tx ty
            | ord -> ord
        end
    end
end

impl Ord for (a,) where Ord[a] do
    compare = (a1,) (b1,) -> compare a1 b1
end

impl Ord for (a, b) where (Ord[a], Ord[b]) do
    compare = (a1, a2) (b1, b2) -> match compare a1 b1 do
        | EQ -> compare a2 b2
        | ord -> ord
    end
end

;;; Stable ascending sort over any `Ord[a]` list (`Ord[a] => List[a] -> List[a]`).
list-sort = coll -> list-sort-by (a b -> match compare a b do | GT -> false | _ -> true end) coll

;; --- Condition & Warning Combinators -----------------------------------------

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

;; --- Pure Algebraic State Combinator -----------------------------------------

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

;; --- Immutable Map & Set Helpers ---------------------------------------------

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

;;; Returns a new map containing only keys from `keys` that exist in `coll`.
select-keys = keys coll -> reduce (
    acc key -> match map-get key coll do
        | Some value -> map-assoc key value acc
        | None -> acc
    end
) {} keys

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

;; --- Pure UTF-8 String Helpers & Static `To-String` Trait --------------------

;;; Returns `true` when `text` has zero UTF-8 bytes (O(1)).
str-is-empty = text -> str-byte-len text == 0

;;; Zero-copy UTF-8 byte slice `text[start..stop]`.
;;; Raises `:std/invalid-utf8-boundary` with `:use-value` restart when `start`/`stop`
;;; are out of bounds or fall inside a multi-byte UTF-8 scalar.
;;; For total non-raising slicing, use `str-byte-slice-opt`.
str-byte-slice = start stop text -> do
    on-restart do
        | :use-value replacement -> if is-string replacement do
            replacement
        else
            raise :std/invalid-utf8-boundary (Byte-Slice-Cond {
                start = start,
                end = stop,
                byte-len = str-byte-len text,
                message = "`:use-value` restart for `str-byte-slice` requires a `String` replacement",
            })
        end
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

;;; Zero-blowup UTF-8 byte-buffer view of `text` (`String -> Bytes`).
str-to-bytes = bytes-from-str

;;; Returns the raw UTF-8 byte values of `text` as `List[Int]`; prefer `str-to-bytes` for `Bytes`.
str-bytes = text -> bytes-to-list (bytes-from-str text)

;;; Reverses `text` by UAX #29 Extended Grapheme Clusters so combining marks stay attached.
str-reverse = text -> str-concat (list-reverse (str-graphemes text))

;;; Splits `text` into Unicode whitespace-delimited non-empty words.
str-words = text -> map .text (regex-find-all /\S+/ text)

;;; Strips ANSI CSI (`ESC [ ...`), OSC (`ESC ] ... BEL/ST`), and 2-byte ESC sequences.
str-scrub-ansi = text -> regex-replace /\e '[' <[\x30..\x3F]>* <[\x20..\x2F]>* <[\x40..\x7E]> | \e ']' .*? [ '\x07' | '\e\\' ] | \e ./ "" text

;;; Formats a signed 64-bit integer as lowercase hexadecimal (overflow-safe for `i64::MIN`).
int-to-hex = n -> do
    hex-digit = d -> option-or "" (str-byte-slice-opt d (d + 1) "0123456789abcdef")
    step = v acc ->
        if v == 0 do str-concat acc else step (v / 16) [hex-digit (v mod 16), ..acc] end
    if n == 0 do
        "0"
    else if n < 0 do
        u = 0 - (n + 1)
        lo = (u mod 16) + 1
        if lo == 16 do
            "-" ~ step (u / 16 + 1) ["0"]
        else
            "-" ~ step (u / 16) [hex-digit lo]
        end
    else
        step n []
    end
end

;;; Splits `text` into lines, normalizing `\r\n` to `\n` and returning `[]` for `""`.
str-lines = text -> if str-byte-len text == 0 do [] else str-split "\n" (str-replace "\r\n" "\n" text) end

;;; Replaces every non-overlapping match of `rx` in `text` by applying
;;; `transform` to each match record (`{ text, start, end, captures, pos }`).
;;; Effect-polymorphic: `transform` may perform arbitrary algebraic effects (`can e`).
regex-replace-with = rx transform text -> match regex-find-all rx text do
    | [] -> text
    | matches -> do
        len = str-byte-len text
        scan = cursor acc rest-matches -> match rest-matches do
            | [] -> str-concat [..acc, option-or "" (str-byte-slice-opt cursor len text)]
            | [m, ..more] -> do
                seg-start = max cursor m.start
                next-cursor = max seg-start m.end
                prefix = option-or "" (str-byte-slice-opt cursor seg-start text)
                repl = transform m
                scan next-cursor [..acc, prefix, repl] more
            end
        end
        scan 0 [] matches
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
    to-string = b -> if b do "true" else "false" end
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

impl To-String for Secret-Bytes do
    to-string = s -> __prim-to-string s
end

impl To-String for Ordering do
    to-string = ord -> match ord do
        | LT -> "LT"
        | EQ -> "EQ"
        | GT -> "GT"
    end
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
        if is-empty entries do
            "{}"
        else
            "{ " ~ str-join ", " (map ((k, v) -> to-string k ~ " " ~ to-string v) entries) ~ " }"
        end
    end
end

impl To-String for (a,) where To-String[a] do
    to-string = (x,) -> "(" ~ to-string x ~ ",)"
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

;; --- Condition-Powered Testing Assertions ------------------------------------

;;; Signals `:std/assertion-failed` (with a `:continue` restart) if `cond` is `false`.
assert = cond message -> if not cond do
    on-restart do
        | :continue -> ()
    end
    raise :std/assertion-failed (Cond-Msg { message = message })
end

;;; Signals `:std/assertion-failed` with structured `actual` / `expected` fields when
;;; `actual != expected`.
assert-eq = actual expected -> if actual != expected do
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

;; --- Capability-Gated Subprocess & Standard Library Modules ------------------
;; Core KikkoScript is `#![no_std]` with zero ambient OS access. `Exec-Shell`
;; and `Exec` stay sealed by default unless granted on `Host` or `kk run`.
;; Domain-specific effects and helpers live in lazy `std.*` modules:
;; `std.net`, `std.os`, `std.io`, `std.cli`, `std.term`, `std.path`,
;; `std.grammar`, `std.map`, `std.pred`, `std.spec`, `std.fmt`, `std.stream`,
;; `std.ord`, `std.ii`, `std.json`, `std.queue`, `std.concurrency`, `std.supervisor`,
;; `std.par`, and `std.crypto`.
