;;;; Pure-KikkoScript composable grammar CST types and `Actions` reducers
;;;; (`std.grammar`).
;;;;
;;;; Lazily loaded when a script references `std.grammar`, declares a `grammar`
;;;; block, invokes `grammar-*` builtins, or mentions grammar CST types.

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

std = mod do
    grammar = mod do
        ;;; Default resource bounds for `grammar-parse-opts` and
        ;;; `grammar-parse-spans-opts`.
        default-grammar-opts = Grammar-Opts {
            max-depth = 96,
            max-steps = 5000000,
            max-bytes = 16777216,
        }

        default-opts = default-grammar-opts

        ;;; O(1) UTF-8 byte-slice text extraction for a zero-copy `Span-Node`.
        span-text = input node -> match node do
            | Span-Node info -> str-byte-slice info.start info.end input
        end

        ;;; O(1) UTF-8 byte-slice named capture extraction for a zero-copy `Span-Node`.
        span-capture = input key node -> match node do
            | Span-Node info -> match map-get key info.captures do
                | Some (s, e) -> Some (str-byte-slice s e input)
                | None        -> None
            end
        end

        ;;; Pure KikkoScript corollary to Raku `Actions`: runs a record of pure
        ;;; rule-reduction functions bottom-up over the matched `Parse-Node` tree.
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

        parse-with = grammar-parse-with

        ;;; Pure `Result`-returning corollary to `grammar-parse-with`: parses
        ;;; with `grammar-parse-result` and returns `Ok reduced` or `Err Parse-Error`.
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

        parse-with-result = grammar-parse-with-result

        ;;; Pure zero-copy bottom-up `Actions` reducer over a `Span-Node` CST.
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

        reduce-spans = grammar-reduce-spans

        ;;; Pure top-down + bottom-up contextual walker over a `Parse-Node` CST.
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

        walk-with = grammar-walk-with
    end
end
