;;;; Pure-KikkoScript composable grammar CST types and `Actions` reducers
;;;; (`std.grammar`).
;;;;
;;;; Lazily loaded when a script references `std.grammar`, declares a `grammar`
;;;; block, invokes `grammar-*` builtins, or mentions grammar CST types.

;;; Structured parse tree node returned by `grammar-parse-tree`,
;;; `grammar-parse-result`, and `grammar-parse-opts`.
type Parse-Node =
    | Parse-Node {
        rule :: String,
        alias :: Option[String],
        text :: String,
        start :: Int,
        end :: Int,
        captures :: Map[String, String],
        captures-all :: Map[String, List[String]],
        children :: List[Parse-Node],
    }

;;; Zero-copy parse tree node returned by `grammar-parse-spans` and
;;; `grammar-parse-spans-opts` (stores UTF-8 byte offsets instead of substrings).
type Span-Node =
    | Span-Node {
        rule :: String,
        alias :: Option[String],
        start :: Int,
        end :: Int,
        captures :: Map[String, (Int, Int)],
        captures-all :: Map[String, List[(Int, Int)]],
        children :: List[Span-Node],
    }

;;; Structured farthest-failure and resource-bound diagnostic returned as
;;; `Err err` by `grammar-parse-result`, `grammar-parse-spans`,
;;; `grammar-parse-opts`, and `grammar-parse-spans-opts`.
record Parse-Error = {
    kind :: String,
    offset :: Int,
    line :: Int,
    col :: Int,
    rule :: String,
    expected :: List[String],
    found :: String,
    committed :: Bool,
    message :: String,
}

;;; Resource bounds record for `grammar-parse-opts`, `grammar-parse-spans-opts`,
;;; `grammar-trace-opts`, and `actions` `parse-opts`
;;; (override selectively via `Grammar-Opts { ..default-opts, max-depth = 64 }`).
record Grammar-Opts = {
    max-depth :: Int,
    max-steps :: Int,
    max-bytes :: Int,
}

;;; Bottom-up action context passed to each rule reducer over `Parse-Node` trees.
record Action-Ctx[a] = {
    rule :: String,
    text :: String,
    start :: Int,
    end :: Int,
    captures :: Map[String, String],
    made :: Map[String, List[a]],
    children-made :: List[(String, a)],
}

;;; Zero-copy bottom-up action context passed to each rule reducer over `Span-Node` trees.
record Span-Action-Ctx[a] = {
    rule :: String,
    start :: Int,
    end :: Int,
    captures :: Map[String, (Int, Int)],
    made :: Map[String, List[a]],
    children-made :: List[(String, a)],
}

;;; Top-down + bottom-up contextual action context passed to `walk-with` reducers.
record Action-Env-Ctx[e, a] = {
    env :: e,
    rule :: String,
    text :: String,
    start :: Int,
    end :: Int,
    captures :: Map[String, String],
    made :: Map[String, List[a]],
    children-made :: List[(String, a)],
}

;; Internal FBIP helper grouping ordered `(rule, val)` pairs by rule name in
;; O(N log K) without quadratic list copying.
__grammar-group-made = children-made -> do
    go = (acc, remaining) -> match remaining do
        | [] -> acc
        | [(kr, kv), ..rest] -> do
            prev = match map-get kr acc do
                | Some vs -> vs
                | None -> []
            end
            acc2 = map-dissoc kr acc
            go (map-assoc kr [..prev, kv] acc2, rest)
        end
    end
    go ({}, children-made)
end

;; Internal FBIP helper grouping ordered `(rule, alias, val)` entries into a
;; `Map[String, List[a]]` keyed by both `rule` and optional `$<alias>=<rule>` name.
__grammar-group-made-aliased = entries -> do
    push-key = (acc, key, val) -> do
        prev = match map-get key acc do
            | Some vs -> vs
            | None -> []
        end
        acc2 = map-dissoc key acc
        map-assoc key [..prev, val] acc2
    end
    go = (acc, remaining) -> match remaining do
        | [] -> acc
        | [(kr, alias-opt, kv), ..rest] -> do
            acc1 = push-key (acc, kr, kv)
            acc2 = match alias-opt do
                | Some a if a != kr -> push-key (acc1, a, kv)
                | _ -> acc1
            end
            go (acc2, rest)
        end
    end
    go ({}, entries)
end

;; Internal pure polymorphic helpers powering statically typed `actions Name for Grammar do ... end`.
__grammar-typed-bind = res f -> match res do
    | Ok v -> f v
    | Err e -> Err e
end

__grammar-typed-child-matches = rule-name alias-opt Parse-Node { alias, rule, .. } ->
    rule == rule-name and match alias-opt do
        | Some _ -> alias == alias-opt
        | None -> true
    end

__grammar-typed-one = red rule-name alias-opt kids -> do
    go = rem -> match rem do
        | [] -> Err ("Missing expected child `" ~ rule-name ~ "` in CST")
        | [k, ..rest] ->
            if __grammar-typed-child-matches rule-name alias-opt k do red k else go rest end
    end
    go kids
end

__grammar-typed-opt = red rule-name alias-opt kids -> do
    go = rem -> match rem do
        | [] -> Ok None
        | [k, ..rest] ->
            if __grammar-typed-child-matches rule-name alias-opt k do
                __grammar-typed-bind (red k) (v -> Ok (Some v))
            else
                go rest
            end
    end
    go kids
end

__grammar-typed-many = red rule-name alias-opt kids -> do
    go = (acc, rem) -> match rem do
        | [] -> Ok acc
        | [k, ..rest] ->
            if __grammar-typed-child-matches rule-name alias-opt k do
                __grammar-typed-bind (red k) (v -> go ([..acc, v], rest))
            else
                go (acc, rest)
            end
    end
    go ([], kids)
end

__grammar-typed-cap-one = key caps -> match map-get key caps do
    | Some v -> Ok v
    | None -> Err ("Missing expected capture `" ~ key ~ "` in CST")
end

__grammar-typed-cap-many = key caps-all -> match map-get key caps-all do
    | Some vs -> vs
    | None -> []
end

__grammar-typed-default-opts :: Grammar-Opts
__grammar-typed-default-opts = Grammar-Opts {
    max-depth = 96,
    max-steps = 5000000,
    max-bytes = 16777216,
}

__grammar-typed-clamp-off :: String -> Int -> Int
__grammar-typed-clamp-off = input offset -> do
    len = str-byte-len input
    clamped = min (max 0 offset) len
    go = pos ->
        if pos <= 0 do
            0
        else
            match str-byte-slice-opt pos pos input do
                | Some _ -> pos
                | None -> go (pos - 1)
            end
        end
    go clamped
end

__grammar-typed-line-col = input offset -> do
    safe-off = __grammar-typed-clamp-off input offset
    if safe-off <= 0 do
        (1, 1)
    else
        do
            prefix = option-or "" (str-byte-slice-opt 0 safe-off input)
            lines = str-split "\n" prefix
            line-no = list-len lines
            last-line = match list-get (line-no - 1) lines do
                | Some s -> s
                | None -> ""
            end
            (line-no, str-scalar-len last-line + 1)
        end
    end
end

__grammar-typed-format-found :: String -> Int -> String
__grammar-typed-format-found = input offset -> do
    len = str-byte-len input
    clamped = min (max 0 offset) len
    if clamped >= len do
        "end of input"
    else
        do
            safe-off = __grammar-typed-clamp-off input clamped
            end-off = __grammar-typed-clamp-off input (min len (safe-off + 64))
            window = option-or "" (str-byte-slice-opt safe-off end-off input)
            is-control = cp -> cp <= 31 or (cp >= 127 and cp <= 159)
            is-bidi = cp ->
                cp == 1564
                or cp == 8206
                or cp == 8207
                or (cp >= 8234 and cp <= 8238)
                or (cp >= 8294 and cp <= 8297)
            is-invisible-or-bidi = cp ->
                is-control cp
                or cp == 160
                or cp == 8203
                or cp == 8232
                or cp == 8233
                or cp == 65279
                or is-bidi cp
            hex-digit = d -> option-or "0" (str-byte-slice-opt d (d + 1) "0123456789ABCDEF")
            hex4 = n ->
                hex-digit ((n / 4096) % 16)
                ~ hex-digit ((n / 256) % 16)
                ~ hex-digit ((n / 16) % 16)
                ~ hex-digit (n % 16)
            take-visible = (acc, n, rem) ->
                if n >= 16 do
                    acc
                else
                    match rem do
                        | [] -> acc
                        | [cp, ..rest] ->
                            if is-invisible-or-bidi cp do
                                acc
                            else
                                take-visible ([..acc, cp], n + 1, rest)
                            end
                    end
                end
            match str-codepoints window do
                | [] -> "end of input"
                | [13, .._] -> "'\\r' (U+000D)"
                | [10, .._] -> "'\\n'"
                | [0, .._] -> "'\\0' (U+0000)"
                | [160, .._] -> "NBSP (U+00A0)"
                | [8203, .._] -> "ZWSP (U+200B)"
                | [8232, .._] -> "LS (U+2028)"
                | [8233, .._] -> "PS (U+2029)"
                | [65279, .._] -> "BOM (U+FEFF)"
                | [first, .._] if is-bidi first -> "BiDi override (U+" ~ hex4 first ~ ")"
                | [first, .._] if is-control first -> "control char (U+" ~ hex4 first ~ ")"
                | cps -> do
                    snippet = match str-from-codepoints (take-visible ([], 0, cps)) do
                        | Ok s -> s
                        | Err _ -> ""
                    end
                    "'" ~ snippet ~ "'"
                end
            end
        end
    end
end

__grammar-typed-finish-parse = input res red -> match res do
    | Err e -> Err e
    | Ok root -> match red root do
        | Ok v -> Ok v
        | Err msg -> do
            (off, rname) = match root do
                | Parse-Node info -> (info.start, info.rule)
            end
            safe-off = min (max 0 off) (str-byte-len input)
            (ln, col) = __grammar-typed-line-col input safe-off
            Err (Parse-Error {
                kind = "cst-mismatch",
                offset = safe-off,
                line = ln,
                col = col,
                rule = rname,
                expected = [],
                found = __grammar-typed-format-found input safe-off,
                committed = false,
                message = msg,
            })
        end
    end
end

__grammar-typed-parse = g rule-name red input ->
    __grammar-typed-finish-parse input (grammar-parse-result g rule-name input) red

__grammar-typed-parse-opts = opts g rule-name red input ->
    __grammar-typed-finish-parse input (grammar-parse-opts opts g rule-name input) red

std = mod do
    @pub { grammar }
    grammar = mod do
        @pub {
            default-opts, span-text, span-capture,
            action-one, action-all, action-cap,
            reduce-tree, reduce-tree-map,
            parse-with, parse-with-map,
            parse-with-result, parse-with-result-map,
            parse-with-opts, parse-with-opts-map,
            trace-opts,
            reduce-spans, reduce-spans-map,
            walk-with, walk-with-map,
        }

        ;;; Default resource bounds for `grammar-parse-opts`, `grammar-parse-spans-opts`,
        ;;; `grammar-trace-opts`, and `actions` `parse-opts`.
        default-opts :: Grammar-Opts
        default-opts = __grammar-typed-default-opts

        ;;; O(1) UTF-8 byte-slice text extraction for a zero-copy `Span-Node`.
        span-text :: String -> Span-Node -> String
        span-text = input node -> match node do
            | Span-Node info -> option-or "" (str-byte-slice-opt info.start info.end input)
        end

        ;;; O(1) UTF-8 byte-slice named capture extraction for a zero-copy `Span-Node`.
        span-capture :: String -> String -> Span-Node -> Option[String]
        span-capture = input key node -> match node do
            | Span-Node info -> match map-get key info.captures do
                | Some (s, e) -> str-byte-slice-opt s e input
                | None -> None
            end
        end

        ;;; Safe single-child lookup helper for dynamic `Action-Ctx` reducers.
        action-one :: k -> { made :: Map[k, List[a]], .. } -> Option[a]
        action-one = key ctx -> match map-get key ctx.made do
            | Some [v, .._] -> Some v
            | _ -> None
        end

        ;;; Safe multi-child lookup helper for dynamic `Action-Ctx` reducers.
        action-all :: k -> { made :: Map[k, List[a]], .. } -> List[a]
        action-all = key ctx -> match map-get key ctx.made do
            | Some vs -> vs
            | None -> []
        end

        ;;; Safe named capture lookup helper for dynamic `Action-Ctx` reducers.
        action-cap :: k -> { captures :: Map[k, v], .. } -> Option[v]
        action-cap = key ctx -> map-get key ctx.captures

        ;;; Pure bottom-up `Actions` reducer over a `Parse-Node` CST taking a
        ;;; `Map[String, Action-Ctx[a] -> a]` (supporting uppercase `TOP` and
        ;;; Raku `rule:sym<...>` multi rule names).
        reduce-tree-map :: Map[String, Action-Ctx[a] -> a can e] -> (Action-Ctx[a] -> a can e) -> Parse-Node -> a can e
        reduce-tree-map = action-map fallback root -> do
            reduce-node = node -> match node do
                | Parse-Node info -> do
                    aliased = map (kid -> do
                        (kr, ka) = match kid do
                            | Parse-Node k -> (k.rule, k.alias)
                        end
                        (kr, ka, reduce-node kid)
                    end) info.children
                    children-made = map ((kr, _, kv) -> (kr, kv)) aliased
                    ctx = Action-Ctx {
                        rule = info.rule,
                        text = info.text,
                        start = info.start,
                        end = info.end,
                        captures = info.captures,
                        made = __grammar-group-made-aliased aliased,
                        children-made = children-made,
                    }
                    match map-get info.rule action-map do
                        | Some act -> act ctx
                        | None -> fallback ctx
                    end
                end
            end
            reduce-node root
        end

        ;;; Pure bottom-up `Actions` reducer over an already-parsed `Parse-Node` CST.
        reduce-tree :: acts -> (Action-Ctx[a] -> a can e) -> Parse-Node -> a can e
        reduce-tree = actions fallback root ->
            reduce-tree-map (record-to-map actions) fallback root

        ;;; Pure KikkoScript corollary to Raku `Actions` taking a `Map[String, ...]`
        ;;; of rule reducers (supporting `TOP` and `:sym<...>` rule names).
        parse-with-map :: g -> String -> Map[String, Action-Ctx[a] -> a can e] -> (Action-Ctx[a] -> a can e) -> String -> Option[a] can (Condition, ..e)
        parse-with-map = grammar start-rule action-map fallback input ->
            match grammar-parse-tree grammar start-rule input do
                | Some root -> Some (reduce-tree-map action-map fallback root)
                | None -> None
            end

        ;;; Pure KikkoScript corollary to Raku `Actions`: runs a record of pure
        ;;; rule-reduction functions bottom-up over the matched `Parse-Node` tree.
        parse-with :: g -> String -> acts -> (Action-Ctx[a] -> a can e) -> String -> Option[a] can (Condition, ..e)
        parse-with = grammar start-rule actions fallback input ->
            parse-with-map grammar start-rule (record-to-map actions) fallback input

        ;;; Pure `Result`-returning corollary to `parse-with-map` taking
        ;;; a `Map[String, ...]` of rule reducers (supporting `TOP` and `:sym<...>`).
        parse-with-result-map :: g -> String -> Map[String, Action-Ctx[a] -> a can e] -> (Action-Ctx[a] -> a can e) -> String -> Result[a, Parse-Error] can e
        parse-with-result-map = grammar start-rule action-map fallback input ->
            match grammar-parse-result grammar start-rule input do
                | Ok root -> Ok (reduce-tree-map action-map fallback root)
                | Err err -> Err err
            end

        ;;; Pure `Result`-returning corollary to `parse-with`: parses
        ;;; with `grammar-parse-result` and returns `Ok reduced` or `Err Parse-Error`.
        parse-with-result :: g -> String -> acts -> (Action-Ctx[a] -> a can e) -> String -> Result[a, Parse-Error] can e
        parse-with-result = grammar start-rule actions fallback input ->
            parse-with-result-map grammar start-rule (record-to-map actions) fallback input

        ;;; Bounded `Result`-returning corollary to `parse-with-map` taking
        ;;; a `Map[String, ...]` of rule reducers (supporting `TOP` and `:sym<...>`).
        parse-with-opts-map :: Grammar-Opts -> g -> String -> Map[String, Action-Ctx[a] -> a can e] -> (Action-Ctx[a] -> a can e) -> String -> Result[a, Parse-Error] can e
        parse-with-opts-map = opts grammar start-rule action-map fallback input ->
            match grammar-parse-opts opts grammar start-rule input do
                | Ok root -> Ok (reduce-tree-map action-map fallback root)
                | Err err -> Err err
            end

        ;;; Bounded `Result`-returning corollary to `parse-with`: parses
        ;;; with `grammar-parse-opts opts` and reduces the `Parse-Node` tree bottom-up.
        parse-with-opts :: Grammar-Opts -> g -> String -> acts -> (Action-Ctx[a] -> a can e) -> String -> Result[a, Parse-Error] can e
        parse-with-opts = opts grammar start-rule actions fallback input ->
            parse-with-opts-map opts grammar start-rule (record-to-map actions) fallback input

        ;;; Bounded tracing grammar parser: parses with explicit `Grammar-Opts`
        ;;; resource limits and returns `(Option summary, List trace-event)`.
        trace-opts :: Grammar-Opts -> g -> String -> String -> (Option[{ captures :: Map[String, String], end :: Int, rule :: String, start :: Int, subrules :: Map[String, List[String]], text :: String }], List[{ captures :: Map[String, String], depth :: Int, detail :: String, end :: Int, kind :: String, offset :: Int, rule :: String }]) can (Condition, ..e)
        trace-opts = opts grammar start-rule input ->
            grammar-trace-opts opts grammar start-rule input

        ;;; Pure zero-copy bottom-up `Actions` reducer over a `Span-Node` CST
        ;;; taking a `Map[String, Span-Action-Ctx[a] -> a]`.
        reduce-spans-map :: Map[String, Span-Action-Ctx[a] -> a can e] -> (Span-Action-Ctx[a] -> a can e) -> Span-Node -> a can e
        reduce-spans-map = action-map fallback root -> do
            reduce-node = node -> match node do
                | Span-Node info -> do
                    aliased = map (kid -> do
                        (kr, ka) = match kid do
                            | Span-Node k -> (k.rule, k.alias)
                        end
                        (kr, ka, reduce-node kid)
                    end) info.children
                    children-made = map ((kr, _, kv) -> (kr, kv)) aliased
                    ctx = Span-Action-Ctx {
                        rule = info.rule,
                        start = info.start,
                        end = info.end,
                        captures = info.captures,
                        made = __grammar-group-made-aliased aliased,
                        children-made = children-made,
                    }
                    match map-get info.rule action-map do
                        | Some act -> act ctx
                        | None -> fallback ctx
                    end
                end
            end
            reduce-node root
        end

        ;;; Pure zero-copy bottom-up `Actions` reducer over a `Span-Node` CST.
        reduce-spans :: acts -> (Span-Action-Ctx[a] -> a can e) -> Span-Node -> a can e
        reduce-spans = actions fallback root ->
            reduce-spans-map (record-to-map actions) fallback root

        ;;; Pure top-down + bottom-up contextual walker over a `Parse-Node` CST
        ;;; taking a `Map[String, Action-Env-Ctx[e, a] -> a]`.
        walk-with-map :: env -> (env -> { rule :: String, alias :: Option[String], text :: String, start :: Int, end :: Int, captures :: Map[String, String], captures-all :: Map[String, List[String]], children :: List[Parse-Node] } -> env can e) -> Map[String, Action-Env-Ctx[env, a] -> a can e] -> (Action-Env-Ctx[env, a] -> a can e) -> Parse-Node -> a can e
        walk-with-map = env0 enter action-map fallback root -> do
            walk-node = env node -> match node do
                | Parse-Node info -> do
                    child-env = enter env info
                    aliased = map (kid -> do
                        (kr, ka) = match kid do
                            | Parse-Node k -> (k.rule, k.alias)
                        end
                        (kr, ka, walk-node child-env kid)
                    end) info.children
                    children-made = map ((kr, _, kv) -> (kr, kv)) aliased
                    ctx = Action-Env-Ctx {
                        env = child-env,
                        rule = info.rule,
                        text = info.text,
                        start = info.start,
                        end = info.end,
                        captures = info.captures,
                        made = __grammar-group-made-aliased aliased,
                        children-made = children-made,
                    }
                    match map-get info.rule action-map do
                        | Some act -> act ctx
                        | None -> fallback ctx
                    end
                end
            end
            walk-node env0 root
        end

        ;;; Pure top-down + bottom-up contextual walker over a `Parse-Node` CST.
        walk-with :: env -> (env -> { rule :: String, alias :: Option[String], text :: String, start :: Int, end :: Int, captures :: Map[String, String], captures-all :: Map[String, List[String]], children :: List[Parse-Node] } -> env can e) -> acts -> (Action-Env-Ctx[env, a] -> a can e) -> Parse-Node -> a can e
        walk-with = env0 enter actions fallback root ->
            walk-with-map env0 enter (record-to-map actions) fallback root
    end
end
