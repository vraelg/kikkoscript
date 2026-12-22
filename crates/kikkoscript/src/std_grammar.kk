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

;;; Resource bounds record for `grammar-parse-opts` and `grammar-parse-spans-opts`
;;; (override selectively via `Grammar-Opts { ..default-grammar-opts, max-depth = 64 }`).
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

;;; Top-down + bottom-up contextual action context passed to `grammar-walk-with` reducers.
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

; Internal FBIP helper grouping ordered `(rule, val)` pairs by rule name in
; O(N log K) without quadratic list copying.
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

; Internal FBIP helper grouping ordered `(rule, alias, val)` entries into a
; `Map[String, List[a]]` keyed by both `rule` and optional `$<alias>=<rule>` name.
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

__grammar-typed-parse = g rule-name red input ->
    match grammar-parse-result g rule-name input do
        | Err e -> Err e
        | Ok root -> match red root do
            | Ok v -> Ok v
            | Err msg -> Err (Parse-Error {
                kind = "cst-mismatch",
                offset = 0,
                line = 1,
                col = 1,
                rule = rule-name,
                expected = [],
                found = "",
                committed = false,
                message = msg,
            })
        end
    end

std = mod do
    @pub { grammar }
    grammar = mod do
        @pub {
            default-grammar-opts, default-opts, span-text, span-capture,
            action-one, action-all, action-cap,
            grammar-reduce-tree, reduce-tree,
            grammar-reduce-tree-map, reduce-tree-map,
            grammar-parse-with, parse-with,
            grammar-parse-with-map, parse-with-map,
            grammar-parse-with-result, parse-with-result,
            grammar-parse-with-result-map, parse-with-result-map,
            grammar-parse-with-opts, parse-with-opts,
            grammar-parse-with-opts-map, parse-with-opts-map,
            grammar-reduce-spans, reduce-spans,
            grammar-reduce-spans-map, reduce-spans-map,
            grammar-walk-with, walk-with,
            grammar-walk-with-map, walk-with-map,
        }

        ;;; Default resource bounds for `grammar-parse-opts` and
        ;;; `grammar-parse-spans-opts`.
        default-grammar-opts = Grammar-Opts {
            max-depth = 96,
            max-steps = 5000000,
            max-bytes = 16777216,
        }

        ;;; Short alias for `default-grammar-opts`.
        default-opts = default-grammar-opts

        ;;; O(1) UTF-8 byte-slice text extraction for a zero-copy `Span-Node`.
        span-text = input node -> match node do
            | Span-Node info -> option-or "" (str-byte-slice-opt info.start info.end input)
        end

        ;;; O(1) UTF-8 byte-slice named capture extraction for a zero-copy `Span-Node`.
        span-capture = input key node -> match node do
            | Span-Node info -> match map-get key info.captures do
                | Some (s, e) -> str-byte-slice-opt s e input
                | None -> None
            end
        end

        ;;; Safe single-child lookup helper for dynamic `Action-Ctx` reducers.
        action-one = key ctx -> match map-get key ctx.made do
            | Some [v, .._] -> Some v
            | _ -> None
        end

        ;;; Safe multi-child lookup helper for dynamic `Action-Ctx` reducers.
        action-all = key ctx -> match map-get key ctx.made do
            | Some vs -> vs
            | None -> []
        end

        ;;; Safe named capture lookup helper for dynamic `Action-Ctx` reducers.
        action-cap = key ctx -> map-get key ctx.captures

        ;;; Pure bottom-up `Actions` reducer over a `Parse-Node` CST taking a
        ;;; `Map[String, Action-Ctx[a] -> a]` (supporting uppercase `TOP` and
        ;;; Raku `rule:sym<...>` multi rule names).
        grammar-reduce-tree-map = action-map fallback root -> do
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

        ;;; Short alias for `grammar-reduce-tree-map`.
        reduce-tree-map = grammar-reduce-tree-map

        ;;; Pure bottom-up `Actions` reducer over an already-parsed `Parse-Node` CST.
        grammar-reduce-tree = actions fallback root ->
            grammar-reduce-tree-map (record-to-map actions) fallback root

        ;;; Short alias for `grammar-reduce-tree`.
        reduce-tree = grammar-reduce-tree

        ;;; Pure KikkoScript corollary to Raku `Actions` taking a `Map[String, ...]`
        ;;; of rule reducers (supporting `TOP` and `:sym<...>` rule names).
        grammar-parse-with-map = grammar start-rule action-map fallback input ->
            match grammar-parse-tree grammar start-rule input do
                | Some root -> Some (grammar-reduce-tree-map action-map fallback root)
                | None -> None
            end

        ;;; Short alias for `grammar-parse-with-map`.
        parse-with-map = grammar-parse-with-map

        ;;; Pure KikkoScript corollary to Raku `Actions`: runs a record of pure
        ;;; rule-reduction functions bottom-up over the matched `Parse-Node` tree.
        grammar-parse-with = grammar start-rule actions fallback input ->
            grammar-parse-with-map grammar start-rule (record-to-map actions) fallback input

        ;;; Short alias for `grammar-parse-with`.
        parse-with = grammar-parse-with

        ;;; Pure `Result`-returning corollary to `grammar-parse-with-map` taking
        ;;; a `Map[String, ...]` of rule reducers (supporting `TOP` and `:sym<...>`).
        grammar-parse-with-result-map = grammar start-rule action-map fallback input ->
            match grammar-parse-result grammar start-rule input do
                | Ok root -> Ok (grammar-reduce-tree-map action-map fallback root)
                | Err err -> Err err
            end

        ;;; Short alias for `grammar-parse-with-result-map`.
        parse-with-result-map = grammar-parse-with-result-map

        ;;; Pure `Result`-returning corollary to `grammar-parse-with`: parses
        ;;; with `grammar-parse-result` and returns `Ok reduced` or `Err Parse-Error`.
        grammar-parse-with-result = grammar start-rule actions fallback input ->
            grammar-parse-with-result-map grammar start-rule (record-to-map actions) fallback input

        ;;; Short alias for `grammar-parse-with-result`.
        parse-with-result = grammar-parse-with-result

        ;;; Bounded `Result`-returning corollary to `grammar-parse-with-map` taking
        ;;; a `Map[String, ...]` of rule reducers (supporting `TOP` and `:sym<...>`).
        grammar-parse-with-opts-map = opts grammar start-rule action-map fallback input ->
            match grammar-parse-opts opts grammar start-rule input do
                | Ok root -> Ok (grammar-reduce-tree-map action-map fallback root)
                | Err err -> Err err
            end

        ;;; Short alias for `grammar-parse-with-opts-map`.
        parse-with-opts-map = grammar-parse-with-opts-map

        ;;; Bounded `Result`-returning corollary to `grammar-parse-with`: parses
        ;;; with `grammar-parse-opts opts` and reduces the `Parse-Node` tree bottom-up.
        grammar-parse-with-opts = opts grammar start-rule actions fallback input ->
            grammar-parse-with-opts-map opts grammar start-rule (record-to-map actions) fallback input

        ;;; Short alias for `grammar-parse-with-opts`.
        parse-with-opts = grammar-parse-with-opts

        ;;; Pure zero-copy bottom-up `Actions` reducer over a `Span-Node` CST
        ;;; taking a `Map[String, Span-Action-Ctx[a] -> a]`.
        grammar-reduce-spans-map = action-map fallback root -> do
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

        ;;; Short alias for `grammar-reduce-spans-map`.
        reduce-spans-map = grammar-reduce-spans-map

        ;;; Pure zero-copy bottom-up `Actions` reducer over a `Span-Node` CST.
        grammar-reduce-spans = actions fallback root ->
            grammar-reduce-spans-map (record-to-map actions) fallback root

        ;;; Short alias for `grammar-reduce-spans`.
        reduce-spans = grammar-reduce-spans

        ;;; Pure top-down + bottom-up contextual walker over a `Parse-Node` CST
        ;;; taking a `Map[String, Action-Env-Ctx[e, a] -> a]`.
        grammar-walk-with-map = env0 enter action-map fallback root -> do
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

        ;;; Short alias for `grammar-walk-with-map`.
        walk-with-map = grammar-walk-with-map

        ;;; Pure top-down + bottom-up contextual walker over a `Parse-Node` CST.
        grammar-walk-with = env0 enter actions fallback root ->
            grammar-walk-with-map env0 enter (record-to-map actions) fallback root

        ;;; Short alias for `grammar-walk-with`.
        walk-with = grammar-walk-with
    end
end
