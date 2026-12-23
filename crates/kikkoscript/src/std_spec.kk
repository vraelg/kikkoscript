;;;; Pure zero-`mut` data-driven specification and validation module (`std.spec`).
;;;;
;;;; Import with `use std.spec.{..}` or selective imports such as
;;;; `use std.spec.{ pred, matching, spec-all, spec-and, spec-or, spec-keys, spec-by, spec-prism, coll-of, is-valid, explain-data, explain-str, validate, assert-spec }`.
;;;; Lazily loaded (together with `std.pred`) when a script references `std.spec`
;;;; or any spec type (`Spec`, `Spec-Problem`, `Spec-Report`, `Keys-Spec`).
;;;;
;;;; Reuses `std.pred.Accepts` (`~~`) in both directions:
;;;; - `matching :net/port "TCP port" (in-range 1 65535)` wraps any `Accepts`
;;;;   matcher (`/regex/`, `#{...}` set, `Int-Range`, `Map`, predicate, or custom
;;;;   `impl Accepts`) into a named `Spec`.
;;;; - `impl Accepts for [Spec[a], a]` lets every `Spec[a]` participate directly in
;;;;   `val ~~ my-spec` and `xs |> filter (matches my-spec)`.

;;; Single validation failure reported inside `Spec-Report.problems`.
record Spec-Problem = {
    path :: List[Keyword | Int | String],
    via :: List[Keyword],
    pred :: String,
    val :: String,
    message :: String,
}

;;; Structured validation failure report returned by `explain-data` and
;;; `validate`, and raised as `:std.spec/invalid` by `assert-spec`.
record Spec-Report = {
    spec :: Keyword,
    value :: String,
    problems :: List[Spec-Problem],
}

;;; First-class composable validator for values of type `a`.
;;; Carries a qualified `:ns/name` tag, human-readable description, and a pure
;;; `check path via value -> List[Spec-Problem]` validation function.
record Spec[a] = {
    name :: Keyword,
    desc :: String,
    check :: List[Keyword | Int | String] -> List[Keyword] -> a -> List[Spec-Problem],
}

;;; Data-driven open or closed map specification (Clojure `s/keys` equivalent).
;;; - `req`: required keys (missing keys report `:std.spec/missing-key`)
;;; - `opt`: optional keys (validated via `specs` when present)
;;; - `specs`: per-key validators keyed by qualified `:ns/name` keyword
;;; - `closed`: when `true`, rejects keys not listed in `req`, `opt`, or `specs`
record Keys-Spec[v] = {
    req :: List[Keyword],
    opt :: List[Keyword],
    specs :: Map[Keyword, Spec[v]],
    closed :: Bool,
}

std = mod do
    @pub { spec }
    spec = mod do
        @pub use pred.{ Accepts }
        use pred.{ accepts, matches }

        @pub {
            spec-pred, spec-pred as pred, matching, named,
            regex-spec, one-of-spec, in-range-spec,
            spec-and, spec-all, spec-or,
            spec-option, spec-result,
            spec-by, spec-prism,
            coll-of, coll-bounded, set-of, map-of,
            tuple2, tuple3,
            spec-keys, req-key, opt-key, closed-keys,
            is-valid, explain-data, explain-str, validate, assert-spec,
        }

        push-key :: Keyword -> List[Keyword | Int | String] -> List[Keyword | Int | String]
        push-key = seg path -> [..path, seg]

        push-idx :: Int -> List[Keyword | Int | String] -> List[Keyword | Int | String]
        push-idx = seg path -> [..path, seg]

        push-str :: String -> List[Keyword | Int | String] -> List[Keyword | Int | String]
        push-str = seg path -> [..path, seg]

        mk-problem :: List[Keyword | Int | String] -> List[Keyword] -> String -> String -> String -> Spec-Problem
        mk-problem = path via desc rendered msg -> Spec-Problem {
            path = path,
            via = via,
            pred = desc,
            val = rendered,
            message = msg,
        }

        fmt-path-seg :: (Keyword | Int | String) -> String
        fmt-path-seg = seg -> match seg do
            | k if is-keyword k -> to-string k
            | n if is-int n -> "[" ~ to-string n ~ "]"
            | s -> s
        end

        fmt-path :: List[Keyword | Int | String] -> String
        fmt-path = path -> if is-empty path do
            "<root>"
        else
            str-join " " (map fmt-path-seg path)
        end

        fmt-via :: List[Keyword] -> String
        fmt-via = via -> "[" ~ str-join " " (map to-string via) ~ "]"

        fmt-problem :: Spec-Problem -> String
        fmt-problem = p ->
            "  at " ~ fmt-path p.path ~ " via " ~ fmt-via p.via ~ ": " ~ p.message

        ;;; Returns `Some Spec-Report` when `val` fails `spec`, or `None` when valid.
        explain-data :: Spec[a] -> a -> Option[Spec-Report]
        explain-data = s val -> do
            probs = s.check [] [] val
            if is-empty probs do
                None
            else
                Some (Spec-Report {
                    spec = s.name,
                    value = inspect val,
                    problems = probs,
                })
            end
        end

        ;;; Returns `true` when `val` satisfies `spec`.
        is-valid :: Spec[a] -> a -> Bool
        is-valid = s val -> is-empty (s.check [] [] val)

        impl Accepts for [Spec[a], a] do
            accepts = s val -> is-valid s val
        end

        ;;; Returns `"Success"` when valid, or a multi-line human-readable report
        ;;; describing every validation problem.
        explain-str :: Spec[a] -> a -> String
        explain-str = s val -> match explain-data s val do
            | None -> "Success"
            | Some report ->
                "Spec " ~ to-string report.spec ~ " failed for " ~ report.value ~ ":\n"
                ~ str-join "\n" (map fmt-problem report.problems)
        end

        ;;; Validates `val` against `spec`, returning `Ok val` or `Err Spec-Report`.
        validate :: Spec[a] -> a -> Result[a, Spec-Report]
        validate = s val -> match explain-data s val do
            | None -> Ok val
            | Some report -> Err report
        end

        ;;; Validates `val` against `spec`, returning `val` unchanged on success or
        ;;; raising `:std.spec/invalid` with a `Spec-Report` payload and a
        ;;; `:use-value` restart on failure.
        assert-spec :: Spec[a] -> a -> a can raise :std.spec/invalid
        assert-spec = s val -> do
            on-restart do
                | :use-value replacement -> replacement
            end
            match explain-data s val do
                | None -> val
                | Some report -> raise :std.spec/invalid report
            end
        end

        ;;; Builds a named `Spec[a]` from a pure predicate function `a -> Bool`.
        spec-pred :: Keyword -> String -> (a -> Bool) -> Spec[a]
        spec-pred = tag desc check-fn -> Spec {
            name = tag,
            desc = desc,
            check = path via val -> if check-fn val do
                []
            else
                rendered = inspect val
                [mk-problem path [..via, tag] desc rendered (
                    "Value " ~ rendered ~ " failed " ~ desc
                )]
            end,
        }

        ;;; Builds a named `Spec[a]` from any pure `std.pred.Accepts` matcher
        ;;; (`/regex/`, `#{...}` set, `in-range lo hi`, `Map`, predicate, or custom
        ;;; `impl Accepts`).
        matching :: Accepts[pat, a] can () => Keyword -> String -> pat -> Spec[a]
        matching = tag desc pat -> Spec {
            name = tag,
            desc = desc,
            check = path via val -> if accepts pat val do
                []
            else
                rendered = inspect val
                [mk-problem path [..via, tag] desc rendered (
                    "Value " ~ rendered ~ " did not match " ~ desc
                )]
            end,
        }

        ;;; Re-tags `inner` under qualified keyword `tag`, recording `tag` in `via`.
        named :: Keyword -> Spec[a] -> Spec[a]
        named = tag inner -> Spec {
            name = tag,
            desc = inner.desc,
            check = path via val -> inner.check path [..via, tag] val,
        }

        ;;; Builds a named `Spec[String]` matching a compiled Raku `/regex/`.
        regex-spec :: Keyword -> String -> Regex -> Spec[String]
        regex-spec = tag desc rx -> matching tag desc rx

        ;;; Builds a named `Spec[a]` requiring membership in persistent `Set[a]`.
        one-of-spec :: Keyword -> String -> Set[a] -> Spec[a]
        one-of-spec = tag desc allowed -> matching tag desc allowed

        ;;; Builds a named `Spec[Int]` requiring `lo <= n <= hi`.
        in-range-spec :: Keyword -> String -> Int -> Int -> Spec[Int]
        in-range-spec = tag desc lo hi -> matching tag desc (pred.in-range lo hi)

        ;;; Short-circuiting sequential conjunction (Clojure `s/and`): stops at the
        ;;; first failing spec in `specs`.
        spec-and :: Keyword -> List[Spec[a]] -> Spec[a]
        spec-and = tag specs -> Spec {
            name = tag,
            desc = "and " ~ to-string tag,
            check = path via val -> do
                next-via = [..via, tag]
                go = remaining -> match remaining do
                    | [] -> []
                    | [s, ..more] -> do
                        probs = s.check path next-via val
                        if is-empty probs do go more else probs end
                    end
                end
                go specs
            end,
        }

        ;;; Accumulating conjunction: runs every spec in `specs` and collects all
        ;;; validation problems in order.
        spec-all :: Keyword -> List[Spec[a]] -> Spec[a]
        spec-all = tag specs -> Spec {
            name = tag,
            desc = "all " ~ to-string tag,
            check = path via val -> do
                next-via = [..via, tag]
                concat (map (s -> s.check path next-via val) specs)
            end,
        }

        ;;; Tagged disjunction (Clojure `s/or`): succeeds on the first matching
        ;;; `(branch-tag, spec)` entry, or reports all failed branches tagged with
        ;;; their branch keyword in `via`.
        spec-or :: Keyword -> List[(Keyword, Spec[a])] -> Spec[a]
        spec-or = tag branches -> Spec {
            name = tag,
            desc = "or " ~ to-string tag,
            check = path via val -> do
                next-via = [..via, tag]
                go = (acc, remaining) -> match remaining do
                    | [] -> if is-empty acc do
                        [mk-problem path next-via ("or " ~ to-string tag) (inspect val) (
                            "No branches defined for " ~ to-string tag
                        )]
                    else
                        acc
                    end
                    | [(branch-tag, s), ..more] -> do
                        probs = s.check path [..next-via, branch-tag] val
                        if is-empty probs do
                            []
                        else
                            go (acc ++ probs, more)
                        end
                    end
                end
                go ([], branches)
            end,
        }

        ;;; Validates `Option[a]`: accepts `None`, and validates `Some x` with `inner`.
        spec-option :: Spec[a] -> Spec[Option[a]]
        spec-option = inner -> Spec {
            name = inner.name,
            desc = "Option[" ~ inner.desc ~ "]",
            check = path via opt -> match opt do
                | None -> []
                | Some val -> inner.check path [..via, :std.spec/some] val
            end,
        }

        ;;; Validates `Result[a, e]`: validates `Ok x` with `ok-spec` and `Err e` with `err-spec`.
        spec-result :: Spec[a] -> Spec[e] -> Spec[Result[a, e]]
        spec-result = ok-spec err-spec -> Spec {
            name = :std.spec/result,
            desc = "Result[" ~ ok-spec.desc ~ ", " ~ err-spec.desc ~ "]",
            check = path via res -> match res do
                | Ok val -> ok-spec.check path [..via, :std.spec/ok] val
                | Err reason -> err-spec.check path [..via, :std.spec/err] reason
            end,
        }

        ;;; Projects a field or derived value via `proj` (such as `.port`) and
        ;;; validates it with `inner`, pushing `key-tag` onto `path`.
        spec-by :: Keyword -> (a -> b) -> Spec[b] -> Spec[a]
        spec-by = key-tag proj inner -> Spec {
            name = key-tag,
            desc = to-string key-tag ~ ": " ~ inner.desc,
            check = path via val -> inner.check (push-key key-tag path) via (proj val),
        }

        ;;; Narrows a union, `Json`, or ADT value with `extract :: a -> Option[b]`
        ;;; before running `inner :: Spec[b]`.
        spec-prism :: Keyword -> String -> (a -> Option[b]) -> Spec[b] -> Spec[a]
        spec-prism = tag expected-desc extract inner -> Spec {
            name = tag,
            desc = expected-desc,
            check = path via val -> match extract val do
                | Some narrowed -> inner.check path via narrowed
                | None -> do
                    rendered = inspect val
                    [mk-problem path [..via, tag] expected-desc rendered (
                        "Expected " ~ expected-desc ~ ", found " ~ rendered
                    )]
                end
            end,
        }

        ;;; Validates every element of `List[a]` against `elem-spec`, recording 0-based
        ;;; element indices in `path`.
        coll-of :: Keyword -> Spec[a] -> Spec[List[a]]
        coll-of = tag elem-spec -> Spec {
            name = tag,
            desc = "list of " ~ elem-spec.desc,
            check = path via xs -> do
                next-via = [..via, tag]
                go = (idx, acc, remaining) -> match remaining do
                    | [] -> acc
                    | [item, ..tail-items] -> do
                        probs = elem-spec.check (push-idx idx path) next-via item
                        go (idx + 1, acc ++ probs, tail-items)
                    end
                end
                go (0, [], xs)
            end,
        }

        ;;; Validates a list's length bounds (`min-len <= count xs`, and `<= max`
        ;;; when `max-len` is `Some max`) and every element against `elem-spec`.
        coll-bounded :: Keyword -> Int -> Option[Int] -> Spec[a] -> Spec[List[a]]
        coll-bounded = tag min-len max-len elem-spec -> Spec {
            name = tag,
            desc = "bounded list of " ~ elem-spec.desc,
            check = path via xs -> do
                next-via = [..via, tag]
                len = count xs
                min-probs = if len < min-len do
                    [mk-problem path [..next-via, :std.spec/min-count] (
                        "min-count " ~ to-string min-len
                    ) (inspect xs) (
                        "Expected at least " ~ to-string min-len ~ " item(s), found " ~ to-string len
                    )]
                else
                    []
                end
                max-probs = match max-len do
                    | Some limit if len > limit ->
                        [mk-problem path [..next-via, :std.spec/max-count] (
                            "max-count " ~ to-string limit
                        ) (inspect xs) (
                            "Expected at most " ~ to-string limit ~ " item(s), found " ~ to-string len
                        )]
                    | _ -> []
                end
                elem-probs = (coll-of tag elem-spec).check path via xs
                min-probs ++ max-probs ++ elem-probs
            end,
        }

        ;;; Validates every member of `Set[a]` against `elem-spec`.
        set-of :: Keyword -> Spec[a] -> Spec[Set[a]]
        set-of = tag elem-spec -> Spec {
            name = tag,
            desc = "set of " ~ elem-spec.desc,
            check = path via s -> do
                next-via = [..via, tag]
                concat (map (item -> elem-spec.check path next-via item) (set-to-list s))
            end,
        }

        ;;; Validates every key and value of `Map[k, v]` against `key-spec` and `val-spec`.
        map-of :: Keyword -> Spec[k] -> Spec[v] -> Spec[Map[k, v]]
        map-of = tag key-spec val-spec -> Spec {
            name = tag,
            desc = "map of " ~ key-spec.desc ~ " -> " ~ val-spec.desc,
            check = path via m -> do
                next-via = [..via, tag]
                concat (map (
                    (k, v) -> do
                        k-probs = key-spec.check (push-key :std.spec/key path) next-via k
                        v-probs = val-spec.check (push-str (inspect k) path) next-via v
                        k-probs ++ v-probs
                    end
                ) (map-entries m))
            end,
        }

        ;;; Validates a 2-tuple `(a, b)` positionally, recording `0` and `1` in `path`.
        tuple2 :: Keyword -> Spec[a] -> Spec[b] -> Spec[(a, b)]
        tuple2 = tag s0 s1 -> Spec {
            name = tag,
            desc = "(" ~ s0.desc ~ ", " ~ s1.desc ~ ")",
            check = path via (a, b) -> do
                next-via = [..via, tag]
                s0.check (push-idx 0 path) next-via a ++ s1.check (push-idx 1 path) next-via b
            end,
        }

        ;;; Validates a 3-tuple `(a, b, c)` positionally, recording `0`, `1`, and `2` in `path`.
        tuple3 :: Keyword -> Spec[a] -> Spec[b] -> Spec[c] -> Spec[(a, b, c)]
        tuple3 = tag s0 s1 s2 -> Spec {
            name = tag,
            desc = "(" ~ s0.desc ~ ", " ~ s1.desc ~ ", " ~ s2.desc ~ ")",
            check = path via (a, b, c) -> do
                next-via = [..via, tag]
                s0.check (push-idx 0 path) next-via a
                    ++ s1.check (push-idx 1 path) next-via b
                    ++ s2.check (push-idx 2 path) next-via c
            end,
        }

        ;;; Requires `key` to exist in a `Map[Keyword, v]` and validates its value via `val-spec`.
        req-key :: Keyword -> Spec[v] -> Spec[Map[Keyword, v]]
        req-key = key val-spec -> Spec {
            name = key,
            desc = "required key " ~ to-string key,
            check = path via m -> match map-get key m do
                | None -> [mk-problem (push-key key path) [..via, :std.spec/missing-key] (
                    "contains key " ~ to-string key
                ) (inspect m) (
                    "Missing required key " ~ to-string key
                )]
                | Some v -> val-spec.check (push-key key path) via v
            end,
        }

        ;;; Validates `key` via `val-spec` whenever present in a `Map[Keyword, v]`.
        opt-key :: Keyword -> Spec[v] -> Spec[Map[Keyword, v]]
        opt-key = key val-spec -> Spec {
            name = key,
            desc = "optional key " ~ to-string key,
            check = path via m -> match map-get key m do
                | None -> []
                | Some v -> val-spec.check (push-key key path) via v
            end,
        }

        ;;; Rejects any key in a `Map[Keyword, v]` not listed in `allowed-keys`.
        closed-keys :: List[Keyword] -> Spec[Map[Keyword, v]]
        closed-keys = allowed-keys -> do
            allowed = set-from allowed-keys
            Spec {
                name = :std.spec/closed-keys,
                desc = "closed keys",
                check = path via m -> concat (map (
                    (k, v) -> if set-has k allowed do
                        []
                    else
                        [mk-problem (push-key k path) [..via, :std.spec/unknown-key] "known key" (inspect v) (
                            "Unexpected unknown key " ~ to-string k
                        )]
                    end
                ) (map-entries m)),
            }
        end

        ;;; Data-driven open or closed keyword-map validator (Clojure `s/keys`).
        ;;; Checks all `ks.req` keys for presence, validates every present key
        ;;; registered in `ks.specs`, and (when `ks.closed` is `true`) rejects
        ;;; unknown keys not in `ks.req`, `ks.opt`, or `ks.specs`.
        spec-keys :: Keyword -> Keys-Spec[v] -> Spec[Map[Keyword, v]]
        spec-keys = tag ks -> do
            req-keys = distinct ks.req
            allowed = set-union (set-from req-keys) (set-union (set-from ks.opt) (set-from (map-keys ks.specs)))
            Spec {
                name = tag,
                desc = "keys " ~ to-string tag,
                check = path via m -> do
                    next-via = [..via, tag]
                    missing-probs = concat (map (
                        k -> if map-has k m do
                            []
                        else
                            [mk-problem (push-key k path) [..next-via, :std.spec/missing-key] (
                                "contains key " ~ to-string k
                            ) (inspect m) (
                                "Missing required key " ~ to-string k
                            )]
                        end
                    ) req-keys)
                    value-probs = concat (map (
                        (k, val-spec) -> match map-get k m do
                            | Some v -> val-spec.check (push-key k path) next-via v
                            | None -> []
                        end
                    ) (map-entries ks.specs))
                    unknown-probs = if ks.closed do
                        concat (map (
                            (k, v) -> if set-has k allowed do
                                []
                            else
                                [mk-problem (push-key k path) [..next-via, :std.spec/unknown-key] "known key" (inspect v) (
                                    "Unexpected unknown key " ~ to-string k
                                )]
                            end
                        ) (map-entries m))
                    else
                        []
                    end
                    missing-probs ++ value-probs ++ unknown-probs
                end,
            }
        end
    end
end
