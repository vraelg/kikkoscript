;;;; KikkoScript Standard ii Inert Data Module (`std.ii`).
;;;;
;;;; Lazily loaded only when referenced (`std.ii`, `use std.ii.{..}`, or `II`
;;;; ADT types). Backed by `#![no_std]` native `.ii` builtins (`ii-parse`,
;;;; `ii-stringify`, `ii-stringify-pretty`, `ii-format`) supporting `;` line
;;;; comments, `true`/`false`, exact `Rat` decimals (`0.1`), `'raw'` strings,
;;;; Raku-tier `"""..."""` / `'''...'''` dedenting heredocs, `:ns/kw` keywords,
;;;; `[...]` lists, `{ :k v }` maps, `#{...}` sets, `#:ns{...}` namespaced maps,
;;;; `#_` discard, nominal `Record { k = v }`, `Some`/`None`, and extensible
;;;; tagged literals (`#inst`, `#uuid`, host-registered custom tags).

type II =
    | II-Unit
    | II-Bool Bool
    | II-Int Int
    | II-Rat Rat
    | II-Float Float
    | II-Str String
    | II-Keyword Keyword
    | II-List List[II]
    | II-Map Map[II, II]
    | II-Set Set[II]
    | II-Record (String, Map[String, II])
    | II-Some II
    | II-None
    | II-Tag (String, II)

std = mod do
    @pub { ii }
    ii = mod do
        @pub {
            parse, parse-with, parse-strict, resolve-tags, resolve-tags-strict,
            stringify, stringify-pretty, format,
            get-key, get-kw, get-field, get-index, get-in,
            as-bool, as-int, as-rat, as-float, as-string, as-keyword,
            as-list, as-map, as-set, as-record, as-option, as-tag,
        }

        ;;; Parses an inert `.ii` string into an `II` value, validating built-in
        ;;; `#inst`, `#uuid`, `#rat`, and `#float` tags and running any custom
        ;;; tags registered on the executing Rust `Host`.
        parse :: String -> Result[II, String]
        parse = input -> ii-parse input

        ;;; Serializes an `II` value into compact single-line `.ii` text.
        stringify :: II -> String
        stringify = val -> ii-stringify val

        ;;; Serializes an `II` value into canonical 4-space indented `.ii` text.
        stringify-pretty :: II -> String
        stringify-pretty = val -> ii-stringify-pretty val

        ;;; Formats an inert `.ii` document in canonical 4-space style while
        ;;; preserving `;` comments, `#_` discards, `#:ns{...}` prefixes, and
        ;;; literal spellings.
        format :: String -> Result[String, String]
        format = input -> ii-format input

        resolve-inner = (strict, handlers, val) -> do
            resolve-list = (rem, acc) -> match rem do
                | [] -> Ok (list-reverse acc)
                | [x, ..more] -> match resolve-inner (strict, handlers, x) do
                    | Ok rx -> resolve-list (more, [rx, ..acc])
                    | Err e -> Err e
                end
            end
            resolve-set = (rem, acc) -> match rem do
                | [] -> Ok acc
                | [x, ..more] -> match resolve-inner (strict, handlers, x) do
                    | Ok rx ->
                        if set-has rx acc do
                            Err "Duplicate element in set after tag resolution"
                        else
                            resolve-set (more, set-conj rx acc)
                        end
                    | Err e -> Err e
                end
            end
            resolve-map = (rem, acc) -> match rem do
                | [] -> Ok acc
                | [(k, v), ..more] -> match resolve-inner (strict, handlers, k) do
                    | Err e -> Err e
                    | Ok rk ->
                        if map-has rk acc do
                            Err "Duplicate key in map after tag resolution"
                        else
                            match resolve-inner (strict, handlers, v) do
                                | Err e -> Err e
                                | Ok rv -> resolve-map (more, map-assoc rk rv acc)
                            end
                        end
                end
            end
            resolve-fields = (rem, acc) -> match rem do
                | [] -> Ok acc
                | [(k, v), ..more] -> match resolve-inner (strict, handlers, v) do
                    | Err e -> Err e
                    | Ok rv -> resolve-fields (more, map-assoc k rv acc)
                end
            end
            match val do
                | II-List xs -> match resolve-list (xs, []) do
                    | Ok rxs -> Ok (II-List rxs)
                    | Err e -> Err e
                end
                | II-Set s -> match resolve-set (set-to-list s, #{}) do
                    | Ok rs -> Ok (II-Set rs)
                    | Err e -> Err e
                end
                | II-Map m -> match resolve-map (map-entries m, {}) do
                    | Ok rm -> Ok (II-Map rm)
                    | Err e -> Err e
                end
                | II-Record (name, fields) -> match resolve-fields (map-entries fields, {}) do
                    | Ok rf -> Ok (II-Record (name, rf))
                    | Err e -> Err e
                end
                | II-Some inner -> match resolve-inner (strict, handlers, inner) do
                    | Ok ri -> Ok (II-Some ri)
                    | Err e -> Err e
                end
                | II-Tag (tag, inner) -> match resolve-inner (strict, handlers, inner) do
                    | Err e -> Err e
                    | Ok ri -> match map-get tag handlers do
                        | Some f -> f ri
                        | None ->
                            if strict and tag != "inst" and tag != "uuid" do
                                Err ("Unknown ii tag `#" ~ tag ~ "`")
                            else
                                Ok (II-Tag (tag, ri))
                            end
                    end
                end
                | other -> Ok other
            end
        end

        ;;; Recursively transforms matching `II-Tag` nodes bottom-up through
        ;;; script-provided tag handlers, leaving unregistered tags intact.
        resolve-tags :: Map[String, II -> Result[II, String]] -> II -> Result[II, String]
        resolve-tags = handlers val -> resolve-inner (false, handlers, val)

        ;;; Recursively transforms `II-Tag` nodes bottom-up through `handlers`,
        ;;; rejecting any unknown tag other than built-in `#inst` and `#uuid`.
        resolve-tags-strict :: Map[String, II -> Result[II, String]] -> II -> Result[II, String]
        resolve-tags-strict = handlers val -> resolve-inner (true, handlers, val)

        ;;; Parses an `.ii` document and applies script-provided tag `handlers`.
        parse-with :: Map[String, II -> Result[II, String]] -> String -> Result[II, String]
        parse-with = handlers input -> match parse input do
            | Ok val -> resolve-tags handlers val
            | Err e -> Err e
        end

        ;;; Parses an `.ii` document and strictly resolves all custom tags using
        ;;; `handlers`, rejecting unregistered tags (except `#inst` and `#uuid`).
        parse-strict :: Map[String, II -> Result[II, String]] -> String -> Result[II, String]
        parse-strict = handlers input -> match parse input do
            | Ok val -> resolve-tags-strict handlers val
            | Err e -> Err e
        end

        ;;; Looks up an arbitrary `II` key in an `II-Map`, returning `None` for
        ;;; non-maps or missing keys.
        get-key :: II -> II -> Option[II]
        get-key = key val -> match val do
            | II-Map m -> map-get key m
            | _ -> None
        end

        ;;; Looks up a keyword key (e.g. `:db/host`) in an `II-Map`.
        get-kw :: Keyword -> II -> Option[II]
        get-kw = kw val -> get-key (II-Keyword kw) val

        ;;; Looks up a named field in an `II-Record` or a string key in an `II-Map`.
        get-field :: String -> II -> Option[II]
        get-field = name val -> match val do
            | II-Record (_, fields) -> map-get name fields
            | II-Map m -> map-get (II-Str name) m
            | _ -> None
        end

        ;;; Looks up element `idx` in an `II-List`, returning `None` when out of
        ;;; bounds or when `val` is not an `II-List`.
        get-index :: Int -> II -> Option[II]
        get-index = idx val -> match val do
            | II-List xs -> do
                go = (i, rem) -> match rem do
                    | [] -> None
                    | [x, ..more] -> if i == 0 do Some x else go (i - 1, more) end
                end
                if idx < 0 do None else go (idx, xs) end
            end
            | _ -> None
        end

        ;;; Navigates a nested path across `II-Map` keys, `II-Record` fields
        ;;; (`II-Str`), and `II-List` indices (`II-Int`).
        get-in :: List[II] -> II -> Option[II]
        get-in = path val -> do
            step = (k, cur) -> match cur do
                | II-Map m -> map-get k m
                | II-Record (_, fields) -> match k do
                    | II-Str name -> map-get name fields
                    | _ -> None
                end
                | II-List _ -> match k do
                    | II-Int i -> get-index i cur
                    | _ -> None
                end
                | _ -> None
            end
            go = (rem, cur) -> match rem do
                | [] -> Some cur
                | [k, ..more] -> match step (k, cur) do
                    | Some next -> go (more, next)
                    | None -> None
                end
            end
            go (path, val)
        end

        ;;; Extracts a `Bool` from `II-Bool`.
        as-bool :: II -> Option[Bool]
        as-bool = val -> match val do
            | II-Bool b -> Some b
            | _ -> None
        end

        ;;; Extracts an `Int` from `II-Int`.
        as-int :: II -> Option[Int]
        as-int = val -> match val do
            | II-Int n -> Some n
            | _ -> None
        end

        ;;; Extracts a `Rat` from `II-Rat`.
        as-rat :: II -> Option[Rat]
        as-rat = val -> match val do
            | II-Rat r -> Some r
            | _ -> None
        end

        ;;; Extracts a `Float` from `II-Float`.
        as-float :: II -> Option[Float]
        as-float = val -> match val do
            | II-Float f -> Some f
            | _ -> None
        end

        ;;; Extracts a `String` from `II-Str`.
        as-string :: II -> Option[String]
        as-string = val -> match val do
            | II-Str s -> Some s
            | _ -> None
        end

        ;;; Extracts a `Keyword` from `II-Keyword`.
        as-keyword :: II -> Option[Keyword]
        as-keyword = val -> match val do
            | II-Keyword k -> Some k
            | _ -> None
        end

        ;;; Extracts a `List[II]` list from `II-List`.
        as-list :: II -> Option[List[II]]
        as-list = val -> match val do
            | II-List xs -> Some xs
            | _ -> None
        end

        ;;; Extracts a `Map[II, II]` from `II-Map`.
        as-map :: II -> Option[Map[II, II]]
        as-map = val -> match val do
            | II-Map m -> Some m
            | _ -> None
        end

        ;;; Extracts a `Set[II]` from `II-Set`.
        as-set :: II -> Option[Set[II]]
        as-set = val -> match val do
            | II-Set s -> Some s
            | _ -> None
        end

        ;;; Extracts `(name, fields)` from `II-Record`.
        as-record :: II -> Option[(String, Map[String, II])]
        as-record = val -> match val do
            | II-Record pair -> Some pair
            | _ -> None
        end

        ;;; Extracts `Option[II]` from `II-Some` / `II-None`.
        as-option :: II -> Option[Option[II]]
        as-option = val -> match val do
            | II-Some v -> Some (Some v)
            | II-None -> Some None
            | _ -> None
        end

        ;;; Extracts `(tag, payload)` from `II-Tag`.
        as-tag :: II -> Option[(String, II)]
        as-tag = val -> match val do
            | II-Tag pair -> Some pair
            | _ -> None
        end
    end
end
