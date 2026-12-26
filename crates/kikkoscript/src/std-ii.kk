;;;; KikkoScript Standard ii Inert Data Module (`std.ii`).
;;;;
;;;; Lazily loaded only when referenced (`std.ii`, `use std.ii.{..}`, or `II`
;;;; ADT types). Backed by `#![no_std]` native `.ii` builtins (`ii-parse`,
;;;; `ii-stringify`, `ii-stringify-pretty`, `ii-try-stringify`,
;;;; `ii-try-stringify-pretty`, `ii-format`) and lossless JSON interop
;;;; (`from-json`, `to-json`), supporting `;` line comments, `true`/`false`,
;;;; exact `Rat` decimals (`0.1`), `'raw'` strings, Raku-tier `"""..."""` /
;;;; `'''...'''` dedenting heredocs, `:ns/kw` keywords, `[...]` lists,
;;;; `{ :k v }` maps, `#{...}` sets, `#:ns{...}` namespaced maps, `#_` discard,
;;;; nominal `Record { k = v }`, `Some`/`None`, and extensible tagged literals
;;;; (`#inst`, `#uuid`, host-registered custom tags).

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
            stringify, stringify-pretty, try-stringify, try-stringify-pretty, format,
            from-json, from-json-str-strict, to-json, to-json-projected,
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

        ;;; Validates and serializes an `II` value into compact single-line `.ii`
        ;;; text, returning `Err` on invalid identifiers, tags, or built-in tag payloads.
        try-stringify :: II -> Result[String, String]
        try-stringify = val -> ii-try-stringify val

        ;;; Validates and serializes an `II` value into canonical 4-space indented
        ;;; `.ii` text, returning `Err` on invalid identifiers, tags, or built-in tag payloads.
        try-stringify-pretty :: II -> Result[String, String]
        try-stringify-pretty = val -> ii-try-stringify-pretty val

        ;;; Formats an inert `.ii` document in canonical 4-space style while
        ;;; preserving `;` comments, `#_` discards, `#:ns{...}` prefixes, and
        ;;; literal spellings.
        format :: String -> Result[String, String]
        format = input -> ii-format input

        ;;; Losslessly converts a `Json` value into an `II` value (`Json-Null`
        ;;; becomes `II-None`, `Json-Num` becomes `II-Float`, and `Json-Obj`
        ;;; keys become `II-Str` map keys).
        from-json :: Json -> II
        from-json = val -> do
            convert-list = (rem, acc) -> match rem do
                | [] -> list-reverse acc
                | [x, ..more] -> convert-list (more, [from-json x, ..acc])
            end
            convert-obj = (rem, acc) -> match rem do
                | [] -> acc
                | [(k, v), ..more] -> convert-obj (more, map-assoc (II-Str k) (from-json v) acc)
            end
            match val do
                | Json-Null -> II-None
                | Json-Bool b -> II-Bool b
                | Json-Int n -> II-Int n
                | Json-Num f -> II-Float f
                | Json-Str s -> II-Str s
                | Json-Arr xs -> II-List (convert-list (xs, []))
                | Json-Obj m -> II-Map (convert-obj (map-entries m, {}))
            end
        end

        ;;; Strictly parses an RFC 8259 JSON string (preserving exact 64-bit
        ;;; integers and rejecting duplicate keys at arbitrary nesting depth)
        ;;; and converts the parsed `Json` tree into an `II` value.
        from-json-str-strict :: String -> Result[II, String]
        from-json-str-strict = input -> match json-parse-exact-strict input do
            | Ok j -> Ok (from-json j)
            | Err e -> Err e
        end

        ;;; Converts a JSON-compatible `II` value into a `Json` value, returning
        ;;; `Err` for non-finite `II-Float`, non-string `II-Map` keys, or
        ;;; `.ii`-only variants (`II-Unit`, `II-Rat`, `II-Keyword`, `II-Set`,
        ;;; `II-Record`, `II-Some`, `II-Tag`).
        to-json :: II -> Result[Json, String]
        to-json = val -> do
            convert-list = (rem, acc) -> match rem do
                | [] -> Ok (list-reverse acc)
                | [x, ..more] -> match to-json x do
                    | Ok jx -> convert-list (more, [jx, ..acc])
                    | Err e -> Err e
                end
            end
            convert-map = (rem, acc) -> match rem do
                | [] -> Ok acc
                | [(k, v), ..more] -> match k do
                    | II-Str ks -> match to-json v do
                        | Ok jv -> convert-map (more, map-assoc ks jv acc)
                        | Err e -> Err e
                    end
                    | _ -> Err "Cannot convert II-Map with non-string key to JSON object"
                end
            end
            match val do
                | II-None -> Ok Json-Null
                | II-Bool b -> Ok (Json-Bool b)
                | II-Int n -> Ok (Json-Int n)
                | II-Float f ->
                    if is-finite f do
                        Ok (Json-Num f)
                    else
                        Err "Cannot convert non-finite II-Float to JSON"
                    end
                | II-Str s -> Ok (Json-Str s)
                | II-List xs -> match convert-list (xs, []) do
                    | Ok jxs -> Ok (Json-Arr jxs)
                    | Err e -> Err e
                end
                | II-Map m -> match convert-map (map-entries m, {}) do
                    | Ok jm -> Ok (Json-Obj jm)
                    | Err e -> Err e
                end
                | II-Unit -> Err "Cannot convert II-Unit to JSON"
                | II-Rat _ -> Err "Cannot convert II-Rat to JSON"
                | II-Keyword _ -> Err "Cannot convert II-Keyword to JSON"
                | II-Set _ -> Err "Cannot convert II-Set to JSON"
                | II-Record (name, _) -> Err ("Cannot convert II-Record `" ~ name ~ "` to JSON")
                | II-Some _ -> Err "Cannot convert II-Some to JSON"
                | II-Tag (tag, _) -> Err ("Cannot convert II-Tag `#" ~ tag ~ "` to JSON")
            end
        end

        ;;; Lossy-but-explicit projection from an arbitrary `II` value into a
        ;;; `Json` value:
        ;;; - `II-None` and `II-Unit` become `Json-Null`; `II-Some v` unwraps to `v`.
        ;;; - `II-Float` and `II-Rat` project to finite `Json-Num` (rejecting non-finite values).
        ;;; - `II-Keyword` projects to `Json-Str` (`"ns/name"` if namespaced, else `"name"`).
        ;;; - `II-Set` projects to `Json-Arr` in deterministic `set-to-list` order.
        ;;; - `II-Map` projects `II-Str` and `II-Keyword` keys to `Json-Obj`,
        ;;;   failing closed on key collisions and rejecting other key variants.
        ;;; - `II-Record (name, fields)` projects its field map directly to `Json-Obj`.
        ;;; - `II-Tag ("inst" | "uuid", II-Str s)` projects to `Json-Str s`; other
        ;;;   tags project to `Json-Obj { "$tag" (Json-Str tag), "$value" projected }`.
        to-json-projected :: II -> Result[Json, String]
        to-json-projected = val -> do
            project-kw = kw -> match keyword-ns kw do
                | Some ns -> ns ~ "/" ~ keyword-name kw
                | None -> keyword-name kw
            end
            convert-list = (rem, acc) -> match rem do
                | [] -> Ok acc
                | [x, ..more] -> match to-json-projected x do
                    | Ok jx -> convert-list (more, [..acc, jx])
                    | Err e -> Err e
                end
            end
            convert-map = (rem, acc) -> match rem do
                | [] -> Ok acc
                | [(k, v), ..more] -> do
                    key-res = match k do
                        | II-Str ks -> Ok ks
                        | II-Keyword kw -> Ok (project-kw kw)
                        | _ -> Err "Cannot project non-string/non-keyword II-Map key to JSON object"
                    end
                    match key-res do
                        | Err e -> Err e
                        | Ok ks ->
                            if map-has ks acc do
                                Err ("Duplicate projected JSON key: `" ~ ks ~ "`")
                            else
                                match to-json-projected v do
                                    | Ok jv -> convert-map (more, map-assoc ks jv acc)
                                    | Err e -> Err e
                                end
                            end
                    end
                end
            end
            convert-fields = (rem, acc) -> match rem do
                | [] -> Ok acc
                | [(k, v), ..more] -> match to-json-projected v do
                    | Ok jv -> convert-fields (more, map-assoc k jv acc)
                    | Err e -> Err e
                end
            end
            match val do
                | II-None -> Ok Json-Null
                | II-Unit -> Ok Json-Null
                | II-Bool b -> Ok (Json-Bool b)
                | II-Int n -> Ok (Json-Int n)
                | II-Float f ->
                    if is-finite f do
                        Ok (Json-Num f)
                    else
                        Err "Cannot project non-finite Float to JSON"
                    end
                | II-Rat r -> do
                    f = rat-to-float r
                    if is-finite f do
                        Ok (Json-Num f)
                    else
                        Err "Cannot project non-finite Rat to JSON"
                    end
                end
                | II-Str s -> Ok (Json-Str s)
                | II-Keyword kw -> Ok (Json-Str (project-kw kw))
                | II-Some inner -> to-json-projected inner
                | II-List xs -> match convert-list (xs, []) do
                    | Ok jxs -> Ok (Json-Arr jxs)
                    | Err e -> Err e
                end
                | II-Set s -> match convert-list (set-to-list s, []) do
                    | Ok jxs -> Ok (Json-Arr jxs)
                    | Err e -> Err e
                end
                | II-Map m -> match convert-map (map-entries m, {}) do
                    | Ok jm -> Ok (Json-Obj jm)
                    | Err e -> Err e
                end
                | II-Record (_, fields) -> match convert-fields (map-entries fields, {}) do
                    | Ok jf -> Ok (Json-Obj jf)
                    | Err e -> Err e
                end
                | II-Tag (tag, inner) -> match (tag, inner) do
                    | ("inst", II-Str s) -> Ok (Json-Str s)
                    | ("uuid", II-Str s) -> Ok (Json-Str s)
                    | _ -> match to-json-projected inner do
                        | Ok jv -> Ok (Json-Obj { "$tag" (Json-Str tag), "$value" jv })
                        | Err e -> Err e
                    end
                end
            end
        end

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
            | II-List xs -> list-get idx xs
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

        ;;; Extracts a `List[II]` from `II-List`.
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
