;;;; KikkoScript Standard JSON Module (`std.json`).
;;;;
;;;; Lazily loaded only when referenced (`std.json` or `use std.json.{..}`).
;;;; Backed by `#![no_std]` native RFC 8259 JSON builtins (`json-parse`,
;;;; `json-parse-exact`, `json-parse-strict`, `json-parse-exact-strict`,
;;;; `json-stringify`, `json-stringify-pretty`, `json-stringify-strict`,
;;;; `json-stringify-pretty-strict`) with full
;;;; `\uXXXX` and UTF-16 surrogate pair decoding, control-character escaping,
;;;; lossless 64-bit integer support (`Json-Int`), zero `mut`, and a strict
;;;; nesting depth cap (64) plus fiber step and memory budget enforcement.

type Json =
    | Json-Null
    | Json-Bool Bool
    | Json-Int Int
    | Json-Num Float
    | Json-Str String
    | Json-Arr List[Json]
    | Json-Obj Map[String, Json]

std = module do
    @pub { json }
    json = module do
        @pub {
            parse, parse-exact, parse-strict, parse-exact-strict,
            stringify, stringify-pretty, stringify-strict, stringify-pretty-strict,
            To-Json, to-json, From-Json, from-json,
            encode, encode-pretty, decode, decode-strict,
            field, field-opt, field-or, at,
            decode-list, decode-map,
            decode-null, decode-bool, decode-int, decode-num, decode-string,
            get-field, get-index, get-in,
            as-string, as-int, as-num, as-bool, as-array, as-object,
        }

        ;;; Parses an RFC 8259 JSON string into a `Json` value, decoding numbers
        ;;; as `Json-Num Float` for uniform numeric handling.
        parse :: String -> Result[Json, String]
        parse = input -> json-parse input

        ;;; Parses an RFC 8259 JSON string into a `Json` value, preserving exact
        ;;; 64-bit integer tokens (without decimal point or exponent) as `Json-Int Int`.
        parse-exact :: String -> Result[Json, String]
        parse-exact = input -> json-parse-exact input

        ;;; Parses an RFC 8259 JSON string into a `Json` value like `parse`,
        ;;; rejecting duplicate keys in any JSON object at arbitrary nesting depth.
        parse-strict :: String -> Result[Json, String]
        parse-strict = input -> json-parse-strict input

        ;;; Parses an RFC 8259 JSON string into a `Json` value like `parse-exact`,
        ;;; rejecting duplicate keys in any JSON object at arbitrary nesting depth.
        parse-exact-strict :: String -> Result[Json, String]
        parse-exact-strict = input -> json-parse-exact-strict input

        ;;; Serializes a `Json` value into compact RFC 8259 JSON text.
        stringify :: Json -> String
        stringify = val -> json-stringify val

        ;;; Serializes a `Json` value into 2-space indented RFC 8259 JSON text.
        stringify-pretty :: Json -> String
        stringify-pretty = val -> json-stringify-pretty val

        ;;; Serializes a `Json` value into compact RFC 8259 JSON text, returning
        ;;; `Err` if any `Json-Num` holds a non-finite `Float` (`NaN` or `Inf`).
        stringify-strict :: Json -> Result[String, String]
        stringify-strict = val -> json-stringify-strict val

        ;;; Serializes a `Json` value into 2-space indented RFC 8259 JSON text,
        ;;; returning `Err` if any `Json-Num` holds a non-finite `Float` (`NaN` or `Inf`).
        stringify-pretty-strict :: Json -> Result[String, String]
        stringify-pretty-strict = val -> json-stringify-pretty-strict val

        ;;; Looks up a single field `key` in a `Json-Obj`, returning `None` for non-objects.
        get-field :: String -> Json -> Option[Json]
        get-field = key val -> match val do
            | Json-Obj m -> map-get key m
            | _ -> None
        end

        ;;; Looks up element `idx` in a `Json-Arr`, returning `None` when out of bounds.
        get-index :: Int -> Json -> Option[Json]
        get-index = idx val -> match val do
            | Json-Arr xs -> list-get idx xs
            | _ -> None
        end

        ;;; Navigates a nested path of object keys (`String`) and array indices
        ;;; (`Int`) inside a `Json` value, returning `None` if any segment is
        ;;; missing, out of bounds, or mismatched with the node kind.
        get-in :: List[String | Int] -> Json -> Option[Json]
        get-in = path val -> do
            step = (seg :: String | Int) cur -> match seg do
                | k if is-string k -> get-field k cur
                | i -> get-index i cur
            end
            walk = remaining cur -> match remaining do
                | [] -> Some cur
                | [seg, ..rest] -> match step seg cur do
                    | Some next -> walk rest next
                    | None -> None
                end
            end
            walk path val
        end

        ;;; Extracts a `String` from `Json-Str`.
        as-string :: Json -> Option[String]
        as-string = val -> match val do
            | Json-Str s -> Some s
            | _ -> None
        end

        ;;; Extracts an `Int` from `Json-Int` (or an exact integral `Json-Num`).
        as-int :: Json -> Option[Int]
        as-int = val -> match val do
            | Json-Int n -> Some n
            | Json-Num f -> if not (is-finite f) do
                None
            else
                match float-to-int-opt f do
                    | Some n if int-to-float n == f -> Some n
                    | _ -> None
                end
            end
            | _ -> None
        end

        float-to-int-opt = f -> handle (Some (float-to-int f)) with do
            | raise _ -> None
        end

        ;;; Extracts a `Float` from `Json-Num` or `Json-Int`.
        as-num :: Json -> Option[Float]
        as-num = val -> match val do
            | Json-Num n -> Some n
            | Json-Int n -> Some (int-to-float n)
            | _ -> None
        end

        ;;; Extracts a `Bool` from `Json-Bool`.
        as-bool :: Json -> Option[Bool]
        as-bool = val -> match val do
            | Json-Bool b -> Some b
            | _ -> None
        end

        ;;; Extracts a `List[Json]` from `Json-Arr`.
        as-array :: Json -> Option[List[Json]]
        as-array = val -> match val do
            | Json-Arr xs -> Some xs
            | _ -> None
        end

        ;;; Extracts a `Map[String, Json]` from `Json-Obj`.
        as-object :: Json -> Option[Map[String, Json]]
        as-object = val -> match val do
            | Json-Obj m -> Some m
            | _ -> None
        end

        json-kind :: Json -> String
        json-kind = val -> match val do
            | Json-Null -> "null"
            | Json-Bool _ -> "boolean"
            | Json-Int _ -> "integer"
            | Json-Num _ -> "number"
            | Json-Str _ -> "string"
            | Json-Arr _ -> "array"
            | Json-Obj _ -> "object"
        end

        fmt-path :: List[String | Int] -> String
        fmt-path = segs -> do
            append-seg = (seg :: String | Int) acc -> match seg do
                | k if is-string k -> if str-is-empty acc do k else acc ~ "." ~ k end
                | i -> acc ~ "[" ~ to-string i ~ "]"
            end
            iter = (remaining :: List[String | Int]) acc -> match remaining do
                | [] -> if str-is-empty acc do '$' else acc end
                | [seg, ..more] -> iter more (append-seg seg acc)
            end
            iter segs ""
        end

        ;;; Decodes `Json-Null` into `()`.
        decode-null :: Json -> Result[(), String]
        decode-null = val -> match val do
            | Json-Null -> Ok ()
            | _ -> Err ("Expected JSON null, found " ~ json-kind val)
        end

        ;;; Decodes `Json-Bool` into `Bool`.
        decode-bool :: Json -> Result[Bool, String]
        decode-bool = val -> match val do
            | Json-Bool b -> Ok b
            | _ -> Err ("Expected JSON boolean, found " ~ json-kind val)
        end

        ;;; Decodes `Json-Int` (or an exact integral `Json-Num`) into `Int`.
        decode-int :: Json -> Result[Int, String]
        decode-int = val -> match as-int val do
            | Some n -> Ok n
            | None -> match val do
                | Json-Num _ -> Err "Expected JSON integer, found non-integral or out-of-range number"
                | _ -> Err ("Expected JSON integer, found " ~ json-kind val)
            end
        end

        ;;; Decodes `Json-Num` (or widens `Json-Int`) into `Float`.
        decode-num :: Json -> Result[Float, String]
        decode-num = val -> match val do
            | Json-Num f -> Ok f
            | Json-Int n -> Ok (int-to-float n)
            | _ -> Err ("Expected JSON number, found " ~ json-kind val)
        end

        ;;; Decodes `Json-Str` into `String`.
        decode-string :: Json -> Result[String, String]
        decode-string = val -> match val do
            | Json-Str s -> Ok s
            | _ -> Err ("Expected JSON string, found " ~ json-kind val)
        end

        ;;; Decodes every element of a `Json-Arr` with `dec`, annotating failures
        ;;; with the failing element index.
        decode-list :: (Json -> Result[a, String] can e) -> Json -> Result[List[a], String] can e
        decode-list = dec val -> match val do
            | Json-Arr xs -> do
                iter = idx remaining acc -> match remaining do
                    | [] -> Ok acc
                    | [elem, ..more] -> match dec elem do
                        | Ok v -> iter (idx + 1) more [..acc, v]
                        | Err msg -> Err ("at index " ~ to-string idx ~ ": " ~ msg)
                    end
                end
                iter 0 xs []
            end
            | _ -> Err ("Expected JSON array, found " ~ json-kind val)
        end

        ;;; Decodes every value of a `Json-Obj` with `dec`, annotating failures
        ;;; with the failing object key.
        decode-map :: (Json -> Result[a, String] can e) -> Json -> Result[Map[String, a], String] can e
        decode-map = dec val -> match val do
            | Json-Obj m -> do
                iter = entries acc -> match entries do
                    | [] -> Ok acc
                    | [(k, v), ..more] -> match dec v do
                        | Ok dv -> iter more (map-assoc k dv acc)
                        | Err msg -> Err ("at key \"" ~ k ~ "\": " ~ msg)
                    end
                end
                iter (map-entries m) {}
            end
            | _ -> Err ("Expected JSON object, found " ~ json-kind val)
        end

        ;;; Decodes required object field `key` using `dec`, reporting missing
        ;;; fields, non-objects, and inner decoder failures with field context.
        field :: String -> (Json -> Result[a, String] can e) -> Json -> Result[a, String] can e
        field = key dec val -> match val do
            | Json-Obj m -> match map-get key m do
                | Some v -> match dec v do
                    | Ok dv -> Ok dv
                    | Err msg -> Err ("field \"" ~ key ~ "\": " ~ msg)
                end
                | None -> Err ("Missing required JSON field \"" ~ key ~ "\"")
            end
            | _ -> Err ("Expected JSON object for field \"" ~ key ~ "\", found " ~ json-kind val)
        end

        ;;; Decodes optional object field `key` using `dec`: missing fields and
        ;;; `Json-Null` yield `Ok None`, non-objects yield `Err`, and present
        ;;; non-null values decode via `dec` wrapped in `Some`.
        field-opt :: String -> (Json -> Result[a, String] can e) -> Json -> Result[Option[a], String] can e
        field-opt = key dec val -> match val do
            | Json-Obj m -> match map-get key m do
                | None -> Ok None
                | Some Json-Null -> Ok None
                | Some v -> match dec v do
                    | Ok dv -> Ok (Some dv)
                    | Err msg -> Err ("field \"" ~ key ~ "\": " ~ msg)
                end
            end
            | _ -> Err ("Expected JSON object for optional field \"" ~ key ~ "\", found " ~ json-kind val)
        end

        ;;; Decodes object field `key` using `dec`, returning `Ok fallback` when
        ;;; the field is absent or `Json-Null` and `Err` on non-objects or decode failure.
        field-or :: String -> a -> (Json -> Result[a, String] can e) -> Json -> Result[a, String] can e
        field-or = key fallback dec val -> match val do
            | Json-Obj m -> match map-get key m do
                | None -> Ok fallback
                | Some Json-Null -> Ok fallback
                | Some v -> match dec v do
                    | Ok dv -> Ok dv
                    | Err msg -> Err ("field \"" ~ key ~ "\": " ~ msg)
                end
            end
            | _ -> Err ("Expected JSON object for field \"" ~ key ~ "\", found " ~ json-kind val)
        end

        ;;; Navigates a nested path of object keys (`String`) and array indices
        ;;; (`Int`) and applies `dec` to the target node, annotating any failure
        ;;; with the traversed path.
        at :: List[String | Int] -> (Json -> Result[a, String] can e) -> Json -> Result[a, String] can e
        at = path dec val -> do
            step = (seg :: String | Int) prefix-str cur -> match seg do
                | k if is-string k -> match cur do
                    | Json-Obj m -> match map-get k m do
                        | Some next -> Ok next
                        | None -> Err ("Missing JSON field \"" ~ k ~ "\" at path \"" ~ prefix-str ~ "\"")
                    end
                    | _ -> Err ("Expected JSON object at path \"" ~ prefix-str ~ "\", found " ~ json-kind cur)
                end
                | i -> match cur do
                    | Json-Arr xs -> match list-get i xs do
                        | Some next -> Ok next
                        | None -> Err ("JSON array index " ~ to-string i ~ " out of bounds at path \"" ~ prefix-str ~ "\"")
                    end
                    | _ -> Err ("Expected JSON array at path \"" ~ prefix-str ~ "\", found " ~ json-kind cur)
                end
            end
            walk = (remaining :: List[String | Int]) (prefix :: List[String | Int]) cur -> match remaining do
                | [] -> match dec cur do
                    | Ok v -> Ok v
                    | Err msg -> if is-empty prefix do
                        Err msg
                    else
                        Err ("at path \"" ~ fmt-path prefix ~ "\": " ~ msg)
                    end
                end
                | [seg, ..more] -> do
                    next-prefix = [..prefix, seg]
                    match step seg (fmt-path next-prefix) cur do
                        | Ok next -> walk more next-prefix next
                        | Err msg -> Err msg
                    end
                end
            end
            walk path [] val
        end

        ;;; Static JSON serialization trait (`To-Json[a] => a -> Json`).
        ;;; Implement `impl To-Json for My-Type do to-json = ... end` for custom
        ;;; types to integrate with `encode`, `encode-pretty`, and containers.
        trait To-Json[a] = do
            to-json :: a -> Json
        end

        ;;; Static JSON deserialization trait (`From-Json[a] => Json -> Result[a, String]`).
        ;;; Implement `impl From-Json for My-Type do from-json = ... end` for custom
        ;;; types to integrate with `decode`, `decode-strict`, and containers.
        trait From-Json[a] = do
            from-json :: Json -> Result[a, String]
        end

        impl To-Json for Json do
            to-json = val -> val
        end

        impl From-Json for Json do
            from-json = val -> Ok val
        end

        impl To-Json for () do
            to-json = _ -> Json-Null
        end

        impl From-Json for () do
            from-json = decode-null
        end

        impl To-Json for Bool do
            to-json = b -> Json-Bool b
        end

        impl From-Json for Bool do
            from-json = decode-bool
        end

        impl To-Json for Int do
            to-json = n -> Json-Int n
        end

        impl From-Json for Int do
            from-json = decode-int
        end

        impl To-Json for Float do
            to-json = f -> Json-Num f
        end

        impl From-Json for Float do
            from-json = decode-num
        end

        impl To-Json for String do
            to-json = s -> Json-Str s
        end

        impl From-Json for String do
            from-json = decode-string
        end

        impl To-Json for Option[a] where To-Json[a] do
            to-json = opt -> match opt do
                | None -> Json-Null
                | Some v -> to-json v
            end
        end

        impl From-Json for Option[a] where From-Json[a] do
            from-json = val -> match val do
                | Json-Null -> Ok None
                | _ -> map-ok Some (from-json val)
            end
        end

        impl To-Json for List[a] where To-Json[a] do
            to-json = xs -> Json-Arr (map to-json xs)
        end

        impl From-Json for List[a] where From-Json[a] do
            from-json = val -> decode-list from-json val
        end

        impl To-Json for Map[String, a] where To-Json[a] do
            to-json = m -> Json-Obj (update-vals to-json m)
        end

        impl From-Json for Map[String, a] where From-Json[a] do
            from-json = val -> decode-map from-json val
        end

        ;;; Serializes any `To-Json` value into compact RFC 8259 JSON text.
        encode :: To-Json[a] => a -> String
        encode = x -> stringify (to-json x)

        ;;; Serializes any `To-Json` value into 2-space indented RFC 8259 JSON text.
        encode-pretty :: To-Json[a] => a -> String
        encode-pretty = x -> stringify-pretty (to-json x)

        ;;; Parses a JSON string via `parse-exact` and decodes it with `From-Json`.
        decode :: From-Json[a] => String -> Result[a, String]
        decode = s -> parse-exact s |> result-and-then from-json

        ;;; Parses a JSON string via `parse-exact-strict` (rejecting duplicate
        ;;; object keys at any nesting depth) and decodes it with `From-Json`.
        decode-strict :: From-Json[a] => String -> Result[a, String]
        decode-strict = s -> parse-exact-strict s |> result-and-then from-json
    end
end
