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

std = mod do
    @pub { json }
    json = mod do
        @pub {
            parse, parse-exact, parse-strict, parse-exact-strict,
            stringify, stringify-pretty, stringify-strict, stringify-pretty-strict,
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
            go = (rem, cur) -> match rem do
                | [] -> Some cur
                | [seg, ..rest] -> match step seg cur do
                    | Some next -> go (rest, next)
                    | None -> None
                end
            end
            go (path, val)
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
    end
end
