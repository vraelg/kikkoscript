; KikkoScript Standard JSON Module (`std.json`)
;
; Lazily loaded only when referenced (`std.json` or `use std.json.{..}`).
; Pure KikkoScript RFC 8259 JSON parser and serializer — zero VM opcodes,
; zero external dependencies, zero `mut`, and depth-capped against DoS.

type Json =
    | Json-Null
    | Json-Bool Bool
    | Json-Num Float
    | Json-Str String
    | Json-Arr [Json]
    | Json-Obj (Map String Json)

std = mod do
    json = mod do
        is-ws = c -> c == " " or c == "\n" or c == "\r" or c == "\t"

        skip-ws = cs -> match cs do
            | [c, ..rest] if is-ws c -> skip-ws rest
            | _ -> cs
        end

        is-digit = c ->
            c == "0" or c == "1" or c == "2" or c == "3" or c == "4"
            or c == "5" or c == "6" or c == "7" or c == "8" or c == "9"

        is-num-char = c ->
            is-digit c or c == "-" or c == "+" or c == "." or c == "e" or c == "E"

        escape-char = c -> match c do
            | "\\" -> "\\\\"
            | "\"" -> "\\\""
            | "\n" -> "\\n"
            | "\r" -> "\\r"
            | "\t" -> "\\t"
            | other -> other
        end

        escape-str = s ->
            str-chars s
                |> map escape-char
                |> str-join ""

        quote-str = s -> "\"" + escape-str s + "\""

        parse-string-loop = acc cs -> match cs do
            | [] -> Err "Unterminated JSON string literal"
            | ["\"", ..rest] -> Ok (str-join "" (list-reverse acc), rest)
            | ["\\", esc, ..rest] -> match esc do
                | "\"" -> parse-string-loop (["\""] + acc) rest
                | "\\" -> parse-string-loop (["\\"] + acc) rest
                | "/"  -> parse-string-loop (["/"] + acc) rest
                | "n"  -> parse-string-loop (["\n"] + acc) rest
                | "r"  -> parse-string-loop (["\r"] + acc) rest
                | "t"  -> parse-string-loop (["\t"] + acc) rest
                | "b"  -> parse-string-loop (["\x08"] + acc) rest
                | "f"  -> parse-string-loop (["\x0c"] + acc) rest
                | bad  -> Err ("Unsupported JSON escape sequence \\" + bad)
            end
            | ["\\"] -> Err "Unterminated JSON escape sequence"
            | [c, ..rest] -> parse-string-loop ([c] + acc) rest
        end

        collect-num = acc cs -> match cs do
            | [c, ..rest] if is-num-char c -> collect-num ([c] + acc) rest
            | _ -> (str-join "" (list-reverse acc), cs)
        end

        parse-value = depth cs ->
            if depth > 64 then Err "JSON nesting depth limit (64) exceeded"
            else match skip-ws cs do
                | [] -> Err "Unexpected end of JSON input"
                | ["\"", ..rest] -> match parse-string-loop [] rest do
                    | Ok (s, rem) -> Ok (Json-Str s, rem)
                    | Err e -> Err e
                end
                | ["[", ..rest] -> parse-array (depth + 1) rest
                | ["{", ..rest] -> parse-object (depth + 1) rest
                | ["t", "r", "u", "e", ..rest] -> Ok (Json-Bool True, rest)
                | ["f", "a", "l", "s", "e", ..rest] -> Ok (Json-Bool False, rest)
                | ["n", "u", "l", "l", ..rest] -> Ok (Json-Null, rest)
                | [c, .._] if c == "-" or is-digit c -> do
                    (raw, rem) = collect-num [] (skip-ws cs)
                    match parse-float raw do
                        | Ok n -> Ok (Json-Num n, rem)
                        | Err e -> Err ("Invalid JSON number `" + raw + "`: " + e)
                    end
                end
                | [c, .._] -> Err ("Unexpected character `" + c + "` in JSON input")
            end

        parse-array = depth cs -> match skip-ws cs do
            | ["]", ..rest] -> Ok (Json-Arr [], rest)
            | items -> parse-array-elems depth [] items
        end

        parse-array-elems = depth acc cs -> match parse-value depth cs do
            | Err e -> Err e
            | Ok (val, rem) -> do
                next-acc = [val] + acc
                match skip-ws rem do
                    | [",", ..after-comma] -> parse-array-elems depth next-acc after-comma
                    | ["]", ..after-close] -> Ok (Json-Arr (list-reverse next-acc), after-close)
                    | _ -> Err "Expected `,` or `]` in JSON array"
                end
            end
        end

        parse-object = depth cs -> match skip-ws cs do
            | ["}", ..rest] -> Ok (Json-Obj {}, rest)
            | pairs -> parse-object-entries depth {} pairs
        end

        parse-object-entries = depth acc cs -> match skip-ws cs do
            | ["\"", ..after-q] -> match parse-string-loop [] after-q do
                | Err e -> Err e
                | Ok (key, after-key) -> match skip-ws after-key do
                    | [":", ..after-colon] -> match parse-value depth after-colon do
                        | Err e -> Err e
                        | Ok (val, rem) -> do
                            next-acc = map-assoc key val acc
                            match skip-ws rem do
                                | [",", ..after-comma] -> parse-object-entries depth next-acc after-comma
                                | ["}", ..after-close] -> Ok (Json-Obj next-acc, after-close)
                                | _ -> Err "Expected `,` or `}` in JSON object"
                            end
                        end
                    end
                    | _ -> Err ("Expected `:` after JSON object key `" + key + "`")
                end
            end
            | _ -> Err "Expected string key in JSON object"
        end

        parse = input -> match parse-value 0 (str-chars input) do
            | Err e -> Err e
            | Ok (val, rem) -> match skip-ws rem do
                | [] -> Ok val
                | [c, .._] -> Err ("Trailing character `" + c + "` after JSON value")
            end
        end

        stringify = val -> match val do
            | Json-Null -> "null"
            | Json-Bool True -> "true"
            | Json-Bool False -> "false"
            | Json-Num n -> to-string n
            | Json-Str s -> quote-str s
            | Json-Arr xs -> "[" + str-join "," (map stringify xs) + "]"
            | Json-Obj m ->
                "{"
                    + str-join "," (map ((k, v) -> quote-str k + ":" + stringify v) (map-entries m))
                    + "}"
        end

        repeat-indent = n ->
            if n <= 0 then ""
            else "  " + repeat-indent (n - 1)

        stringify-pretty-at = level val -> match val do
            | Json-Null -> "null"
            | Json-Bool True -> "true"
            | Json-Bool False -> "false"
            | Json-Num n -> to-string n
            | Json-Str s -> quote-str s
            | Json-Arr [] -> "[]"
            | Json-Arr xs -> do
                pad = repeat-indent (level + 1)
                close-pad = repeat-indent level
                rendered = map (item -> pad + stringify-pretty-at (level + 1) item) xs
                "[\n" + str-join ",\n" rendered + "\n" + close-pad + "]"
            end
            | Json-Obj m ->
                if map-count m == 0 then "{}"
                else do
                    pad = repeat-indent (level + 1)
                    close-pad = repeat-indent level
                    rendered = map-entries m
                        |> map ((k, v) -> pad + quote-str k + ": " + stringify-pretty-at (level + 1) v)
                    "{\n" + str-join ",\n" rendered + "\n" + close-pad + "}"
                end
        end

        stringify-pretty = val -> stringify-pretty-at 0 val

        get-field = key val -> match val do
            | Json-Obj m -> map-get key m
            | _ -> None
        end

        get-index = idx val -> match val do
            | Json-Arr xs -> do
                go = (i, rem) -> match rem do
                    | [] -> None
                    | [x, ..more] -> if i == 0 then Some x else go (i - 1, more)
                end
                if idx < 0 then None else go (idx, xs)
            end
            | _ -> None
        end

        get-in = path val -> match path do
            | [] -> Some val
            | [k, ..rest] -> match get-field k val do
                | Some next -> get-in rest next
                | None      -> None
            end
        end

        as-string = val -> match val do
            | Json-Str s -> Some s
            | _ -> None
        end

        as-num = val -> match val do
            | Json-Num n -> Some n
            | _ -> None
        end

        as-bool = val -> match val do
            | Json-Bool b -> Some b
            | _ -> None
        end

        as-array = val -> match val do
            | Json-Arr xs -> Some xs
            | _ -> None
        end

        as-object = val -> match val do
            | Json-Obj m -> Some m
            | _ -> None
        end
    end
end
