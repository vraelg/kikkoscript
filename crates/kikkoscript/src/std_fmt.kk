;;;; Pure zero-`mut` explicit formatting and static `Show` trait module (`std.fmt`).
;;;;
;;;; Import with `use std.fmt.{..}` or
;;;; `use std.fmt.{ Show, show, show-join, show-concat, fmt-concat, fmt-join, fmt-lines, fmt-bracket, fmt-kv, fmt-indent, fmt-pad-left, fmt-pad-right }`.
;;;; Lazily loaded when a script references `std.fmt`.

std = mod do
    fmt = mod do
        @pub {
            Show, show,
            show-join, show-concat,
            fmt-concat, fmt-join, fmt-lines,
            fmt-bracket, fmt-kv, fmt-indent,
            fmt-pad-left, fmt-pad-right,
        }

        ;;; Static formatting trait for explicit, user-extensible conversion to `String`.
        ;;; Implement `impl Show for My-Record do show = ... end` for custom nominal types.
        trait Show a = do
            show :: a -> String
        end

        impl Show for () do
            show = _ -> "()"
        end

        impl Show for Bool do
            show = b -> if b then "True" else "False"
        end

        impl Show for Int do
            show = n -> to-string n
        end

        impl Show for Float do
            show = x -> to-string x
        end

        impl Show for Rat do
            show = r -> to-string r
        end

        impl Show for String do
            show = s -> s
        end

        impl Show for Keyword do
            show = k -> to-string k
        end

        impl Show for [a] where Show a do
            show = xs -> "[" + str-join ", " (map show xs) + "]"
        end

        impl Show for Option a where Show a do
            show = opt -> match opt do
                | Some x -> "Some(" + show x + ")"
                | None   -> "None"
            end
        end

        impl Show for Result a e where (Show a, Show e) do
            show = res -> match res do
                | Ok x    -> "Ok(" + show x + ")"
                | Err err -> "Err(" + show err + ")"
            end
        end

        ;;; Formats every element of `xs` via `Show` and joins them with `sep`.
        show-join :: Show a => String -> [a] -> String
        show-join = sep xs -> str-join sep (map show xs)

        ;;; Formats every element of `xs` via `Show` and concatenates them in one pass.
        show-concat :: Show a => [a] -> String
        show-concat = xs -> str-concat (map show xs)

        ;;; Concatenates a list of strings in a single pre-allocated pass.
        fmt-concat :: [String] -> String
        fmt-concat = parts -> str-concat parts

        ;;; Joins a list of strings with separator `sep`.
        fmt-join :: String -> [String] -> String
        fmt-join = sep parts -> str-join sep parts

        ;;; Joins `lines` with `\n`.
        fmt-lines :: [String] -> String
        fmt-lines = lines -> str-join "\n" lines

        ;;; Wraps `body` between `open` and `close` delimiters.
        fmt-bracket :: String -> String -> String -> String
        fmt-bracket = open close body -> str-concat [open, body, close]

        ;;; Formats a `key = value` pair using `Show` on `val`.
        fmt-kv :: Show a => String -> a -> String
        fmt-kv = key val -> str-concat [key, " = ", show val]

        ;;; Prefixes every non-empty line in `text` with `spaces` ASCII spaces.
        fmt-indent :: Int -> String -> String
        fmt-indent = spaces text -> do
            pad = str-repeat (max 0 spaces) " "
            str-join "\n" (map (line -> if str-is-empty line then "" else pad + line) (str-lines text))
        end

        ;;; Left-pads `text` with ASCII spaces to at least `width` grapheme columns.
        fmt-pad-left :: Int -> String -> String
        fmt-pad-left = width text -> do
            w = str-display-width text
            if w >= width then text else str-repeat (width - w) " " + text
        end

        ;;; Right-pads `text` with ASCII spaces to at least `width` grapheme columns.
        fmt-pad-right :: Int -> String -> String
        fmt-pad-right = width text -> do
            w = str-display-width text
            if w >= width then text else text + str-repeat (width - w) " "
        end
    end
end
