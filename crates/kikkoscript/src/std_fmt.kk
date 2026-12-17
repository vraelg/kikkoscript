;;;; Pure zero-`mut` explicit formatting module (`std.fmt`).
;;;;
;;;; Re-exports the prelude's `To-String` trait and `to-string` method alongside
;;;; composable formatting builders (`fmt-concat`, `fmt-join`, `fmt-lines`,
;;;; `fmt-bracket`, `fmt-kv`, `fmt-indent`, `fmt-pad-left`, `fmt-pad-right`).
;;;; Lazily loaded when a script references `std.fmt`.

std = mod do
    fmt = mod do
        @pub {
            To-String, fmt-to-string as to-string,
            fmt-concat, fmt-join, fmt-lines,
            fmt-bracket, fmt-kv, fmt-indent,
            fmt-pad-left, fmt-pad-right,
        }

        ;;; Re-exported `To-String` conversion function (`To-String a => a -> String`).
        fmt-to-string :: To-String a => a -> String
        fmt-to-string = val -> to-string val

        ;;; Formats every element of `xs` via `To-String` and concatenates them in one pass.
        fmt-concat :: To-String a => [a] -> String
        fmt-concat = xs -> str-concat (map to-string xs)

        ;;; Formats every element of `xs` via `To-String` and joins them with `sep`.
        fmt-join :: To-String a => String -> [a] -> String
        fmt-join = sep xs -> str-join sep (map to-string xs)

        ;;; Joins `lines` with `\n`.
        fmt-lines :: [String] -> String
        fmt-lines = lines -> str-join "\n" lines

        ;;; Wraps `body` between `open` and `close` delimiters.
        fmt-bracket :: String -> String -> String -> String
        fmt-bracket = open close body -> str-concat [open, body, close]

        ;;; Formats a `key = value` pair using `To-String` on `val`.
        fmt-kv :: To-String a => String -> a -> String
        fmt-kv = key val -> str-concat [key, " = ", to-string val]

        ;;; Prefixes every non-empty line in `text` with `spaces` ASCII spaces.
        fmt-indent :: Int -> String -> String
        fmt-indent = spaces text -> do
            pad = str-repeat (max 0 spaces) " "
            str-join "\n" (map (line -> if str-is-empty line then "" else pad ~ line) (str-lines text))
        end

        ;;; Left-pads `text` with ASCII spaces to at least `width` grapheme columns.
        fmt-pad-left :: Int -> String -> String
        fmt-pad-left = width text -> do
            w = str-display-width text
            if w >= width then text else str-repeat (width - w) " " ~ text
        end

        ;;; Right-pads `text` with ASCII spaces to at least `width` grapheme columns.
        fmt-pad-right :: Int -> String -> String
        fmt-pad-right = width text -> do
            w = str-display-width text
            if w >= width then text else text ~ str-repeat (width - w) " "
        end
    end
end
