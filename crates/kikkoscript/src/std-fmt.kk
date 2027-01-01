;;;; Pure zero-`mut` explicit formatting module (`std.fmt`).
;;;;
;;;; Re-exports the prelude's `To-String` trait and `to-string` method alongside
;;;; composable formatting builders (`concat`, `join`, `join-lines`,
;;;; `bracket`, `kv`, `indent`, `pad-left`, `pad-right`,
;;;; `pad-left-with`, `pad-right-with`, `int-to-hex-padded`,
;;;; `transfer-case`). Lazily loaded when a script references
;;;; `std.fmt`.

std = module do
    @pub { fmt }
    fmt = module do
        @pub {
            To-String, fmt-to-string as to-string,
            concat, join, join-lines,
            bracket, kv, indent,
            pad-left, pad-right,
            pad-left-with, pad-right-with,
            int-to-hex-padded,
            transfer-case,
        }

        ;;; Re-exported `To-String` conversion function (`To-String[a] => a -> String`).
        fmt-to-string :: To-String[a] => a -> String
        fmt-to-string = val -> to-string val

        ;;; Formats every element of `xs` via `To-String` and concatenates them in one pass.
        concat :: To-String[a] => List[a] -> String
        concat = xs -> str-concat (map to-string xs)

        ;;; Formats every element of `xs` via `To-String` and joins them with `sep`.
        join :: To-String[a] => String -> List[a] -> String
        join = sep xs -> str-join sep (map to-string xs)

        ;;; Joins `xs` with `\n`.
        join-lines :: List[String] -> String
        join-lines = xs -> str-join "\n" xs

        ;;; Wraps `body` between `open` and `close` delimiters.
        bracket :: String -> String -> String -> String
        bracket = open close body -> str-concat [open, body, close]

        ;;; Formats a `key = value` pair using `To-String` on `val`.
        kv :: To-String[a] => String -> a -> String
        kv = key val -> str-concat [key, " = ", to-string val]

        ;;; Prefixes every non-empty line in `text` with `spaces` ASCII spaces.
        indent :: Int -> String -> String
        indent = spaces text -> do
            pad = str-repeat (max 0 spaces) " "
            str-join "\n" (map (line -> if str-is-empty line do "" else pad ~ line end) (str-lines text))
        end

        ;;; Left-pads `text` with ASCII spaces to at least `width` display columns (never truncating).
        pad-left :: Int -> String -> String
        pad-left = width text -> do
            w = str-display-width text
            if w >= width do text else str-repeat (width - w) " " ~ text end
        end

        ;;; Right-pads `text` with ASCII spaces to at least `width` display columns (never truncating).
        pad-right :: Int -> String -> String
        pad-right = width text -> do
            w = str-display-width text
            if w >= width do text else text ~ str-repeat (width - w) " " end
        end

        ;;; Left-pads `text` with repeated `fill` up to `width` display columns without exceeding `width`
        ;;; (returning `text` unchanged when `fill` has zero display width or `text`
        ;;; already fits).
        pad-left-with :: Int -> String -> String -> String
        pad-left-with = width fill text -> do
            w = str-display-width text
            fill-w = str-display-width fill
            if fill-w <= 0 or w >= width do
                text
            else
                str-repeat ((width - w) / fill-w) fill ~ text
            end
        end

        ;;; Right-pads `text` with repeated `fill` up to `width` display columns without exceeding `width`
        ;;; (returning `text` unchanged when `fill` has zero display width or `text`
        ;;; already fits).
        pad-right-with :: Int -> String -> String -> String
        pad-right-with = width fill text -> do
            w = str-display-width text
            fill-w = str-display-width fill
            if fill-w <= 0 or w >= width do
                text
            else
                text ~ str-repeat ((width - w) / fill-w) fill
            end
        end

        ;;; Formats signed integer `n` as lowercase hexadecimal with hex digits
        ;;; zero-padded on the left to at least `width` characters, preserving a
        ;;; leading `"-"` before the padded digits for negative numbers.
        int-to-hex-padded :: Int -> Int -> String
        int-to-hex-padded = width n -> do
            raw = int-to-hex n
            if str-starts-with "-" raw do
                "-" ~ pad-left-with width "0" (str-strip-prefix "-" raw)
            else
                pad-left-with width "0" raw
            end
        end

        ;;; Transfers the casing style of `template` onto `target` (approximating
        ;;; Raku `:samecase` / `:ii` cleanly with `regex-replace-with`):
        ;;; ALL-UPPER -> uppercase, all-lower -> lowercase, Title-Case -> title case,
        ;;; and mixed case -> per-grapheme case mirroring (extending the last cased
        ;;; grapheme's mode across any remaining tail of `target`).
        transfer-case :: String -> String -> String
        transfer-case = template target -> if str-is-empty template or str-is-empty target do
            target
        else
            has-case = s -> str-upper s != str-lower s
            is-upper = s -> has-case s and str-upper s == s
            is-lower = s -> has-case s and str-lower s == s
            cond do
                | not (has-case template) -> target
                | is-upper template -> str-upper target
                | is-lower template -> str-lower target
                | else -> do
                    t-gs = str-graphemes template
                    r-gs = str-graphemes target
                    is-title = match t-gs do
                        | [th, ..tt] -> is-upper th and is-lower (str-concat tt)
                        | [] -> false
                    end
                    if is-title do
                        match r-gs do
                            | [rh, ..rt] -> str-upper rh ~ str-lower (str-concat rt)
                            | [] -> target
                        end
                    else
                        apply-mode = mode g -> match mode do
                            | :upper -> str-upper g
                            | :lower -> str-lower g
                            | _ -> g
                        end
                        step = ts rs last-mode acc -> match (ts, rs) do
                            | (_, []) -> str-concat acc
                            | ([], [rg, ..r-more]) -> step [] r-more last-mode [..acc, apply-mode last-mode rg]
                            | ([tg, ..t-more], [rg, ..r-more]) -> cond do
                                | is-upper tg -> step t-more r-more :upper [..acc, str-upper rg]
                                | is-lower tg -> step t-more r-more :lower [..acc, str-lower rg]
                                | else -> step t-more r-more last-mode [..acc, rg]
                            end
                        end
                        step t-gs r-gs :none []
                    end
                end
            end
        end
    end
end
