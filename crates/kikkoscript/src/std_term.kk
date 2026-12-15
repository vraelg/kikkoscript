;;;; Capability-gated terminal & TUI toolkit (`std.term`).
;;;;
;;;; Import with `use std.term.{..}` or
;;;; `use std.term.{ with-tui, with-raw-term, with-alt-screen, run-app, draw-box, render-list, render-table, render-status-bar, render-progress, with-mock-term }`.
;;;; Built strictly with zero `mut` and abort-safe lexical `defer` cleanup so
;;;; raw mode, alternate screen, and cursor visibility are always restored.

;;; Decoded terminal key press produced by `Term-Read-Event`.
type Term-Key =
    | Key-Char String
    | Key-Enter
    | Key-Esc
    | Key-Tab
    | Key-Backtab
    | Key-Backspace
    | Key-Delete
    | Key-Up
    | Key-Down
    | Key-Left
    | Key-Right
    | Key-Home
    | Key-End
    | Key-Page-Up
    | Key-Page-Down
    | Key-Ctrl String
    | Key-Alt String
    | Key-F Int
    | Key-Unknown String

;;; Terminal input event produced by `Term-Read-Event`.
type Term-Event =
    | Ev-Key Term-Key
    | Ev-Resize (Int, Int)
    | Ev-Timeout
    | Ev-Eof

effect Term-Enter-Raw
effect Term-Exit-Raw
effect Term-Enter-Alt
effect Term-Exit-Alt
effect Term-Hide-Cursor
effect Term-Show-Cursor
effect Term-Size
effect Term-Write
effect Term-Read-Event

std = mod do
    term = mod do
        @pub {
            term-size, term-write, term-read-event,
            with-raw-term, with-alt-screen, with-hidden-cursor, with-tui,
            no-color-active, style-wrap,
            style-bold, style-dim, style-italic, style-underline,
            style-fg, style-bg, style-reset,
            move-to, clear-screen, clear-line,
            pad-right, pad-left, truncate-width,
            draw-box, render-list, render-table, render-status-bar, render-progress,
            run-app, with-mock-term,
        }

        ;;; Queries terminal dimensions as `(cols, rows)`.
        term-size :: () -> (Int, Int) can Term-Size
        term-size = () -> Term-Size ()

        ;;; Writes a rendered ANSI frame to the terminal and flushes immediately.
        term-write :: String -> () can Term-Write
        term-write = frame -> Term-Write frame

        ;;; Reads the next `Term-Event`, waiting up to `timeout-ms` milliseconds
        ;;; (pass `-1` to block until an event arrives).
        term-read-event :: Int -> Term-Event can Term-Read-Event
        term-read-event = timeout-ms -> Term-Read-Event timeout-ms

        ;;; Enters raw terminal mode for the dynamic extent of `thunk ()`,
        ;;; restoring cooked terminal mode via `defer` on normal return, error, or `exit`.
        with-raw-term = thunk -> do
            Term-Enter-Raw ()
            defer (Term-Exit-Raw ())
            thunk ()
        end

        ;;; Enters the alternate screen buffer for `thunk ()`, restoring the main
        ;;; screen buffer via `defer`.
        with-alt-screen = thunk -> do
            Term-Enter-Alt ()
            defer (Term-Exit-Alt ())
            thunk ()
        end

        ;;; Hides the terminal cursor for `thunk ()`, restoring visibility via `defer`.
        with-hidden-cursor = thunk -> do
            Term-Hide-Cursor ()
            defer (Term-Show-Cursor ())
            thunk ()
        end

        ;;; Full RAII TUI session: enters raw mode, alternate screen, and hides
        ;;; cursor, guaranteeing reverse-order cleanup via `defer`.
        with-tui = thunk ->
            with-raw-term (-> with-alt-screen (-> with-hidden-cursor thunk))

        ;;; Returns `True` when a `NO_COLOR` environment lookup value disables ANSI styling.
        no-color-active :: Option String -> Bool
        no-color-active = env-val -> match env-val do
            | Some s -> not (str-is-empty s)
            | None   -> False
        end

        ;;; Wraps `text` in ANSI SGR `code` unless `no-color` is `True`.
        style-wrap :: Bool -> String -> String -> String
        style-wrap = no-color code text -> if no-color then
            text
        else
            "\x1B[" ~ code ~ "m" ~ text ~ "\x1B[0m"

        ;;; Applies ANSI bold styling unless `no-color` is `True`.
        style-bold :: Bool -> String -> String
        style-bold = no-color text -> style-wrap no-color "1" text

        ;;; Applies ANSI dim styling unless `no-color` is `True`.
        style-dim :: Bool -> String -> String
        style-dim = no-color text -> style-wrap no-color "2" text

        ;;; Applies ANSI italic styling unless `no-color` is `True`.
        style-italic :: Bool -> String -> String
        style-italic = no-color text -> style-wrap no-color "3" text

        ;;; Applies ANSI underline styling unless `no-color` is `True`.
        style-underline :: Bool -> String -> String
        style-underline = no-color text -> style-wrap no-color "4" text

        fg-code = color -> match color do
            | :black   -> "30"
            | :red     -> "31"
            | :green   -> "32"
            | :yellow  -> "33"
            | :blue    -> "34"
            | :magenta -> "35"
            | :cyan    -> "36"
            | :white   -> "37"
            | :gray    -> "90"
            | _        -> "39"
        end

        bg-code = color -> match color do
            | :black   -> "40"
            | :red     -> "41"
            | :green   -> "42"
            | :yellow  -> "43"
            | :blue    -> "44"
            | :magenta -> "45"
            | :cyan    -> "46"
            | :white   -> "47"
            | :gray    -> "100"
            | _        -> "49"
        end

        ;;; Applies ANSI foreground color keyword (`:red`, `:green`, `:yellow`,
        ;;; `:blue`, `:magenta`, `:cyan`, `:white`, `:gray`, `:black`) unless `no-color` is `True`.
        style-fg :: Bool -> Keyword -> String -> String
        style-fg = no-color color text -> style-wrap no-color (fg-code color) text

        ;;; Applies ANSI background color keyword unless `no-color` is `True`.
        style-bg :: Bool -> Keyword -> String -> String
        style-bg = no-color color text -> style-wrap no-color (bg-code color) text

        ;;; ANSI SGR reset escape sequence (`""` when `no-color` is `True`).
        style-reset :: Bool -> String
        style-reset = no-color -> if no-color then "" else "\x1B[0m"

        ;;; ANSI cursor movement escape sequence to 1-based `(row, col)`.
        move-to :: Int -> Int -> String
        move-to = row col -> "\x1B[" ~ (max 1 row) ~ ";" ~ (max 1 col) ~ "H"

        ;;; ANSI sequence clearing the entire screen and homing the cursor.
        clear-screen :: String
        clear-screen = "\x1B[2J\x1B[H"

        ;;; ANSI sequence clearing the current line.
        clear-line :: String
        clear-line = "\x1B[2K"

        ;;; Truncates plain UTF-8 `text` cleanly at UAX #29 grapheme boundaries
        ;;; so its terminal display width (`str-display-width`) never exceeds `max-w`.
        truncate-width :: Int -> String -> String
        truncate-width = max-w text -> if max-w <= 0 then
            ""
        else if str-display-width text <= max-w then
            text
        else do
            clusters = str-graphemes (str-scrub-ansi text)
            go = (rem, used, acc) -> match rem do
                | [] -> acc
                | [g, ..tail] -> do
                    gw = str-display-width g
                    if used + gw > max-w then
                        acc
                    else
                        go (tail, used + gw, acc ~ g)
                end
            end
            go (clusters, 0, "")
        end

        ;;; Pads `text` on the right with spaces to terminal display width `width`.
        pad-right :: Int -> String -> String
        pad-right = width text -> do
            w = str-display-width text
            if w >= width then
                truncate-width width text
            else
                text ~ (str-repeat (width - w) " ")
        end

        ;;; Pads `text` on the left with spaces to terminal display width `width`.
        pad-left :: Int -> String -> String
        pad-left = width text -> do
            w = str-display-width text
            if w >= width then
                truncate-width width text
            else
                (str-repeat (width - w) " ") ~ text
        end

        ;;; Draws a Unicode box (`┌─┐│└─┘`) of total width `width` around `lines`
        ;;; with optional `title`.
        draw-box :: Int -> String -> [String] -> String
        draw-box = width title lines -> do
            inner = max 2 (width - 2)
            top = if str-is-empty title then
                "┌" ~ (str-repeat inner "─") ~ "┐"
            else do
                label = " " ~ (truncate-width (max 1 (inner - 2)) title) ~ " "
                rem = max 0 (inner - str-display-width label)
                "┌" ~ label ~ (str-repeat rem "─") ~ "┐"
            end
            body = map (line -> "│" ~ (pad-right inner line) ~ "│") lines
            bot = "└" ~ (str-repeat inner "─") ~ "┘"
            str-join "\n" ([top] + body + [bot])
        end

        ;;; Renders a selectable list widget highlighting 0-based `selected` row.
        render-list :: Bool -> Int -> Int -> [String] -> [String]
        render-list = no-color selected width items -> do
            go = (idx, rem, acc) -> match rem do
                | [] -> list-reverse acc
                | [item, ..tail] -> do
                    is-sel = idx == selected
                    prefix = if is-sel then "> " else "  "
                    line = pad-right width (prefix ~ item)
                    styled = if is-sel then style-bold no-color (style-fg no-color :cyan line) else line
                    go (idx + 1, tail, [styled, ..acc])
                end
            end
            go (0, items, [])
        end

        ;;; Renders a fixed-column table from `(headers, col-widths, rows)`.
        render-table :: [String] -> [Int] -> [[String]] -> [String]
        render-table = headers widths rows -> do
            fmt-row = cells -> do
                go = (ws, cs, acc) -> match (ws, cs) do
                    | ([w, ..tw], [c, ..tc]) -> go (tw, tc, [pad-right w c, ..acc])
                    | ([w, ..tw], [])        -> go (tw, [], [pad-right w "", ..acc])
                    | _                      -> str-join " │ " (list-reverse acc)
                end
                go (widths, cells, [])
            end
            sep = str-join "─┼─" (map (w -> str-repeat w "─") widths)
            [fmt-row headers, sep] + (map fmt-row rows)
        end

        ;;; Renders a single-line status bar of width `width` with `left` and `right` text.
        render-status-bar :: Bool -> Int -> String -> String -> String
        render-status-bar = no-color width left right -> do
            lw = str-display-width left
            rw = str-display-width right
            gap = max 1 (width - lw - rw)
            line = truncate-width width (left ~ (str-repeat gap " ") ~ right)
            style-bold no-color (style-bg no-color :blue (style-fg no-color :white (pad-right width line)))
        end

        ;;; Renders a Unicode progress bar (`[████░░░░] 50%`) of bar width `bar-width`.
        render-progress :: Int -> Int -> Int -> String
        render-progress = bar-width done total -> do
            safe-total = max 1 total
            clamped = clamp 0 safe-total done
            filled = (clamped * bar-width) / safe-total
            pct = (clamped * 100) / safe-total
            "[" ~ (str-repeat filled "█") ~ (str-repeat (max 0 (bar-width - filled)) "░") ~ "] " ~ pct ~ "%"
        end

        ;;; Pure Elm-architecture TUI event loop: renders `view state` via `Term-Write`,
        ;;; polls `Term-Read-Event poll-ms`, and transitions via `update state ev`
        ;;; until `update` returns `None`, returning the final `state`.
        run-app = poll-ms init-state view update -> do
            loop = state -> do
                Term-Write (view state)
                ev = Term-Read-Event poll-ms
                match update state ev do
                    | Some next-state -> loop next-state
                    | None            -> state
                end
            end
            loop init-state
        end

        ;;; Pure zero-`mut` deterministic TUI test handler simulating a terminal of
        ;;; `size = (cols, rows)` and feeding `events` to `Term-Read-Event`,
        ;;; returning `(result, rendered-frames)` without touching any real TTY.
        with-mock-term = size events thunk -> do
            runner = do
                on-effect k do
                    | Term-Enter-Raw ()    -> st -> (k.resume ()) st
                    | Term-Exit-Raw ()     -> st -> (k.resume ()) st
                    | Term-Enter-Alt ()    -> st -> (k.resume ()) st
                    | Term-Exit-Alt ()     -> st -> (k.resume ()) st
                    | Term-Hide-Cursor ()  -> st -> (k.resume ()) st
                    | Term-Show-Cursor ()  -> st -> (k.resume ()) st
                    | Term-Size ()         -> st -> (k.resume size) st
                    | Term-Write frame     -> st -> do
                        (evs, frames) = st
                        (k.resume ()) (evs, [..frames, frame])
                    end
                    | Term-Read-Event _    -> st -> do
                        (evs, frames) = st
                        match evs do
                            | []           -> (k.resume Ev-Eof) ([], frames)
                            | [ev, ..rest] -> (k.resume ev) (rest, frames)
                        end
                    end
                end
                res = thunk ()
                st -> do
                    (_, frames) = st
                    (res, frames)
                end
            end
            runner (events, [])
        end
    end
end
