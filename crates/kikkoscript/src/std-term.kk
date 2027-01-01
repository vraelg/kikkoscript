;;;; Capability-gated terminal & TUI toolkit (`std.term`).
;;;;
;;;; Import with `use std.term.{..}` or
;;;; `use std.term.{ with-tui, with-suspended-tui, with-raw-term, with-alt-screen, run-app, run-app-dirty, draw-box, render-list, render-table, render-status-bar, render-progress, wrap-text, vstack, hstack, with-mock-term }`.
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

;;; Step outcome returned by `run-app-dirty` update callbacks: skip redraw,
;;; redraw with updated state, or exit the loop with a final result.
type Dirty-Step[s, r] =
    | No-Redraw s
    | Redraw s
    | Quit r

effect Term-Enter-Raw
effect Term-Exit-Raw
effect Term-Enter-Alt
effect Term-Exit-Alt
effect Term-Hide-Cursor
effect Term-Show-Cursor
effect Term-Size
effect Term-Write
effect Term-Read-Event

std = module do
    @pub { term }
    term = module do
        @pub {
            size, write, read-event,
            with-raw-term, with-alt-screen, with-hidden-cursor, with-tui, with-suspended-tui,
            no-color-active, style-wrap,
            style-bold, style-dim, style-italic, style-underline,
            style-fg, style-bg, style-reset,
            move-to, clear-screen, clear-line,
            pad-width-right, pad-width-left, truncate-width,
            draw-box, render-list, render-table, render-status-bar, render-progress,
            wrap-text, vstack, hstack,
            run-app, run-app-dirty, with-mock-term,
        }

        ;;; Queries terminal dimensions as `(cols, rows)`.
        size :: () -> (Int, Int) can Term-Size
        size = () -> Term-Size ()

        ;;; Writes a rendered ANSI frame to the terminal and flushes immediately.
        write :: String -> () can Term-Write
        write = frame -> Term-Write frame

        ;;; Reads the next `Term-Event`, waiting up to `timeout-ms` milliseconds
        ;;; (pass `-1` to block until an event arrives).
        read-event :: Int -> Term-Event can Term-Read-Event
        read-event = timeout-ms -> Term-Read-Event timeout-ms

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

        ;;; Temporarily suspends an active TUI session by restoring cursor visibility,
        ;;; leaving the alternate screen, and returning to cooked mode for `thunk ()`,
        ;;; then re-entering raw mode, alternate screen, and hidden cursor via `defer`.
        with-suspended-tui :: (() -> a can e) -> a can (Term-Enter-Raw, Term-Exit-Raw, Term-Enter-Alt, Term-Exit-Alt, Term-Hide-Cursor, Term-Show-Cursor, ..e)
        with-suspended-tui = thunk -> do
            _ = Term-Show-Cursor ()
            defer do
                _ = Term-Hide-Cursor ()
            end
            _ = Term-Exit-Alt ()
            defer do
                _ = Term-Enter-Alt ()
            end
            _ = Term-Exit-Raw ()
            defer do
                _ = Term-Enter-Raw ()
            end
            thunk ()
        end

        ;;; Returns `true` when a `NO_COLOR` environment lookup value disables ANSI styling.
        no-color-active :: Option[String] -> Bool
        no-color-active = env-val -> match env-val do
            | Some s -> not (str-is-empty s)
            | None -> false
        end

        ;;; Wraps `text` in ANSI SGR `code` unless `no-color` is `true`.
        style-wrap :: Bool -> String -> String -> String
        style-wrap = no-color code text -> if no-color do
            text
        else
            "\x1B[${code}m${text}\x1B[0m"
        end

        ;;; Applies ANSI bold styling unless `no-color` is `true`.
        style-bold :: Bool -> String -> String
        style-bold = no-color text -> style-wrap no-color "1" text

        ;;; Applies ANSI dim styling unless `no-color` is `true`.
        style-dim :: Bool -> String -> String
        style-dim = no-color text -> style-wrap no-color "2" text

        ;;; Applies ANSI italic styling unless `no-color` is `true`.
        style-italic :: Bool -> String -> String
        style-italic = no-color text -> style-wrap no-color "3" text

        ;;; Applies ANSI underline styling unless `no-color` is `true`.
        style-underline :: Bool -> String -> String
        style-underline = no-color text -> style-wrap no-color "4" text

        fg-code = color -> match color do
            | :black -> "30"
            | :red -> "31"
            | :green -> "32"
            | :yellow -> "33"
            | :blue -> "34"
            | :magenta -> "35"
            | :cyan -> "36"
            | :white -> "37"
            | :gray -> "90"
            | _ -> "39"
        end

        bg-code = color -> match color do
            | :black -> "40"
            | :red -> "41"
            | :green -> "42"
            | :yellow -> "43"
            | :blue -> "44"
            | :magenta -> "45"
            | :cyan -> "46"
            | :white -> "47"
            | :gray -> "100"
            | _ -> "49"
        end

        ;;; Applies ANSI foreground color keyword (`:red`, `:green`, `:yellow`,
        ;;; `:blue`, `:magenta`, `:cyan`, `:white`, `:gray`, `:black`) unless `no-color` is `true`.
        style-fg :: Bool -> Keyword -> String -> String
        style-fg = no-color color text -> style-wrap no-color (fg-code color) text

        ;;; Applies ANSI background color keyword unless `no-color` is `true`.
        style-bg :: Bool -> Keyword -> String -> String
        style-bg = no-color color text -> style-wrap no-color (bg-code color) text

        ;;; ANSI SGR reset escape sequence (`""` when `no-color` is `true`).
        style-reset :: Bool -> String
        style-reset = no-color -> if no-color do "" else "\x1B[0m" end

        ;;; ANSI cursor movement escape sequence to 1-based `(row, col)`.
        move-to :: Int -> Int -> String
        move-to = row col -> "\x1B[${max 1 row};${max 1 col}H"

        ;;; ANSI sequence clearing the entire screen and homing the cursor.
        clear-screen :: String
        clear-screen = "\x1B[2J\x1B[H"

        ;;; ANSI sequence clearing the current line.
        clear-line :: String
        clear-line = "\x1B[2K"

        ;; Replaces tabs with 4 spaces and CR/LF line breaks with spaces so
        ;; single-line widgets and `draw-box` borders align with `str-display-width`.
        sanitize-line :: String -> String
        sanitize-line = s -> s
            |> str-replace "\r\n" " "
            |> str-replace "\n" " "
            |> str-replace "\r" " "
            |> str-replace "\t" "    "

        ;;; Truncates UTF-8 `text` cleanly at UAX #29 grapheme boundaries so its
        ;;; terminal display width (`str-display-width`) never exceeds `max-w`,
        ;;; preserving ANSI CSI/OSC/ESC sequences zero-width, closing any open
        ;;; OSC 8 hyperlink with `\x1B]8;;\x07\x1B[0m`, and appending an SGR
        ;;; reset (`\x1B[0m`) whenever styling was active before truncation.
        truncate-width :: Int -> String -> String
        truncate-width = max-w text -> cond do
            | max-w <= 0 -> ""
            | str-display-width text <= max-w -> text
            | not (str-contains "\x1B" text) -> do
                scan-plain = remaining used acc -> match remaining do
                    | [] -> str-concat (list-reverse acc)
                    | [g, ..tail] -> do
                        gw = str-display-width g
                        if used + gw > max-w do
                            str-concat (list-reverse acc)
                        else
                            scan-plain tail (used + gw) [g, ..acc]
                        end
                    end
                end
                scan-plain (str-graphemes text) 0 []
            end
            | else -> do
                ansi-matches = regex-find-all /\e '[' <[\x30..\x3F]>* <[\x20..\x2F]>* <[\x40..\x7E]> | \e ']' .*? [ '\x07' | '\e\\' ] | \e ./ text
                total-len = str-byte-len text
                next-osc8 = seq was-open -> if not (str-starts-with "\x1B]8;" seq) do
                    was-open
                else
                    n = str-byte-len seq
                    end-idx = cond do
                        | str-ends-with "\x1B\\" seq -> n - 2
                        | str-ends-with "\x07" seq -> n - 1
                        | else -> n
                    end
                    body = option-or "" (str-byte-slice-opt 4 end-idx seq)
                    match str-split ";" body do
                        | [_, ""] -> false
                        | [_, ..rest] -> not (is-empty rest)
                        | _ -> false
                    end
                end
                flush-pending = remaining acc osc8-open -> match remaining do
                    | [] -> (acc, osc8-open)
                    | [seq, ..tail] ->
                        flush-pending tail [seq, ..acc] (next-osc8 seq osc8-open)
                end
                finish = acc emitted-ansi osc8-open -> do
                    out = cond do
                        | osc8-open -> ["\x1B]8;;\x07\x1B[0m", ..acc]
                        | emitted-ansi -> ["\x1B[0m", ..acc]
                        | else -> acc
                    end
                    str-concat (list-reverse out)
                end
                take-plain = clusters used acc pending emitted-ansi osc8-open -> match clusters do
                    | [] -> (false, used, acc, pending, emitted-ansi, osc8-open)
                    | [g, ..tail] -> do
                        gw = str-display-width g
                        cond do
                            | used + gw > max-w -> (true, used, acc, pending, emitted-ansi, osc8-open)
                            | is-empty pending -> take-plain tail (used + gw) [g, ..acc] [] emitted-ansi osc8-open
                            | else -> do
                                (flushed-acc, next-open) =
                                    flush-pending (list-reverse pending) acc osc8-open
                                take-plain tail (used + gw) [g, ..flushed-acc] [] true next-open
                            end
                        end
                    end
                end
                walk = cursor rem-matches used acc pending emitted-ansi osc8-open -> match rem-matches do
                    | [] -> do
                        tail-seg = option-or "" (str-byte-slice-opt cursor total-len text)
                        (_, _, final-acc, _, final-ansi, final-open) =
                            take-plain (str-graphemes tail-seg) used acc pending emitted-ansi osc8-open
                        finish final-acc final-ansi final-open
                    end
                    | [m, ..more] -> do
                        seg-start = max cursor m.start
                        next-cursor = max seg-start m.end
                        plain-seg = option-or "" (str-byte-slice-opt cursor seg-start text)
                        (stopped, next-used, next-acc, next-pending, next-ansi, next-open) =
                            take-plain (str-graphemes plain-seg) used acc pending emitted-ansi osc8-open
                        if stopped or next-used >= max-w do
                            finish next-acc next-ansi next-open
                        else
                            walk next-cursor more next-used next-acc [m.text, ..next-pending] next-ansi next-open
                        end
                    end
                end
                walk 0 ansi-matches 0 [] [] false false
            end
        end

        ;;; Pads or ANSI-safely truncates `text` on the right with spaces to exact
        ;;; terminal display width `width`.
        pad-width-right :: Int -> String -> String
        pad-width-right = width text -> do
            w = str-display-width text
            if w >= width do
                clipped = truncate-width width text
                clipped-w = str-display-width clipped
                clipped ~ (str-repeat (max 0 (width - clipped-w)) " ")
            else
                text ~ (str-repeat (width - w) " ")
            end
        end

        ;;; Pads or ANSI-safely truncates `text` on the left with spaces to exact
        ;;; terminal display width `width`.
        pad-width-left :: Int -> String -> String
        pad-width-left = width text -> do
            w = str-display-width text
            if w >= width do
                clipped = truncate-width width text
                clipped-w = str-display-width clipped
                (str-repeat (max 0 (width - clipped-w)) " ") ~ clipped
            else
                (str-repeat (width - w) " ") ~ text
            end
        end

        ;;; Draws a Unicode box (`┌─┐│└─┘`) of total width `width` around `lines`
        ;;; with optional `title`.
        draw-box :: Int -> String -> List[String] -> String
        draw-box = width title lines -> do
            inner = max 2 (width - 2)
            clean-title = sanitize-line title
            title-budget = inner - 2
            top = if str-is-empty clean-title or title-budget <= 0 do
                "┌" ~ (str-repeat inner "─") ~ "┐"
            else
                clipped = truncate-width title-budget clean-title
                if str-is-empty clipped do
                    "┌" ~ (str-repeat inner "─") ~ "┐"
                else
                    label = " " ~ clipped ~ " "
                    pad-w = max 0 (inner - str-display-width label)
                    "┌" ~ label ~ (str-repeat pad-w "─") ~ "┐"
                end
            end
            body = map (line -> "│" ~ (pad-width-right inner (sanitize-line line)) ~ "│") lines
            bot = "└" ~ (str-repeat inner "─") ~ "┘"
            str-join "\n" ([top] ++ body ++ [bot])
        end

        ;;; Renders a selectable list widget highlighting 0-based `selected` row.
        render-list :: Bool -> Int -> Int -> List[String] -> List[String]
        render-list = no-color selected width items -> do
            iter = idx remaining acc -> match remaining do
                | [] -> list-reverse acc
                | [item, ..tail] -> do
                    is-sel = idx == selected
                    prefix = if is-sel do "> " else "  " end
                    line = pad-width-right width (prefix ~ item)
                    styled = if is-sel do style-bold no-color (style-fg no-color :cyan line) else line end
                    iter (idx + 1) tail [styled, ..acc]
                end
            end
            iter 0 items []
        end

        ;;; Renders a fixed-column table from `(headers, col-widths, rows)`.
        render-table :: List[String] -> List[Int] -> List[List[String]] -> List[String]
        render-table = headers widths rows -> do
            fmt-row = cells -> do
                iter = ws cs acc -> match (ws, cs) do
                    | ([w, ..tw], [c, ..tc]) -> iter tw tc [pad-width-right w c, ..acc]
                    | ([w, ..tw], []) -> iter tw [] [pad-width-right w "", ..acc]
                    | _ -> str-join " │ " (list-reverse acc)
                end
                iter widths cells []
            end
            sep = str-join "─┼─" (map (w -> str-repeat w "─") widths)
            [fmt-row headers, sep] ++ (map fmt-row rows)
        end

        ;;; Renders a single-line status bar of width `width` with `left` and `right` text.
        render-status-bar :: Bool -> Int -> String -> String -> String
        render-status-bar = no-color width left right -> do
            lw = str-display-width left
            rw = str-display-width right
            gap = max 1 (width - lw - rw)
            line = truncate-width width (left ~ (str-repeat gap " ") ~ right)
            style-bold no-color (style-bg no-color :blue (style-fg no-color :white (pad-width-right width line)))
        end

        ;;; Renders a Unicode progress bar (`[████░░░░] 50%`) of bar width `bar-width`.
        render-progress :: Int -> Int -> Int -> String
        render-progress = bar-width done total -> do
            safe-width = max 0 bar-width
            safe-total = max 1 total
            clamped = clamp 0 safe-total done
            filled = (clamped * safe-width) / safe-total
            pct = (clamped * 100) / safe-total
            "[${str-repeat filled "█"}${str-repeat (max 0 (safe-width - filled)) "░"}] ${pct}%"
        end

        ;;; Wraps `text` by words and UAX #29 graphemes to fit within `max 1 width`
        ;;; terminal display columns, sanitizing tabs and splitting overlong words
        ;;; cleanly without stalling.
        wrap-text :: Int -> String -> List[String]
        wrap-text = width text -> do
            w = max 1 width
            split-word = word -> if str-display-width word <= w do
                [word]
            else
                scan-grapheme = remaining cur cur-w acc -> match remaining do
                    | [] -> if is-empty cur do acc else [..acc, str-concat cur] end
                    | [g, ..tail] -> do
                        gw = str-display-width g
                        cond do
                            | is-empty cur -> scan-grapheme tail [g] gw acc
                            | cur-w + gw <= w -> scan-grapheme tail [..cur, g] (cur-w + gw) acc
                            | else -> scan-grapheme tail [g] gw [..acc, str-concat cur]
                        end
                    end
                end
                scan-grapheme (str-graphemes word) [] 0 []
            end
            wrap-para = raw-para -> do
                para = raw-para |> str-replace "\r" "" |> str-replace "\t" "    "
                words = str-words para
                if is-empty words do
                    [""]
                else
                    chunks = flat-map split-word words
                    pack = remaining cur cur-w acc -> match remaining do
                        | [] -> [..acc, cur]
                        | [chunk, ..tail] -> do
                            cw = str-display-width chunk
                            if cur-w + 1 + cw <= w do
                                pack tail (cur ~ " " ~ chunk) (cur-w + 1 + cw) acc
                            else
                                pack tail chunk cw [..acc, cur]
                            end
                        end
                    end
                    match chunks do
                        | [] -> [""]
                        | [first-chunk, ..rest-chunks] ->
                            pack rest-chunks first-chunk (str-display-width first-chunk) []
                    end
                end
            end
            if str-is-empty text do
                []
            else
                flat-map wrap-para (str-lines text)
            end
        end

        ;;; Vertically stacks blocks of rendered lines into a single line list.
        vstack :: List[List[String]] -> List[String]
        vstack = blocks -> concat blocks

        ;;; Horizontally joins fixed-width `(col-width, lines)` columns separated by
        ;;; `max 0 gap` ASCII spaces, padding shorter columns with spaces and clamping
        ;;; every cell to its column width.
        hstack :: Int -> List[(Int, List[String])] -> List[String]
        hstack = gap cols -> do
            sep = str-repeat (max 0 gap) " "
            max-rows = reduce (acc (_, lines) -> max acc (count lines)) 0 cols
            build-row = r -> do
                cells = map ((col-w, lines) -> do
                    safe-w = max 0 col-w
                    cell = list-get-or r "" lines
                    pad-width-right safe-w (sanitize-line cell)
                end) cols
                str-join sep cells
            end
            iter = r acc -> if r >= max-rows do
                acc
            else
                iter (r + 1) [..acc, build-row r]
            end
            iter 0 []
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
                    | None -> state
                end
            end
            loop init-state
        end

        ;;; Flicker-free Elm-architecture TUI event loop: queries `Term-Size` once
        ;;; before entering the loop (updating row count on `Ev-Resize`), clips
        ;;; rendered output to the active terminal height so oversized frames never
        ;;; scroll the alternate screen, wraps frames in DEC synchronized output
        ;;; (`\x1B[?2026h\x1B[H` ... `\x1B[K` per line joined by `\r\n` ...
        ;;; `\x1B[J\x1B[?2026l`) without `\x1B[2J` clear flicker, and skips `view`
        ;;; and `Term-Write` completely on `No-Redraw`.
        run-app-dirty :: Int -> s -> (s -> String can e) -> (s -> Term-Event -> Dirty-Step[s, r] can e) -> r can (Term-Size, Term-Write, Term-Read-Event, ..e)
        run-app-dirty = poll-ms init-state view update -> do
            (_, init-rows) = Term-Size ()
            render-sync = state rows -> do
                lines = str-lines (view state)
                clipped = if rows > 0 do list-slice 0 rows lines else lines end
                body = str-join "\r\n" (map (line -> line ~ "\x1B[K") clipped)
                Term-Write ("\x1B[?2026h\x1B[H" ~ body ~ "\x1B[J\x1B[?2026l")
            end
            loop = state dirty rows -> do
                if dirty do
                    render-sync state rows
                else
                    ()
                end
                ev = Term-Read-Event poll-ms
                next-rows = match ev do
                    | Ev-Resize (_, r) -> r
                    | _ -> rows
                end
                match update state ev do
                    | No-Redraw next-s -> loop next-s false next-rows
                    | Redraw next-s -> loop next-s true next-rows
                    | Quit result -> result
                end
            end
            loop init-state true init-rows
        end

        ;;; Pure zero-`mut` deterministic TUI test handler simulating a terminal of
        ;;; `size = (cols, rows)` and feeding `events` to `Term-Read-Event`,
        ;;; returning `(result, rendered-frames)` without touching any real TTY.
        with-mock-term = size events thunk -> do
            runner = do
                on-effect k do
                    | Term-Enter-Raw () -> st -> (k.resume ()) st
                    | Term-Exit-Raw () -> st -> (k.resume ()) st
                    | Term-Enter-Alt () -> st -> (k.resume ()) st
                    | Term-Exit-Alt () -> st -> (k.resume ()) st
                    | Term-Hide-Cursor () -> st -> (k.resume ()) st
                    | Term-Show-Cursor () -> st -> (k.resume ()) st
                    | Term-Size () -> st -> (k.resume size) st
                    | Term-Write frame -> st -> do
                        (evs, frames) = st
                        (k.resume ()) (evs, [..frames, frame])
                    end
                    | Term-Read-Event _ -> st -> do
                        (evs, frames) = st
                        match evs do
                            | [] -> (k.resume Ev-Eof) ([], frames)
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
