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

;;; Pure single-line text input widget with UTF-8 grapheme cursor motion,
;;; masked passphrase mode, placeholder text, and optional validation error.
record Text-Input = {
    value :: String,
    cursor :: Int,
    placeholder :: String,
    masked :: Bool,
    error :: Option[String],
}

;;; Single selectable entry inside a `Multi-Select` checklist widget.
record Multi-Select-Item = {
    id :: String,
    label :: String,
    selected :: Bool,
    disabled :: Bool,
}

;;; Pure multi-selection checklist widget with keyboard navigation and disabled items.
record Multi-Select = {
    items :: List[Multi-Select-Item],
    cursor :: Int,
}

;;; Pure scrollable text viewport tracking visible window `offset` and `height`.
record Viewport = {
    lines :: List[String],
    offset :: Int,
    height :: Int,
}

;;; Pure confirmation modal supporting either `y`/`n` keypresses (`phrase = None`)
;;; or exact confirmation-phrase typing (`phrase = Some req`).
record Confirm = {
    prompt :: String,
    phrase :: Option[String],
    input :: Text-Input,
    confirmed :: Bool,
}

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
    @pub { term }
    term = mod do
        @pub {
            term-size, term-write, term-read-event,
            with-raw-term, with-alt-screen, with-hidden-cursor, with-tui, with-suspended-tui,
            no-color-active, style-wrap,
            style-bold, style-dim, style-italic, style-underline,
            style-fg, style-bg, style-reset,
            move-to, clear-screen, clear-line,
            pad-right, pad-left, truncate-width,
            draw-box, render-list, render-table, render-status-bar, render-progress,
            make-text-input, set-text-input-error, update-text-input, render-text-input,
            make-multi-select, update-multi-select, selected-ids, render-multi-select,
            make-viewport, update-viewport, render-viewport,
            wrap-text, vstack, hstack,
            make-confirm, update-confirm, is-confirmed, render-confirm,
            run-app, run-app-dirty, with-mock-term,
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
        truncate-width = max-w text -> if max-w <= 0 do
            ""
        else if str-display-width text <= max-w do
            text
        else if not (str-contains "\x1B" text) do
            go-plain = (rem, used, acc) -> match rem do
                | [] -> str-concat (list-reverse acc)
                | [g, ..tail] -> do
                    gw = str-display-width g
                    if used + gw > max-w do
                        str-concat (list-reverse acc)
                    else
                        go-plain (tail, used + gw, [g, ..acc])
                    end
                end
            end
            go-plain (str-graphemes text, 0, [])
        else
            ansi-matches = regex-find-all /\e '[' <[\x30..\x3F]>* <[\x20..\x2F]>* <[\x40..\x7E]> | \e ']' .*? [ '\x07' | '\e\\' ] | \e ./ text
            total-len = str-byte-len text
            next-osc8 = (seq, was-open) -> if not (str-starts-with "\x1B]8;" seq) do
                was-open
            else
                n = str-byte-len seq
                end-idx = if str-ends-with "\x1B\\" seq do
                    n - 2
                else if str-ends-with "\x07" seq do
                    n - 1
                else
                    n
                end
                body = option-or "" (str-byte-slice-opt 4 end-idx seq)
                match str-split ";" body do
                    | [_, ""] -> false
                    | [_, ..rest] -> not (is-empty rest)
                    | _ -> false
                end
            end
            flush-pending = (rem, acc, osc8-open) -> match rem do
                | [] -> (acc, osc8-open)
                | [seq, ..tail] ->
                    flush-pending (tail, [seq, ..acc], next-osc8 (seq, osc8-open))
            end
            finish = (acc, emitted-ansi, osc8-open) -> do
                out = if osc8-open do
                    ["\x1B]8;;\x07\x1B[0m", ..acc]
                else if emitted-ansi do
                    ["\x1B[0m", ..acc]
                else
                    acc
                end
                str-concat (list-reverse out)
            end
            take-plain = (clusters, used, acc, pending, emitted-ansi, osc8-open) -> match clusters do
                | [] -> (false, used, acc, pending, emitted-ansi, osc8-open)
                | [g, ..tail] -> do
                    gw = str-display-width g
                    if used + gw > max-w do
                        (true, used, acc, pending, emitted-ansi, osc8-open)
                    else if is-empty pending do
                        take-plain (tail, used + gw, [g, ..acc], [], emitted-ansi, osc8-open)
                    else
                        (flushed-acc, next-open) =
                            flush-pending (list-reverse pending, acc, osc8-open)
                        take-plain (tail, used + gw, [g, ..flushed-acc], [], true, next-open)
                    end
                end
            end
            walk = (cursor, rem-matches, used, acc, pending, emitted-ansi, osc8-open) -> match rem-matches do
                | [] -> do
                    tail-seg = option-or "" (str-byte-slice-opt cursor total-len text)
                    (_, _, final-acc, _, final-ansi, final-open) =
                        take-plain (str-graphemes tail-seg, used, acc, pending, emitted-ansi, osc8-open)
                    finish (final-acc, final-ansi, final-open)
                end
                | [m, ..more] -> do
                    seg-start = max cursor m.start
                    next-cursor = max seg-start m.end
                    plain-seg = option-or "" (str-byte-slice-opt cursor seg-start text)
                    (stopped, next-used, next-acc, next-pending, next-ansi, next-open) =
                        take-plain (str-graphemes plain-seg, used, acc, pending, emitted-ansi, osc8-open)
                    if stopped or next-used >= max-w do
                        finish (next-acc, next-ansi, next-open)
                    else
                        walk (next-cursor, more, next-used, next-acc, [m.text, ..next-pending], next-ansi, next-open)
                    end
                end
            end
            walk (0, ansi-matches, 0, [], [], false, false)
        end

        ;;; Pads `text` on the right with spaces to terminal display width `width`.
        pad-right :: Int -> String -> String
        pad-right = width text -> do
            w = str-display-width text
            if w >= width do
                clipped = truncate-width width text
                clipped-w = str-display-width clipped
                clipped ~ (str-repeat (max 0 (width - clipped-w)) " ")
            else
                text ~ (str-repeat (width - w) " ")
            end
        end

        ;;; Pads `text` on the left with spaces to terminal display width `width`.
        pad-left :: Int -> String -> String
        pad-left = width text -> do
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
                    rem = max 0 (inner - str-display-width label)
                    "┌" ~ label ~ (str-repeat rem "─") ~ "┐"
                end
            end
            body = map (line -> "│" ~ (pad-right inner (sanitize-line line)) ~ "│") lines
            bot = "└" ~ (str-repeat inner "─") ~ "┘"
            str-join "\n" ([top] ++ body ++ [bot])
        end

        ;;; Renders a selectable list widget highlighting 0-based `selected` row.
        render-list :: Bool -> Int -> Int -> List[String] -> List[String]
        render-list = no-color selected width items -> do
            go = (idx, rem, acc) -> match rem do
                | [] -> list-reverse acc
                | [item, ..tail] -> do
                    is-sel = idx == selected
                    prefix = if is-sel do "> " else "  " end
                    line = pad-right width (prefix ~ item)
                    styled = if is-sel do style-bold no-color (style-fg no-color :cyan line) else line end
                    go (idx + 1, tail, [styled, ..acc])
                end
            end
            go (0, items, [])
        end

        ;;; Renders a fixed-column table from `(headers, col-widths, rows)`.
        render-table :: List[String] -> List[Int] -> List[List[String]] -> List[String]
        render-table = headers widths rows -> do
            fmt-row = cells -> do
                go = (ws, cs, acc) -> match (ws, cs) do
                    | ([w, ..tw], [c, ..tc]) -> go (tw, tc, [pad-right w c, ..acc])
                    | ([w, ..tw], []) -> go (tw, [], [pad-right w "", ..acc])
                    | _ -> str-join " │ " (list-reverse acc)
                end
                go (widths, cells, [])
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
            style-bold no-color (style-bg no-color :blue (style-fg no-color :white (pad-right width line)))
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

        ;;; Constructs an empty `Text-Input` with `placeholder` text and optional
        ;;; `masked` passphrase rendering.
        make-text-input :: String -> Bool -> Text-Input
        make-text-input = placeholder masked -> Text-Input {
            value = "",
            cursor = 0,
            placeholder = placeholder,
            masked = masked,
            error = None,
        }

        ;;; Sets or clears the validation error banner on a `Text-Input`.
        set-text-input-error :: Option[String] -> Text-Input -> Text-Input
        set-text-input-error = err ti -> Text-Input { ..ti, error = err }

        ;;; Applies a `Term-Key` edit or cursor motion to `ti`, keeping `cursor`
        ;;; clamped to UTF-8 grapheme cluster bounds `[0, str-len value]` and clearing
        ;;; stale validation errors on edit.
        update-text-input :: Term-Key -> Text-Input -> Text-Input
        update-text-input = key ti -> do
            n = str-len ti.value
            cur = clamp 0 n ti.cursor
            match key do
                | Key-Char ch -> do
                    before = str-slice 0 cur ti.value
                    after = str-slice cur n ti.value
                    prefix = before ~ ch
                    next-val = prefix ~ after
                    next-cur = clamp 0 (str-len next-val) (str-len prefix)
                    Text-Input { ..ti, value = next-val, cursor = next-cur, error = None }
                end
                | Key-Backspace -> if cur > 0 do
                    before = str-slice 0 (cur - 1) ti.value
                    after = str-slice cur n ti.value
                    Text-Input { ..ti, value = before ~ after, cursor = cur - 1, error = None }
                else
                    Text-Input { ..ti, cursor = 0 }
                end
                | Key-Delete -> if cur < n do
                    before = str-slice 0 cur ti.value
                    after = str-slice (cur + 1) n ti.value
                    Text-Input { ..ti, value = before ~ after, cursor = cur, error = None }
                else
                    Text-Input { ..ti, cursor = n }
                end
                | Key-Left -> Text-Input { ..ti, cursor = max 0 (cur - 1) }
                | Key-Right -> Text-Input { ..ti, cursor = min n (cur + 1) }
                | Key-Home -> Text-Input { ..ti, cursor = 0 }
                | Key-End -> Text-Input { ..ti, cursor = n }
                | Key-Ctrl "u" -> Text-Input { ..ti, value = "", cursor = 0, error = None }
                | _ -> Text-Input { ..ti, cursor = cur }
            end
        end

        ;;; Renders `ti` within `width` display columns, masking each grapheme as `"*"`
        ;;; when `ti.masked` is `true`, showing a dim placeholder when empty, drawing a
        ;;; reverse-video cursor cell, and appending a styled error line when `ti.error`
        ;;; is `Some msg`.
        render-text-input :: Int -> Text-Input -> String
        render-text-input = width ti -> do
            w = max 1 width
            main-line = if str-is-empty ti.value do
                ph = sanitize-line ti.placeholder
                if w <= 1 or str-is-empty ph do
                    "\x1B[7m \x1B[0m"
                else
                    "\x1B[7m \x1B[0m" ~ style-dim false (truncate-width (w - 1) ph)
                end
            else
                n = str-len ti.value
                cur = clamp 0 n ti.cursor
                gs = if ti.masked do
                    map (_ -> "*") (range 0 n)
                else
                    map sanitize-line (str-graphemes ti.value)
                end
                before-gs = list-slice 0 cur gs
                at-cur = list-get-or cur " " gs
                after = str-concat (list-slice (cur + 1) n gs)
                cur-w = max 1 (str-display-width at-cur)
                budget = max 0 (w - cur-w)
                take-tail-fit = (rev-gs, used, acc) -> match rev-gs do
                    | [] -> str-concat (list-reverse acc)
                    | [g, ..tail] -> do
                        gw = str-display-width g
                        if used + gw > budget do
                            str-concat (list-reverse acc)
                        else
                            take-tail-fit (tail, used + gw, [..acc, g])
                        end
                    end
                end
                before = take-tail-fit (list-reverse before-gs, 0, [])
                truncate-width w (before ~ "\x1B[7m" ~ at-cur ~ "\x1B[0m" ~ after)
            end
            match ti.error do
                | Some msg -> main-line ~ "\n" ~ style-fg false :red (truncate-width w (sanitize-line msg))
                | None -> main-line
            end
        end

        ;;; Constructs a `Multi-Select` widget initialized at cursor `0`.
        make-multi-select :: List[Multi-Select-Item] -> Multi-Select
        make-multi-select = items -> Multi-Select { items = items, cursor = 0 }

        ;;; Applies keyboard navigation (`Up`/`k`, `Down`/`j`, `Home`, `End`) and
        ;;; spacebar toggling (ignoring `disabled` items) to a `Multi-Select` widget.
        update-multi-select :: Term-Key -> Multi-Select -> Multi-Select
        update-multi-select = key ms -> do
            n = count ms.items
            if n == 0 do
                Multi-Select { ..ms, cursor = 0 }
            else
                max-idx = n - 1
                cur = clamp 0 max-idx ms.cursor
                match key do
                    | Key-Up | Key-Char "k" -> Multi-Select { ..ms, cursor = max 0 (cur - 1) }
                    | Key-Down | Key-Char "j" -> Multi-Select { ..ms, cursor = min max-idx (cur + 1) }
                    | Key-Home -> Multi-Select { ..ms, cursor = 0 }
                    | Key-End -> Multi-Select { ..ms, cursor = max-idx }
                    | Key-Char " " -> do
                        toggle = item -> if item.disabled do
                            item
                        else
                            Multi-Select-Item { ..item, selected = not item.selected }
                        end
                        next-items = option-or ms.items (list-update cur toggle ms.items)
                        Multi-Select { items = next-items, cursor = cur }
                    end
                    | _ -> Multi-Select { ..ms, cursor = cur }
                end
            end
        end

        ;;; Returns the `id`s of all currently selected items in list order.
        selected-ids :: Multi-Select -> List[String]
        selected-ids = ms -> ms.items |> filter .selected |> map .id

        ;;; Renders a `Multi-Select` checklist within `width` display columns using
        ;;; `[x]` / `[ ]` / `[-]` markers, `>` cursor highlight, and ANSI-preserving
        ;;; `truncate-width`.
        render-multi-select :: Int -> Multi-Select -> List[String]
        render-multi-select = width ms -> do
            n = count ms.items
            cur = if n == 0 do 0 else clamp 0 (n - 1) ms.cursor end
            go = (idx, rem, acc) -> match rem do
                | [] -> acc
                | [item, ..tail] -> do
                    is-cur = idx == cur
                    marker = if is-cur do "> " else "  " end
                    box = if item.disabled do
                        "[-] "
                    else if item.selected do
                        "[x] "
                    else
                        "[ ] "
                    end
                    raw = marker ~ box ~ sanitize-line item.label
                    styled = if item.disabled do
                        style-dim false raw
                    else if is-cur do
                        style-bold false (style-fg false :cyan raw)
                    else
                        raw
                    end
                    go (idx + 1, tail, [..acc, truncate-width width styled])
                end
            end
            go (0, ms.items, [])
        end

        ;;; Constructs a scrollable `Viewport` displaying `max 1 height` rows starting at offset `0`.
        make-viewport :: Int -> List[String] -> Viewport
        make-viewport = height lines -> Viewport {
            lines = lines,
            offset = 0,
            height = max 1 height,
        }

        ;;; Scrolls `vp` in response to navigation keys (`Down`/`j`, `Up`/`k`,
        ;;; `Page-Down`, `Page-Up`, `Home`/`g`, `End`/`G`), clamping `offset` to
        ;;; `[0, max 0 (count lines - height)]`.
        update-viewport :: Term-Key -> Viewport -> Viewport
        update-viewport = key vp -> do
            h = max 1 vp.height
            max-off = max 0 (count vp.lines - h)
            cur = clamp 0 max-off vp.offset
            next-off = match key do
                | Key-Down | Key-Char "j" -> clamp 0 max-off (cur + 1)
                | Key-Up | Key-Char "k" -> clamp 0 max-off (cur - 1)
                | Key-Page-Down -> clamp 0 max-off (cur + h)
                | Key-Page-Up -> clamp 0 max-off (cur - h)
                | Key-Home | Key-Char "g" -> 0
                | Key-End | Key-Char "G" -> max-off
                | _ -> cur
            end
            Viewport { ..vp, offset = next-off, height = h }
        end

        ;;; Slices the visible `height` rows of `vp`, padding or truncating every row
        ;;; safely to `width` display columns.
        render-viewport :: Int -> Viewport -> List[String]
        render-viewport = width vp -> do
            h = max 1 vp.height
            w = max 0 width
            max-off = max 0 (count vp.lines - h)
            off = clamp 0 max-off vp.offset
            visible = list-slice off (off + h) vp.lines
            formatted = map (line -> pad-right w (sanitize-line line)) visible
            missing = max 0 (h - count formatted)
            if missing == 0 do
                formatted
            else
                blank = str-repeat w " "
                formatted ++ map (_ -> blank) (range 0 missing)
            end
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
                go-g = (rem, cur, cur-w, acc) -> match rem do
                    | [] -> if is-empty cur do acc else [..acc, str-concat cur] end
                    | [g, ..tail] -> do
                        gw = str-display-width g
                        if is-empty cur do
                            go-g (tail, [g], gw, acc)
                        else if cur-w + gw <= w do
                            go-g (tail, [..cur, g], cur-w + gw, acc)
                        else
                            go-g (tail, [g], gw, [..acc, str-concat cur])
                        end
                    end
                end
                go-g (str-graphemes word, [], 0, [])
            end
            wrap-para = raw-para -> do
                para = raw-para |> str-replace "\r" "" |> str-replace "\t" "    "
                words = str-words para
                if is-empty words do
                    [""]
                else
                    chunks = flat-map split-word words
                    pack = (rem, cur, cur-w, acc) -> match rem do
                        | [] -> [..acc, cur]
                        | [chunk, ..tail] -> do
                            cw = str-display-width chunk
                            if cur-w + 1 + cw <= w do
                                pack (tail, cur ~ " " ~ chunk, cur-w + 1 + cw, acc)
                            else
                                pack (tail, chunk, cw, [..acc, cur])
                            end
                        end
                    end
                    match chunks do
                        | [] -> [""]
                        | [first-chunk, ..rest-chunks] ->
                            pack (rest-chunks, first-chunk, str-display-width first-chunk, [])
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
                    pad-right safe-w (sanitize-line cell)
                end) cols
                str-join sep cells
            end
            go = (r, acc) -> if r >= max-rows do
                acc
            else
                go (r + 1, [..acc, build-row r])
            end
            go (0, [])
        end

        ;;; Constructs a confirmation modal; pass `None` for `y`/`n` confirmation or
        ;;; `Some phrase` to require typing `phrase` and pressing `Enter`.
        make-confirm :: String -> Option[String] -> Confirm
        make-confirm = prompt phrase -> do
            ph = match phrase do
                | Some req -> "Type '" ~ req ~ "' and press Enter"
                | None -> "Press y to confirm, n to cancel"
            end
            Confirm {
                prompt = prompt,
                phrase = phrase,
                input = make-text-input ph false,
                confirmed = false,
            }
        end

        ;;; Updates `confirm` with a keypress (`y`/`Y`/`n`/`N` when `phrase == None`,
        ;;; or `Text-Input` editing plus `Key-Enter` verification when `phrase == Some req`).
        update-confirm :: Term-Key -> Confirm -> Confirm
        update-confirm = key confirm -> match confirm.phrase do
            | None -> match key do
                | Key-Char "y" | Key-Char "Y" -> Confirm { ..confirm, confirmed = true }
                | Key-Char "n" | Key-Char "N" | Key-Esc -> Confirm { ..confirm, confirmed = false }
                | _ -> confirm
            end
            | Some req -> match key do
                | Key-Enter -> if confirm.input.value == req do
                    Confirm {
                        ..confirm,
                        input = set-text-input-error None confirm.input,
                        confirmed = true,
                    }
                else
                    Confirm {
                        ..confirm,
                        input = set-text-input-error (Some ("Expected exact phrase: " ~ req)) confirm.input,
                        confirmed = false,
                    }
                end
                | Key-Esc -> Confirm { ..confirm, confirmed = false }
                | other -> Confirm {
                    ..confirm,
                    input = update-text-input other confirm.input,
                    confirmed = false,
                }
            end
        end

        ;;; Returns `true` when the user has confirmed the modal.
        is-confirmed :: Confirm -> Bool
        is-confirmed = confirm -> confirm.confirmed

        ;;; Renders `confirm` as a Unicode-boxed modal of width `max 6 width`.
        render-confirm :: Int -> Confirm -> String
        render-confirm = width confirm -> do
            w = max 6 width
            inner = max 2 (w - 2)
            prompt-lines = wrap-text inner confirm.prompt
            body = match confirm.phrase do
                | None -> do
                    hint = if confirm.confirmed do "[Confirmed]" else "[y] Confirm   [n] Cancel" end
                    prompt-lines ++ ["", hint]
                end
                | Some req -> do
                    status = if confirm.confirmed do
                        "[Confirmed]"
                    else
                        "Type \"" ~ req ~ "\" and press Enter"
                    end
                    input-lines = str-lines (render-text-input inner confirm.input)
                    prompt-lines ++ ["", status] ++ input-lines
                end
            end
            draw-box w "Confirm" body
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

        ;;; Flicker-free Elm-architecture TUI event loop: renders frames wrapped in
        ;;; DEC synchronized output (`\x1B[?2026h\x1B[H` ... `\x1B[K` per line joined
        ;;; by `\r\n` ... `\x1B[J\x1B[?2026l`) without `\x1B[2J` clear flicker,
        ;;; skipping `view` and `Term-Write` completely on `No-Redraw`.
        run-app-dirty :: Int -> s -> (s -> String can e) -> (s -> Term-Event -> Dirty-Step[s, r] can e) -> r can (Term-Write, Term-Read-Event, ..e)
        run-app-dirty = poll-ms init-state view update -> do
            render-sync = state -> do
                lines = str-lines (view state)
                body = str-join "\r\n" (map (line -> line ~ "\x1B[K") lines)
                Term-Write ("\x1B[?2026h\x1B[H" ~ body ~ "\x1B[J\x1B[?2026l")
            end
            loop = (state, dirty) -> do
                if dirty do
                    render-sync state
                else
                    ()
                end
                ev = Term-Read-Event poll-ms
                match update state ev do
                    | No-Redraw next-s -> loop (next-s, false)
                    | Redraw next-s -> loop (next-s, true)
                    | Quit result -> result
                end
            end
            loop (init-state, true)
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
