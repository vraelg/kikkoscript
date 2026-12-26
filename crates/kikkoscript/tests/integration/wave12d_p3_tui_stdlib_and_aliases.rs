//! Wave 12D Pass 3 integration tests covering:
//! - White-Glove #1: `std.term` flicker-free `run-app-dirty`, `with-suspended-tui`,
//!   pure zero-`mut` widgets (`Text-Input`, `Multi-Select`, `Viewport`, `Confirm`),
//!   and layout helpers (`wrap-text`, `vstack`, `hstack`).
//! - White-Glove #7 Stdlib Pack: `prelude.kk` collection helpers (`for-each`,
//!   `find-index`, `take-while`, `drop-while`, `split-by`, `try-reduce`,
//!   `list-sort-str`), `std.fmt` (`str-pad-left-with`, `str-pad-right-with`,
//!   `int-to-hex-padded`, `str-escape-sh`), and `std.cli` (`get-int-opt`,
//!   `get-enum-opt`, `get-key-val-opts`).
//! - Retirement of the 4 duplicate aliases (`reverse`, `dissoc`, `set-inter`,
//!   `std.map.{map-get-in, map-assoc-in, map-update-in}`) and clearing of the 3
//!   keeper `;; TODO:` comments (`count`, `str-at`, `str-to-bytes`).

use kikkoscript::{compile_with_prelude_checked, host::Host, Source};

#[test]
fn wave12d_p3_wg1_run_app_dirty_and_with_suspended_tui() {
    let mut host = Host::sandbox(2_000_000);
    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.term.{
    term-size, with-tui, with-suspended-tui, with-mock-term, run-app-dirty,
}

;; 1. `run-app-dirty`: DEC 2026 sync output, zero `\x1B[2J`, `No-Redraw` skips view & write.
events = [
    Ev-Timeout,
    Ev-Timeout,
    Ev-Key (Key-Char "+"),
    Ev-Timeout,
    Ev-Key (Key-Char "q"),
]
((final-res, view-calls), frames) = with-mock-term (80, 24) events (-> do
    (res, calls) = run-state 0 (-> run-app-dirty 50 10 (n -> "count=${n}\nstatus=ok") (n ev -> match ev do
        | Ev-Timeout -> No-Redraw (n + 1)
        | Ev-Key (Key-Char "+") -> do
            modify-state inc
            Redraw (n + 100)
        end
        | Ev-Key (Key-Char "q") -> Quit n
        | _ -> No-Redraw n
    end))
    (res, calls)
end)

;; Initial draw (n=10) + one redraw after "+" (n=112); 3 `No-Redraw` ticks write 0 frames.
frame-count-ok = count frames == 2
final-res-ok = final-res == 113 and view-calls == 1
f0 = list-get-or 0 "" frames
f1 = list-get-or 1 "" frames
sync-wrap-ok =
    str-starts-with "\x1B[?2026h\x1B[H" f0
    and str-ends-with "\x1B[J\x1B[?2026l" f0
    and not (str-contains "\x1B[2J" f0)
    and str-contains "count=10\x1B[K\r\nstatus=ok\x1B[K" f0
    and str-contains "count=112\x1B[K\r\nstatus=ok\x1B[K" f1

;; Empty view renders clean home + clear-to-bottom sync frame.
(empty-res, empty-frames) = with-mock-term (80, 24) [Ev-Eof] (->
    run-app-dirty 10 () (_ -> "") (_ _ -> Quit :done)
)
empty-frame-ok =
    empty-res == :done
    and empty-frames == ["\x1B[?2026h\x1B[H\x1B[J\x1B[?2026l"]

;; Effectful `view` (querying `term-size ()`) composes cleanly with `run-app-dirty`.
(eff-res, eff-frames) = with-mock-term (80, 24) [Ev-Eof] (->
    run-app-dirty 10 () (_ -> do
        (cols, rows) = term-size ()
        "${cols}x${rows}"
    end) (_ _ -> Quit :ok)
)
effectful-view-ok =
    eff-res == :ok
    and str-contains "80x24" (list-get-or 0 "" eff-frames)

;; 2. `with-suspended-tui`: verifies exact teardown and `defer` restore order on normal return.
record-term-lifecycle = thunk -> do
    runner = do
        on-effect k do
            | Term-Enter-Raw () -> log -> (k.resume ()) [..log, :enter-raw]
            | Term-Exit-Raw () -> log -> (k.resume ()) [..log, :exit-raw]
            | Term-Enter-Alt () -> log -> (k.resume ()) [..log, :enter-alt]
            | Term-Exit-Alt () -> log -> (k.resume ()) [..log, :exit-alt]
            | Term-Hide-Cursor () -> log -> (k.resume ()) [..log, :hide-cursor]
            | Term-Show-Cursor () -> log -> (k.resume ()) [..log, :show-cursor]
        end
        out = thunk ()
        log -> (out, log)
    end
    runner []
end

(sus-val, sus-log) = record-term-lifecycle (-> with-suspended-tui (-> "editor-ok"))
suspend-normal-ok =
    sus-val == "editor-ok"
    and sus-log == [:show-cursor, :exit-alt, :exit-raw, :enter-raw, :enter-alt, :hide-cursor]

;; 3. `with-suspended-tui`: `defer` still restores TUI state in exact order on `raise`.
(err-res, err-log) = record-term-lifecycle (-> try-condition (-> with-suspended-tui (->
    raise :app/editor-failed "boom"
)))
suspend-raise-ok =
    is-err err-res
    and err-log == [:show-cursor, :exit-alt, :exit-raw, :enter-raw, :enter-alt, :hide-cursor]

;; 4. Partial teardown rollback: aborting during `Term-Exit-Alt` rolls back only `:hide-cursor`.
(partial-res, partial-log) = record-term-lifecycle (-> try-condition (-> do
    on-effect k do
        | Term-Exit-Alt () -> raise :app/alt-failed "alt-boom"
    end
    with-suspended-tui (-> "unreachable")
end))
suspend-partial-ok =
    is-err partial-res
    and partial-log == [:show-cursor, :hide-cursor]

;; 5. Full nesting inside `with-tui` restores outer TUI cleanly on exit.
(nested-val, nested-log) = record-term-lifecycle (-> with-tui (-> with-suspended-tui (-> 42)))
nested-ok =
    nested-val == 42
    and nested-log == [
        :enter-raw, :enter-alt, :hide-cursor,
        :show-cursor, :exit-alt, :exit-raw,
        :enter-raw, :enter-alt, :hide-cursor,
        :show-cursor, :exit-alt, :exit-raw,
    ]

[
    frame-count-ok,
    final-res-ok,
    sync-wrap-ok,
    empty-frame-ok,
    effectful-view-ok,
    suspend-normal-ok,
    suspend-raise-ok,
    suspend-partial-ok,
    nested-ok,
]
"#,
        )
        .expect("run-app-dirty and with-suspended-tui must pass");
    assert_eq!(checks, vec![true; 9]);
}

#[test]
fn wave12d_p3_wg1_pure_widgets_and_vt_layout() {
    let mut host = Host::sandbox(4_000_000);
    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.term.{
    pad-right, pad-left, draw-box, render-table,
    make-text-input, set-text-input-error, update-text-input, render-text-input,
    make-multi-select, update-multi-select, selected-ids, render-multi-select,
    make-viewport, update-viewport, render-viewport,
    make-confirm, update-confirm, is-confirmed, render-confirm,
    wrap-text, vstack, hstack,
}

;; 1. `Text-Input`: placeholder, UTF-8 grapheme editing, error clearing, masked mode, narrow scroll.
ti0 = make-text-input "Enter host" false
ti0-rendered = render-text-input 20 ti0
ti-placeholder-ok =
    str-contains "Enter host" ti0-rendered
    and str-contains "\x1B[2m" ti0-rendered
    and str-display-width ti0-rendered <= 20

ti1 = ti0
    |> update-text-input (Key-Char "a")
    |> update-text-input (Key-Char "e\u{0301}")
    |> update-text-input (Key-Char "👨‍👩‍👧‍👦")
    |> update-text-input (Key-Char "b")
    |> update-text-input Key-Left
    |> update-text-input Key-Left
    |> update-text-input (Key-Char "X")
;; Graphemes: ["a", "e\u{0301}", "X", "👨‍👩‍👧‍👦", "b"], cursor = 3
ti-grapheme-insert-ok = ti1.value == "ae\u{0301}X👨‍👩‍👧‍👦b" and ti1.cursor == 3

ti-comb = ti0
    |> update-text-input (Key-Char "e")
    |> update-text-input (Key-Char "b")
    |> update-text-input Key-Left
    |> update-text-input (Key-Char "\u{0301}")
;; Combining mark merges with preceding "e"; cursor stays at grapheme index 1 (before "b").
ti-comb-ok = ti-comb.value == "e\u{0301}b" and ti-comb.cursor == 1

ti2 = ti1
    |> update-text-input Key-Delete
    |> update-text-input Key-Backspace
    |> update-text-input Key-Home
    |> update-text-input Key-Backspace
;; Delete removed family emoji; Backspace removed "X"; Home->0; Backspace at 0 is no-op.
ti-delete-bs-ok = ti2.value == "ae\u{0301}b" and ti2.cursor == 0

ti-end = ti2 |> update-text-input Key-End |> update-text-input Key-Delete
ti-end-ok = ti-end.value == "ae\u{0301}b" and ti-end.cursor == 3

ti-err = set-text-input-error (Some "Invalid hostname") ti-end
ti-err-lines = str-lines (render-text-input 24 ti-err)
ti-err-ok =
    count ti-err-lines == 2
    and str-contains "\x1B[31m" (list-get-or 1 "" ti-err-lines)
    and str-contains "Invalid hostname" (list-get-or 1 "" ti-err-lines)
    and is-none (update-text-input (Key-Char "z") ti-err).error

ti-cleared = update-text-input (Key-Ctrl "u") ti-err
ti-ctrl-u-ok = ti-cleared.value == "" and ti-cleared.cursor == 0 and is-none ti-cleared.error

;; Masked passphrase mode must never leak plaintext.
pw = make-text-input "Passphrase" true
    |> update-text-input (Key-Char "s")
    |> update-text-input (Key-Char "e")
    |> update-text-input (Key-Char "c")
    |> update-text-input (Key-Char "r")
    |> update-text-input (Key-Char "e")
    |> update-text-input (Key-Char "t")
pw-rendered = render-text-input 20 pw
pw-narrow = render-text-input 5 pw
ti-masked-ok =
    str-contains "******" pw-rendered
    and not (str-contains "secret" pw-rendered)
    and not (str-contains "s" (str-scrub-ansi pw-rendered))
    and str-display-width pw-rendered <= 20
    and str-display-width pw-narrow <= 5

;; 2. `Multi-Select`: navigation, toggle, disabled refusal, `selected-ids`, ANSI truncation.
ms0 = make-multi-select [
    Multi-Select-Item { id = "ssh", label = "OpenSSH daemon", selected = false, disabled = false },
    Multi-Select-Item { id = "locked", label = "Locked core service", selected = false, disabled = true },
    Multi-Select-Item { id = "fw", label = "NFTables firewall", selected = true, disabled = false },
]
ms1 = ms0
    |> update-multi-select (Key-Char " ")
    |> update-multi-select Key-Down
    |> update-multi-select (Key-Char " ")
    |> update-multi-select Key-End
    |> update-multi-select (Key-Char " ")
    |> update-multi-select Key-Home
    |> update-multi-select Key-Up
ms-lines = render-multi-select 14 ms1
ms-ok =
    selected-ids ms1 == ["ssh"]
    and ms1.cursor == 0
    and count ms-lines == 3
    and all (l -> str-display-width l <= 14) ms-lines
    and str-contains "> [x]" (str-scrub-ansi (list-get-or 0 "" ms-lines))
    and str-contains "[-]" (str-scrub-ansi (list-get-or 1 "" ms-lines))
    and str-contains "[ ]" (str-scrub-ansi (list-get-or 2 "" ms-lines))

;; 3. `Viewport`: height clamping, scroll keys (`j`/`k`/`PgDn`/`PgUp`/`g`/`G`), width bounds.
vp-clamped = make-viewport 0 ["only"]
vp0 = make-viewport 3 ["l0", "l1", "l2", "l3", "l4", "l5", "l6"]
vp-down = vp0 |> update-viewport (Key-Char "j") |> update-viewport Key-Page-Down
vp-end = vp0 |> update-viewport (Key-Char "G") |> update-viewport Key-Page-Down
vp-top = vp-end |> update-viewport (Key-Char "g") |> update-viewport Key-Up
vp-rendered = render-viewport 8 vp-end
vp-short = render-viewport 6 (make-viewport 3 ["hi"])
vp-ok =
    vp-clamped.height == 1
    and vp-down.offset == 4
    and vp-end.offset == 4
    and vp-top.offset == 0
    and count vp-rendered == 3
    and all (l -> str-display-width l == 8) vp-rendered
    and str-trim (list-get-or 0 "" vp-rendered) == "l4"
    and str-trim (list-get-or 2 "" vp-rendered) == "l6"
    and count vp-short == 3
    and all (l -> str-display-width l == 6) vp-short

;; 4. `Confirm`: `y`/`n` mode and exact typed-phrase mode with boxed rendering.
c-yn = make-confirm "Apply firewall changes?" None
c-yn-yes = update-confirm (Key-Char "y") c-yn
c-yn-no = update-confirm (Key-Char "n") c-yn-yes
c-yn-box = str-lines (render-confirm 32 c-yn-yes)
confirm-yn-ok =
    not (is-confirmed c-yn)
    and is-confirmed c-yn-yes
    and not (is-confirmed c-yn-no)
    and all (l -> str-display-width l == 32) c-yn-box

c-ph0 = make-confirm "Wipe partition /dev/nvme0n1" (Some "ERASE")
c-ph-bad = c-ph0
    |> update-confirm (Key-Char "E")
    |> update-confirm (Key-Char "R")
    |> update-confirm Key-Enter
c-ph-good = c-ph-bad
    |> update-confirm (Key-Char "A")
    |> update-confirm (Key-Char "S")
    |> update-confirm (Key-Char "E")
    |> update-confirm Key-Enter
c-ph-box = str-lines (render-confirm 40 c-ph-bad)
confirm-phrase-ok =
    not (is-confirmed c-ph-bad)
    and is-some c-ph-bad.input.error
    and is-confirmed c-ph-good
    and is-none c-ph-good.input.error
    and all (l -> str-display-width l == 40) c-ph-box

;; 5. Layout: `wrap-text`, `vstack`, and 80-column `hstack` on Linux VT dimensions.
wrapped = wrap-text 10 "hello world from kikko"
wrapped-long = wrap-text 4 "abcdefghij"
wrapped-cjk-narrow = wrap-text 1 "漢a"
wrapped-paras = wrap-text 12 "a\n\nb\tc"
stacked = vstack [["top1", "top2"], [], ["bot1"]]
cols-80 = hstack 2 [
    (38, ["left-1", "漢字 wide cell that overflows thirty-eight columns cleanly"]),
    (40, ["right-1", "right-2", "right-3"]),
]
layout-ok =
    wrapped == ["hello", "world from", "kikko"]
    and wrapped-long == ["abcd", "efgh", "ij"]
    and wrapped-cjk-narrow == ["漢", "a"]
    and wrapped-paras == ["a", "", "b c"]
    and stacked == ["top1", "top2", "bot1"]
    and count cols-80 == 3
    and all (l -> str-display-width l == 80) cols-80

;; 6. Odd-width CJK truncation alignment across `pad-right`, `pad-left`,
;;    `hstack`, `render-viewport`, `draw-box`, and `render-table`.
cjk-hstack = hstack 2 [(5, ["漢字漢", "hello"]), (4, ["col2", "col2"])]
cjk-vp = render-viewport 5 (make-viewport 2 ["漢字漢", "hello"])
cjk-box = str-lines (draw-box 7 "" ["漢字漢", "hello"])
cjk-tbl = render-table ["A", "B"] [5, 4] [["漢字漢", "col2"], ["hello", "col2"]]
odd-cjk-align-ok =
    pad-right 5 "漢字漢" == "漢字 "
    and pad-left 5 "漢字漢" == " 漢字"
    and str-display-width (pad-right 5 "漢字漢") == 5
    and str-display-width (pad-left 5 "漢字漢") == 5
    and cjk-hstack == ["漢字   col2", "hello  col2"]
    and all (l -> str-display-width l == 11) cjk-hstack
    and cjk-vp == ["漢字 ", "hello"]
    and all (l -> str-display-width l == 5) cjk-vp
    and all (l -> str-display-width l == 7) cjk-box
    and all (l -> str-display-width l == 12) cjk-tbl

[
    ti-placeholder-ok,
    ti-grapheme-insert-ok,
    ti-comb-ok,
    ti-delete-bs-ok,
    ti-end-ok,
    ti-err-ok,
    ti-ctrl-u-ok,
    ti-masked-ok,
    ms-ok,
    vp-ok,
    confirm-yn-ok,
    confirm-phrase-ok,
    layout-ok,
    odd-cjk-align-ok,
]
"#,
        )
        .expect("pure std.term widgets and layout helpers must pass");
    assert_eq!(checks, vec![true; 14]);

    // Verify lazy std.term auto-loading via the new nominal type labels alone (without mentioning `std.term`).
    let auto_loaded: bool = host
        .eval_str_as(
            r#"
ti = Text-Input { value = "ok", cursor = 2, placeholder = "", masked = false, error = None }
vp = Viewport { lines = ["a"], offset = 0, height = 1 }
ms = Multi-Select { items = [Multi-Select-Item { id = "1", label = "one", selected = true, disabled = false }], cursor = 0 }
cf = Confirm { prompt = "p", phrase = None, input = ti, confirmed = true }
step = No-Redraw 1
match step do
    | No-Redraw n -> n == 1 and vp.height == 1 and count ms.items == 1 and cf.confirmed
    | Redraw _ | Quit _ -> false
end
"#,
        )
        .expect("new std.term nominal labels must auto-load std.term lazily");
    assert!(auto_loaded);
}

#[test]
fn wave12d_p3_wg7_prelude_fmt_and_cli_stdlib_pack() {
    let mut host = Host::sandbox(2_000_000);
    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.fmt.{ str-pad-left-with, str-pad-right-with, int-to-hex-padded, str-escape-sh }
use std.cli.{ default-cmd, opt-spec, parse-args, get-int-opt, get-enum-opt, get-key-val-opts }

;; 1. Prelude collection pack (effect-polymorphic, tail-recursive, short-circuiting).
(fe-res, fe-sum) = run-state 0 (-> for-each (x -> modify-state (s -> s + x)) [10, 20, 30])
for-each-ok = fe-res == () and fe-sum == 60

(fi-res, fi-visited) = run-state 0 (-> find-index (x -> do
    modify-state inc
    x > 15
end) [5, 10, 20, 30])
find-index-ok =
    fi-res == Some 2
    and fi-visited == 3
    and find-index (x -> x > 99) [1, 2, 3] == None
    and find-index (_ -> true) [] == None

tw-dw-ok =
    take-while (n -> n < 4) [1, 2, 3, 4, 2, 1] == [1, 2, 3]
    and drop-while (n -> n < 4) [1, 2, 3, 4, 2, 1] == [4, 2, 1]
    and take-while (_ -> true) [] == []
    and drop-while (_ -> true) [1, 2] == []

split-by-ok =
    split-by is-even [1, 2, 3, 4, 5, 6] == ([2, 4, 6], [1, 3, 5])
    and split-by (_ -> true) [] == ([], [])

(tr-ok-val, tr-ok-steps) = run-state 0 (-> try-reduce (acc x -> do
    modify-state inc
    Ok (acc + x)
end) 0 [1, 2, 3, 4])
(tr-err-val, tr-err-steps) = run-state 0 (-> try-reduce (acc x -> do
    modify-state inc
    if x < 0 do Err "neg" else Ok (acc + x) end
end) 0 [1, 2, -5, 99, 100])
try-reduce-ok =
    tr-ok-val == Ok 10
    and tr-ok-steps == 4
    and tr-err-val == Err "neg"
    and tr-err-steps == 3

sort-str-ok =
    list-sort-str ["delta", "alpha", "charlie", "bravo"] == ["alpha", "bravo", "charlie", "delta"]
    and list-sort-str [] == []

;; 2. `std.fmt` additions: padding, signed zero-padded hex, POSIX shell escaping.
pad-ok =
    str-pad-left-with 5 "0" "42" == "00042"
    and str-pad-right-with 6 "." "hi" == "hi...."
    and str-pad-left-with 7 "--" "hi" == "----hi"
    and str-pad-left-with 5 "" "hi" == "hi"
    and str-pad-right-with 5 "\x1B[31m" "hi" == "hi"
    and str-pad-left-with 2 "0" "hello" == "hello"
    and str-pad-right-with (-1) "0" "hi" == "hi"

hex-ok =
    int-to-hex-padded 4 255 == "00ff"
    and int-to-hex-padded 4 0 == "0000"
    and int-to-hex-padded 4 (-1) == "-0001"
    and int-to-hex-padded 2 4096 == "1000"
    and int-to-hex-padded 16 (-9223372036854775807 - 1) == "-8000000000000000"

sh-ok =
    str-escape-sh "" == "''"
    and str-escape-sh "hello world" == "'hello world'"
    and str-escape-sh "it's" == "'it'\\''s'"
    and str-escape-sh "$(rm -rf /)" == "'$(rm -rf /)'"

;; 3. `std.cli` typed extractors: `get-int-opt`, `get-enum-opt`, `get-key-val-opts`.
base-cmd = default-cmd "ctl" "Control CLI"
spec = match base-cmd do
    | Cmd-Spec info -> Cmd-Spec (Cmd-Info {
        ..info,
        opts = [
            opt-spec "port" (Some "p") "PORT" "Port number",
            opt-spec "mode" (Some "m") "MODE" "Run mode",
            Opt-Spec {
                ..opt-spec "env" (Some "e") "KEY=VAL" "Environment pair",
                multiple = true,
            },
        ],
    })
end

parsed-ok = match parse-args spec ["--port", "8443", "--mode", "prod", "-e", "A=1", "-e", "B=x=y", "-e", "EMPTY="] do
    | Cli-Ok p ->
        get-int-opt "port" p == Ok (Some 8443)
        and get-int-opt "missing" p == Ok None
        and get-enum-opt "mode" ["dev", "prod"] p == Ok (Some "prod")
        and get-enum-opt "missing" ["dev", "prod"] p == Ok None
        and get-key-val-opts "env" p == Ok [("A", "1"), ("B", "x=y"), ("EMPTY", "")]
        and get-key-val-opts "missing" p == Ok []
    | _ -> false
end

parsed-errs = match parse-args spec ["--port", "abc", "--mode", "staging", "-e", "NOEQ"] do
    | Cli-Ok p ->
        is-err (get-int-opt "port" p)
        and is-err (get-enum-opt "mode" ["dev", "prod"] p)
        and is-err (get-key-val-opts "env" p)
    | _ -> false
end

parsed-empty-key = match parse-args spec ["-e", "=val"] do
    | Cli-Ok p -> is-err (get-key-val-opts "env" p)
    | _ -> false
end

[
    for-each-ok,
    find-index-ok,
    tw-dw-ok,
    split-by-ok,
    try-reduce-ok,
    sort-str-ok,
    pad-ok,
    hex-ok,
    sh-ok,
    parsed-ok,
    parsed-errs,
    parsed-empty-key,
]
"#,
        )
        .expect("White-Glove #7 prelude/fmt/cli stdlib pack must pass");
    assert_eq!(checks, vec![true; 12]);
}

#[test]
fn wave12d_p3_retired_aliases_rejected_and_keepers_intact() {
    // 1. All 4 retired duplicate aliases must fail to resolve cleanly.
    for retired in [
        "reverse [1, 2, 3]",
        "dissoc :a { :a 1 }",
        "set-inter #{1, 2} #{2, 3}",
        "use std.map.{ map-get-in }\nmap-get-in [:a] { :a 1 }",
        "use std.map.{ map-assoc-in }\nmap-assoc-in [:a] 2 { :a 1 }",
        "use std.map.{ map-update-in }\nmap-update-in [:a] 0 inc { :a 1 }",
        "std.map.map-get-in [:a] { :a 1 }",
        "std.map.map-assoc-in [:a] 2 { :a 1 }",
        "std.map.map-update-in [:a] 0 inc { :a 1 }",
    ] {
        assert!(
            compile_with_prelude_checked(Source::source(retired)).is_err(),
            "retired duplicate alias must be rejected: `{}`",
            retired
        );
    }

    // 2. Keepers (`count`, `str-at`, `str-to-bytes`, `dissoc-keys`) and canonical
    //    replacements (`list-reverse`, `map-dissoc`, `set-intersect`, `std.map.{get-in, assoc-in, update-in}`,
    //    `str-reverse`) must all work cleanly.
    let mut host = Host::sandbox(1_000_000);
    let ok: bool = host
        .eval_str_as(
            r#"
use std.map.{ get-in, assoc-in, update-in }

m = { :a { :b 1 } } |> assoc-in [:a, :c] 2 |> update-in [:a, :b] 0 inc
count [1, 2, 3] == 3
and str-at 1 "aé" == Some "é"
and bytes-len (str-to-bytes "hi") == 2
and list-reverse [1, 2, 3] == [3, 2, 1]
and str-reverse "e\u{0301}a" == "ae\u{0301}"
and map-dissoc :a { :a 1, :b 2 } == { :b 2 }
and dissoc-keys [:a, :b] { :a 1, :b 2, :c 3 } == { :c 3 }
and set-intersect #{1, 2, 3} #{2, 3, 4} == #{2, 3}
and get-in [:a, :b] m == Some 2
and get-in [:a, :c] m == Some 2
"#,
        )
        .expect("keepers and canonical replacements must pass");
    assert!(ok);

    // 3. Zero stale `;; TODO:` alias markers remain in `prelude.kk` or `std-map.kk`.
    assert!(
        !kikkoscript::PRELUDE_SOURCE.contains("TODO:"),
        "prelude.kk must not contain stale TODO comments"
    );
    assert!(
        !kikkoscript::STD_MAP_SOURCE.contains("TODO:"),
        "std-map.kk must not contain stale TODO comments"
    );
}
