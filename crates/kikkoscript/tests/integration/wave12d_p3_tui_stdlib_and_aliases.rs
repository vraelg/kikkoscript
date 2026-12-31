//! Wave 12D Pass 3 & Wave 12E Pass 1 integration tests covering:
//! - White-Glove #1: `std.term` flicker-free `run-app-dirty` (with terminal row
//!   clipping and `Ev-Resize` tracking), `with-suspended-tui`, layout helpers
//!   (`wrap-text`, `vstack`, `hstack`), and pruning of stateful Elm widgets.
//! - White-Glove #7 Stdlib Pack: `prelude.kk` collection helpers (`for-each`,
//!   `find-index`, `take-while`, `drop-while`, `split-by`, `try-reduce`,
//!   polymorphic `Ord[a]` `list-sort`), `std.fmt` (`pad-left-with`,
//!   `pad-right-with`, `int-to-hex-padded`), and `std.cli`
//!   (`get-int-opt`, `get-enum-opt`, `get-key-val-opts`).
//! - Retirement of duplicate aliases and Pass 2 pruned stdlib helpers
//!   (`reverse`, `dissoc`, `set-inter`,
//!   `std.map.{map-get-in, map-assoc-in, map-update-in}`, `list-sort-str`,
//!   `str-pad-*-with`, `std.os.{sha256-sri, dir-sha256-sri}`,
//!   `std.ii.{from-json-str-strict, to-json-projected}`,
//!   `std.fmt.str-escape-sh`) and clearing of the 3 keeper `;; TODO:` comments.

use kikkoscript::{compile_with_prelude_checked, host::Host, Source};

#[test]
fn wave12d_p3_wg1_run_app_dirty_and_with_suspended_tui() {
    let mut host = Host::sandbox(2_000_000);
    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.term.{
    size, with-tui, with-suspended-tui, with-mock-term, run-app-dirty,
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

;; Effectful `view` (querying `size ()`) composes cleanly with `run-app-dirty`.
(eff-res, eff-frames) = with-mock-term (80, 24) [Ev-Eof] (->
    run-app-dirty 10 () (_ -> do
        (cols, rows) = size ()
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

;; 6. `run-app-dirty` terminal row clipping: initial `Term-Size` rows clip oversized
;;    views, `Ev-Resize` dynamically updates clipping height, and `Term-Size` is
;;    queried only ONCE before entering the loop (not per-frame).
tall-view = tag -> "L1-${tag}\nL2-${tag}\nL3-${tag}\nL4-${tag}\nL5-${tag}"
clip-events = [
    Ev-Resize (80, 5),
    Ev-Resize (80, 2),
    Ev-Key (Key-Char "q"),
]
((clip-res, size-queries), clip-frames) = with-mock-term (80, 3) clip-events (-> do
    run-state 0 (-> do
        on-effect k do
            | Term-Size () -> do
                modify-state inc
                k.resume (Term-Size ())
            end
        end
        run-app-dirty 10 0 (n -> tall-view (to-string n)) (n ev -> match ev do
            | Ev-Resize _ -> Redraw (n + 1)
            | Ev-Key (Key-Char "q") -> Quit n
            | _ -> No-Redraw n
        end)
    end)
end)
cf0 = list-get-or 0 "" clip-frames
cf1 = list-get-or 1 "" clip-frames
cf2 = list-get-or 2 "" clip-frames
row-clip-ok =
    clip-res == 2
    and size-queries == 1
    and count clip-frames == 3
    and str-contains "L1-0" cf0
    and str-contains "L3-0" cf0
    and not (str-contains "L4-0" cf0)
    and str-contains "L1-1" cf1
    and str-contains "L5-1" cf1
    and str-contains "L1-2" cf2
    and str-contains "L2-2" cf2
    and not (str-contains "L3-2" cf2)

;; Non-positive row height (`0`) disables clipping safely.
(_, zero-rows-frames) = with-mock-term (80, 0) [Ev-Eof] (->
    run-app-dirty 10 () (_ -> "A\nB\nC") (_ _ -> Quit ())
)
zero-rows-ok = str-contains "A\x1B[K\r\nB\x1B[K\r\nC\x1B[K" (list-get-or 0 "" zero-rows-frames)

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
    row-clip-ok,
    zero-rows-ok,
]
"#,
        )
        .expect("run-app-dirty and with-suspended-tui must pass");
    assert_eq!(checks, vec![true; 11]);
}

#[test]
fn wave12d_p3_wg1_pure_widgets_and_vt_layout() {
    let mut host = Host::sandbox(4_000_000);
    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.term.{
    pad-width-right, pad-width-left, draw-box, render-table,
    wrap-text, vstack, hstack,
}

;; 1. Layout: `wrap-text`, `vstack`, and 80-column `hstack` on Linux VT dimensions.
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

;; 2. Odd-width CJK truncation alignment across `pad-width-right`, `pad-width-left`,
;;    `hstack`, `draw-box`, and `render-table`.
cjk-hstack = hstack 2 [(5, ["漢字漢", "hello"]), (4, ["col2", "col2"])]
cjk-box = str-lines (draw-box 7 "" ["漢字漢", "hello"])
cjk-tbl = render-table ["A", "B"] [5, 4] [["漢字漢", "col2"], ["hello", "col2"]]
odd-cjk-align-ok =
    pad-width-right 5 "漢字漢" == "漢字 "
    and pad-width-left 5 "漢字漢" == " 漢字"
    and str-display-width (pad-width-right 5 "漢字漢") == 5
    and str-display-width (pad-width-left 5 "漢字漢") == 5
    and cjk-hstack == ["漢字   col2", "hello  col2"]
    and all (l -> str-display-width l == 11) cjk-hstack
    and all (l -> str-display-width l == 7) cjk-box
    and all (l -> str-display-width l == 12) cjk-tbl

[
    layout-ok,
    odd-cjk-align-ok,
]
"#,
        )
        .expect("std.term layout helpers and CJK alignment must pass");
    assert_eq!(checks, vec![true; 2]);

    // Verify lazy std.term auto-loading via `Dirty-Step` labels alone (without mentioning `std.term`).
    let auto_loaded: bool = host
        .eval_str_as(
            r#"
step = No-Redraw 1
match step do
    | No-Redraw n -> n == 1
    | Redraw _ | Quit _ -> false
end
"#,
        )
        .expect("Dirty-Step nominal labels must auto-load std.term lazily");
    assert!(auto_loaded);

    // Verify pruned stateful Elm widgets and their helpers are completely absent from `std.term`.
    for pruned in [
        "use std.term.{ make-text-input }\nmake-text-input \"x\" false",
        "use std.term.{ make-multi-select }\nmake-multi-select []",
        "use std.term.{ make-viewport }\nmake-viewport 5 []",
        "use std.term.{ make-confirm }\nmake-confirm \"p\" None",
        "Text-Input { value = \"\", cursor = 0, placeholder = \"\", masked = false, error = None }",
        "Viewport { lines = [], offset = 0, height = 1 }",
        "Multi-Select { items = [], cursor = 0 }",
        "Confirm { prompt = \"\", phrase = None, input = (), confirmed = false }",
    ] {
        assert!(
            compile_with_prelude_checked(Source::source(pruned)).is_err(),
            "pruned std.term widget must be rejected: `{}`",
            pruned
        );
    }
}

#[test]
fn wave12d_p3_wg7_prelude_fmt_and_cli_stdlib_pack() {
    let mut host = Host::sandbox(2_000_000)
        .with_value("nan-val", f64::NAN)
        .with_value("inf-val", f64::INFINITY)
        .with_value("ninf-val", f64::NEG_INFINITY);
    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.fmt.{ pad-left-with, pad-right-with, int-to-hex-padded }
use std.cli.{ cmd-spec, opt-spec, parse-args, get-int-opt, get-enum-opt, get-key-val-opts }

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
    and take-while (_ -> true) ([] :: List[Int]) == []
    and drop-while (_ -> true) [1, 2] == []

split-by-ok =
    split-by is-even [1, 2, 3, 4, 5, 6] == ([2, 4, 6], [1, 3, 5])
    and split-by (_ -> true) ([] :: List[Int]) == ([], [])

(tr-ok-val, tr-ok-steps) = run-state 0 (-> try-reduce (acc x -> do
    modify-state inc
    Ok (acc + x)
end) 0 [1, 2, 3, 4])
(tr-err-val, tr-err-steps) = run-state 0 (-> try-reduce (acc x -> do
    modify-state inc
    if x < 0 do Err "neg" else Ok (acc + x) end
end) 0 [1, 2, -5, 99, 100])
try-reduce-ok =
    (tr-ok-val :: Result[Int, String]) == Ok 10
    and tr-ok-steps == 4
    and tr-err-val == Err "neg"
    and tr-err-steps == 3

;; Polymorphic `Ord[a]` `list-sort` across standard impls and custom `impl Ord`.
record Task-Item = {
    prio :: Int,
    name :: String,
}

impl Ord for Task-Item do
    compare = a b -> match compare a.prio b.prio do
        | EQ -> compare a.name b.name
        | ord -> ord
    end
end

sorted-floats = list-sort [3.0e0, nan-val, ninf-val, 1.0e0, inf-val]
sorted-tasks = list-sort [
    Task-Item { prio = 2, name = "b" },
    Task-Item { prio = 1, name = "z" },
    Task-Item { prio = 1, name = "a" },
]
sort-ord-ok =
    list-sort ["delta", "alpha", "charlie", "bravo"] == ["alpha", "bravo", "charlie", "delta"]
    and list-sort ([] :: List[String]) == []
    and list-sort [3, 1, 4, 1, 5] == [1, 1, 3, 4, 5]
    and list-sort [(), ()] == [(), ()]
    and list-sort [true, false, true, false] == [false, false, true, true]
    and list-sort [rat 3 4, rat 1 2, rat 2 3] == [rat 1 2, rat 2 3, rat 3 4]
    and list-sort [:zeta, :alpha, :beta] == [:alpha, :beta, :zeta]
    and list-sort [Some 3, None, Some 1, None, Some 2] == [None, None, Some 1, Some 2, Some 3]
    and list-sort [(2, "a"), (1, "z"), (1, "a")] == [(1, "a"), (1, "z"), (2, "a")]
    and list-get 0 sorted-floats == Some ninf-val
    and list-get 1 sorted-floats == Some 1.0e0
    and list-get 3 sorted-floats == Some inf-val
    and match list-get 4 sorted-floats do | Some f -> is-nan f | None -> false end
    and compare (-0.0e0) 0.0e0 == EQ
    and map .name sorted-tasks == ["a", "z", "b"]

;; 2. `std.fmt` additions: padding and signed zero-padded hex.
pad-ok =
    pad-left-with 5 "0" "42" == "00042"
    and pad-right-with 6 "." "hi" == "hi...."
    and pad-left-with 7 "--" "hi" == "----hi"
    and pad-left-with 5 "" "hi" == "hi"
    and pad-right-with 5 "\x1B[31m" "hi" == "hi"
    and pad-left-with 2 "0" "hello" == "hello"
    and pad-right-with (-1) "0" "hi" == "hi"

hex-ok =
    int-to-hex-padded 4 255 == "00ff"
    and int-to-hex-padded 4 0 == "0000"
    and int-to-hex-padded 4 (-1) == "-0001"
    and int-to-hex-padded 2 4096 == "1000"
    and int-to-hex-padded 16 (-9223372036854775807 - 1) == "-8000000000000000"

;; 3. `std.cli` typed extractors: `get-int-opt`, `get-enum-opt`, `get-key-val-opts`.
base-cmd = cmd-spec "ctl" "Control CLI"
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
    sort-ord-ok,
    pad-ok,
    hex-ok,
    parsed-ok,
    parsed-errs,
    parsed-empty-key,
]
"#,
        )
        .expect("White-Glove #7 prelude/fmt/cli stdlib pack must pass");
    assert_eq!(checks, vec![true; 11]);
}

#[test]
fn wave12d_p3_retired_aliases_rejected_and_keepers_intact() {
    // 1. All retired duplicate aliases, renamed helpers, and Wave 12E Pass 2
    //    pruned stdlib functions must fail cleanly with an unbound/unexported error.
    for retired in [
        "reverse [1, 2, 3]",
        "dissoc :a { :a 1 }",
        "set-inter #{1, 2} #{2, 3}",
        "list-sort-str [\"b\", \"a\"]",
        "use std.fmt.{ str-pad-left-with }\nstr-pad-left-with 4 \"0\" \"1\"",
        "use std.fmt.{ str-pad-right-with }\nstr-pad-right-with 4 \"0\" \"1\"",
        "std.fmt.str-pad-left-with 4 \"0\" \"1\"",
        "std.fmt.str-pad-right-with 4 \"0\" \"1\"",
        "use std.fmt.{ str-escape-sh }\nstr-escape-sh \"hi\"",
        "std.fmt.str-escape-sh \"hi\"",
        "use std.os.{ sha256-sri }\nsha256-sri (bytes-from-str \"abc\")",
        "std.os.sha256-sri (bytes-from-str \"abc\")",
        "use std.os.{ dir-sha256-sri }\ndir-sha256-sri",
        "std.os.dir-sha256-sri",
        "use std.ii.{ from-json-str-strict }\nfrom-json-str-strict \"1\"",
        "std.ii.from-json-str-strict \"1\"",
        "use std.ii.{ to-json-projected }\nto-json-projected II-Unit",
        "std.ii.to-json-projected II-Unit",
        "use std.map.{ map-get-in }\nmap-get-in [:a] { :a 1 }",
        "use std.map.{ map-assoc-in }\nmap-assoc-in [:a] 2 { :a 1 }",
        "use std.map.{ map-update-in }\nmap-update-in [:a] 0 inc { :a 1 }",
        "std.map.map-get-in [:a] { :a 1 }",
        "std.map.map-assoc-in [:a] 2 { :a 1 }",
        "std.map.map-update-in [:a] 0 inc { :a 1 }",
    ] {
        let err = compile_with_prelude_checked(Source::source(retired))
            .expect_err(&format!("retired/pruned symbol must be rejected: `{}`", retired));
        let rendered = err.to_string();
        assert!(
            rendered.contains("referenced before assignment")
                || rendered.contains("Undefined")
                || rendered.contains("Unknown")
                || rendered.contains("Unbound")
                || rendered.contains("not exported")
                || rendered.contains("does not export")
                || rendered.contains("Missing")
                || rendered.contains("field")
                || rendered.contains("Name"),
            "expected unbound/unexported diagnostic for `{}`, got: {}",
            retired,
            rendered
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
