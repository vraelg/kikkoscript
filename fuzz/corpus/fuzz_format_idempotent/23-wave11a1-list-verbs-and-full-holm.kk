;;;; Wave 11a.1 curated fuzz seed: O(1) list verbs and Full-Holm idioms.

use std.json.{ parse-exact, get-in, as-string, as-int }

type Key =
    | Key-Down
    | Key-Char String
    | Key-Esc

type Ev =
    | Ev-Key Key
    | Ev-Eof

ev-dir = ev -> match ev do
    | Ev-Key (Key-Down | Key-Char "j") -> :down
    | Ev-Key (Key-Char "q" | Key-Esc)
    | Ev-Eof -> :quit
    | _ -> :stay
end

last-ok = list-last [10, 20, 30] |> option-or 0
last-empty = list-last [] |> option-or (-1)
get-ok = list-get-or 1 0 [10, 20, 30]
get-oob = list-get-or 9 (-2) [10, 20, 30]
get-neg = list-get-or (-1) (-3) [10, 20, 30]

slice-mid = list-slice 1 4 [10, 20, 30, 40, 50]
slice-neg = list-slice (-2) 99 [10, 20, 30]
slice-inv = list-slice 4 2 [10, 20, 30]
slice-chain = [10, 20, 30, 40, 50, 60] |> list-slice 1 5 |> list-slice 1 3

fbip-set = list-set 1 99 [1, 2, 3]
shared = [4, 5, 6]
cow-set = list-set 0 40 shared
oob-set = (list-set 9 0 shared, list-set (-1) 0 shared)

upd-ok = list-update 1 (n -> n * 10) [2, 3, 4]
upd-oob = list-update 8 (n -> n + 1) [2, 3, 4]
chain-ok = list-set 0 10 [1, 2, 3]
    |?> list-update 2 (n -> n + 5)
    |?> list-last
    |> option-or 0

pairs = [((1, "a"), 10), ((2, "b"), 20)]
proj = (pairs |> map .0 |> map .0, pairs |> map .0.1, pairs |> map .1)

raw-json = '{"hosts":[{"name":"alpha","port":8080},{"name":"beta","port":9090}]}'
doc-opt = match parse-exact raw-json do
    | Ok j -> Some j
    | Err _ -> None
end
port0 = doc-opt |?> get-in ["hosts", 0, "port"] |?> as-int |> option-or (-1)
name1 = doc-opt |?> get-in ["hosts", 1, "name"] |?> as-string |> option-or ""
bad-seg = doc-opt |?> get-in ["hosts", "port"] |> is-none

(
    (last-ok, last-empty, get-ok, get-oob, get-neg),
    (slice-mid, slice-neg, slice-inv, slice-chain),
    (fbip-set, shared, cow-set, oob-set),
    (upd-ok, upd-oob, chain-ok),
    (proj, ev-dir (Ev-Key (Key-Char "j")), ev-dir Ev-Eof),
    (port0, name1, bad-seg),
)
