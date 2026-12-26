use std.path.{ normalize }

record Acc-State = { xs :: List[Int], count :: Int, tag :: Int }
record Pt-Pair = { x :: Int, y :: Int }

step-rec = (n, st) -> if n == 0 do
    st
else
    step-rec (n - 1, Acc-State { ..st, xs = st.xs ++ [n], count = st.count + 1 })
end

st-final = step-rec (25, Acc-State { xs = [], count = 0, tag = 7 })

mut cap-xs = []
mut cap-buf = ""
mut cap-map = {}
mut cap-set = #{}
mut cap-rec = Acc-State { xs = [], count = 0, tag = 1 }

push-cap = k -> if k == 0 do
    ()
else
    cap-xs := [..cap-xs, k]
    cap-buf := cap-buf ~ "ab"
    cap-map := map-assoc k k cap-map
    cap-set := set-conj k cap-set
    cap-rec := Acc-State { ..cap-rec, count = cap-rec.count + 1 }
    push-cap (k - 1)
end

snap-xs = cap-xs
push-cap 20

go-pair = (a, b) n -> if n == 0 do a + b else go-pair (a + 1, b + 2) (n - 1) end
go-pt = Pt-Pair { x, y } n -> if n == 0 do x + y else go-pt (Pt-Pair { x = x + 1, y = y + 2 }) (n - 1) end

big-bytes = bytes-from-str (str-repeat 512 "0123456789abcdef")
tiny-slice = bytes-slice 16 32 big-bytes
half-slice = bytes-slice 0 4096 big-bytes
mod-slice = bytes-set 0 65 tiny-slice

oob-recov = handle (nth 99 [10, 20]) with err do
    | raise :std/index-out-of-bounds _ -> err.restart :use-value -1
end

(
    list-get 1 [10, 20, 30],
    list-get 9 [10, 20, 30],
    oob-recov,
    list-len st-final.xs,
    st-final.count,
    (list-len snap-xs, list-len cap-xs, str-byte-len cap-buf, map-count cap-map, set-count cap-set, cap-rec.count),
    (go-pair (0, 0) 20, go-pt (Pt-Pair { x = 0, y = 0 }) 20),
    (bytes-len tiny-slice, bytes-len half-slice, bytes-to-str tiny-slice, bytes-to-str mod-slice, sha256-hex (bytes-slice 0 3 (bytes-from-str "abc"))),
    normalize "/a/b/../c/./d/../../e",
    (str-len "plain-ascii", str-len "a\r\nb", str-is-nfc "plain-ascii"),
)
