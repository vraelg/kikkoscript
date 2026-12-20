;;;; KikkoScript Comparator Combinators & Value-Level Functor (`std.ord`).
;;;;
;;;; Import with `use std.ord.{..}` or `use std.ord.{ compare-int, compare-str, compare-by, then-ord, reverse-ord, make-ops, sort-by }`.
;;;; Composable total-order comparators (`a -> a -> Int`, returning `-1`, `0`, `1`)
;;;; and the value-level `make-ops` functor taking any `{ compare :: a -> a -> Int can e | r }`
;;;; record or `mod` and producing `{ compare, lt, le, gt, ge, eq, min, max, clamp, sort, is-sorted, min-in, max-in }`.

;;; Comparator specification record accepted by `make-ops`.
record Ord-Spec c = {
    compare :: c,
}

std = mod do
    @pub { ord }
    ord = mod do
        @pub {
            compare-num, compare-int, compare-float, compare-rat, compare-bool,
            compare-str, compare-str-nfc, compare-keyword,
            compare-by, reverse-ord, then-ord, sort-with, sort-by,
            make-ops, int-ops, str-ops, nfc-ops, keyword-ops,
        }

        ;; --- Primitive Comparators -------------------------------------------

        ;;; Polymorphic numeric comparator across `Int`, `Float`, and `Rat` with
        ;;; IEEE-safe `NaN` total ordering (`NaN == NaN` and `NaN > +Inf`).
        compare-num = a b -> do
            a-nan = not (a <= a)
            b-nan = not (b <= b)
            if a-nan and b-nan then 0
            else if a-nan then 1
            else if b-nan then -1
            else if a < b then -1
            else if a > b then 1
            else 0
        end

        ;;; Total ordering comparator on `Int` values (`-1`, `0`, or `1`).
        compare-int :: Int -> Int -> Int
        compare-int = a b -> if a < b then -1 else if a > b then 1 else 0

        ;;; IEEE-safe total ordering comparator on `Float` (`NaN == NaN`, `NaN > +Inf`).
        compare-float :: Float -> Float -> Int
        compare-float = a b -> do
            a-nan = not (a <= a)
            b-nan = not (b <= b)
            if a-nan and b-nan then 0
            else if a-nan then 1
            else if b-nan then -1
            else if a < b then -1
            else if a > b then 1
            else 0
        end

        ;;; Total ordering comparator on exact `Rat` rationals.
        compare-rat :: Rat -> Rat -> Int
        compare-rat = a b -> if a < b then -1 else if a > b then 1 else 0

        ;;; Total ordering comparator on `Bool` (`false < true`).
        compare-bool :: Bool -> Bool -> Int
        compare-bool = a b -> match (a, b) do
            | (false, true) -> -1
            | (true, false) -> 1
            | _ -> 0
        end

        ;;; Lexicographic UTF-8 comparator on `String`.
        compare-str :: String -> String -> Int
        compare-str = a b -> str-compare a b

        ;;; Unicode 17.0 canonical (NFC) lexicographic comparator on `String`.
        compare-str-nfc :: String -> String -> Int
        compare-str-nfc = a b -> str-canon-cmp a b

        ;;; Lexicographic comparator on interned `Keyword` values.
        compare-keyword :: Keyword -> Keyword -> Int
        compare-keyword = a b -> str-compare (to-string a) (to-string b)

        ; --- Comparator Combinators ------------------------------------------

        ;;; Derives a comparator by projecting a key (works directly with `.field`
        ;;; sections, e.g. `compare-by .port compare-int`).
        compare-by = key-fn cmp -> a b -> cmp (key-fn a) (key-fn b)

        ;;; Inverts any comparator into descending order.
        reverse-ord = cmp -> a b -> cmp b a

        ;;; Chains a secondary tie-breaker comparator in data-last pipeline order:
        ;;; `compare-by .host compare-str |> then-ord (compare-by .port compare-int)`.
        then-ord = secondary primary -> a b -> do
            r = primary a b
            if r == 0 then secondary a b else r
        end

        ;;; Stable O(N log N) merge sort parameterized by a 3-way comparator.
        sort-with = cmp coll -> list-sort-by (a b -> cmp a b <= 0) coll

        ;;; Stable O(N log N) sort by projected key and comparator.
        sort-by = key-fn cmp coll -> sort-with (compare-by key-fn cmp) coll

        ; --- Value-Level Functor (`make-ops`) --------------------------------

        ;;; Accepts any `{ compare :: a -> a -> Int can e | r }` (an `Ord-Spec` record
        ;;; or a user `mod do @pub { compare }; compare = ... end`) and returns a first-class `mod` of
        ;;; ordering operations, propagating any `can e` effect automatically.
        make-ops = spec -> mod do
            @pub {
                compare, lt, le, gt, ge, eq,
                min, max, clamp, sort, is-sorted, min-in, max-in,
            }

            compare = spec.compare

            lt = a b -> spec.compare a b < 0

            le = a b -> spec.compare a b <= 0

            gt = a b -> spec.compare a b > 0

            ge = a b -> spec.compare a b >= 0

            eq = a b -> spec.compare a b == 0

            min = a b -> if spec.compare a b <= 0 then a else b

            max = a b -> if spec.compare a b >= 0 then a else b

            clamp = lo hi x ->
                if spec.compare x lo < 0 then
                lo
            else if spec.compare x hi > 0 then
                hi
            else
                x

            sort = coll -> list-sort-by (a b -> spec.compare a b <= 0) coll

            is-sorted = coll -> match coll do
                | [] -> true
                | [first-item, ..rest-items] -> do
                    go = (prev, remaining) -> match remaining do
                        | [] -> true
                        | [next-item, ..tail] -> if spec.compare prev next-item <= 0 then
                            go (next-item, tail)
                        else
                            false
                    end
                    go (first-item, rest-items)
                end
            end

            min-in = coll -> match coll do
                | [] -> None
                | [first-item, ..rest-items] -> Some (reduce (
                    best item -> if spec.compare item best < 0 then item else best
                ) first-item rest-items)
            end

            max-in = coll -> match coll do
                | [] -> None
                | [first-item, ..rest-items] -> Some (reduce (
                    best item -> if spec.compare item best > 0 then item else best
                ) first-item rest-items)
            end
        end

        ;;; Pre-instantiated standard `Int` ordering operations module.
        int-ops = make-ops (Ord-Spec { compare = compare-int })
        ;;; Pre-instantiated standard `String` ordering operations module.
        str-ops = make-ops (Ord-Spec { compare = compare-str })
        ;;; Pre-instantiated canonical NFC `String` ordering operations module.
        nfc-ops = make-ops (Ord-Spec { compare = compare-str-nfc })
        ;;; Pre-instantiated standard `Keyword` ordering operations module.
        keyword-ops = make-ops (Ord-Spec { compare = compare-keyword })
    end
end
