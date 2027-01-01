;;;; KikkoScript Comparator Combinators & Value-Level Functor (`std.ord`).
;;;;
;;;; Import with `use std.ord.{..}` or `use std.ord.{ compare-int, compare-str, compare-by, then-compare, reverse, make-ops, sort-by }`.
;;;; Composable total-order comparators (`a -> a -> Ordering`, returning `LT`, `EQ`, `GT`)
;;;; and the value-level `make-ops` functor taking any `{ compare :: a -> a -> Ordering can e, .. }`
;;;; record or `module` and producing `{ compare, lt, le, gt, ge, eq, min, max, clamp, sort, is-sorted, min-in, max-in }`.

;;; Comparator specification record accepted by `make-ops`.
record Ord-Spec[c] = {
    compare :: c,
}

std = module do
    @pub { ord }
    ord = module do
        @pub {
            compare-num, compare-int, compare-float, compare-rat, compare-bool,
            compare-str, compare-str-nfc, compare-keyword,
            compare-by, reverse, then-compare, sort-with, sort-by,
            make-ops, int-ops, str-ops, nfc-ops, keyword-ops,
        }

        ;; --- Primitive Comparators -------------------------------------------

        ;;; Polymorphic numeric comparator across `Int`, `Float`, and `Rat` with
        ;;; total ordering (`NaN == NaN`, `NaN > +Inf`, `-0.0 == 0.0`).
        compare-num = a b -> if a < b do LT else if a > b do GT else EQ end

        ;;; Total ordering comparator on `Int` values (`LT`, `EQ`, or `GT`).
        compare-int :: Int -> Int -> Ordering
        compare-int = a b -> if a < b do LT else if a > b do GT else EQ end

        ;;; Total ordering comparator on `Float` (`NaN == NaN`, `NaN > +Inf`, `-0.0 == 0.0`).
        compare-float :: Float -> Float -> Ordering
        compare-float = a b -> if a < b do LT else if a > b do GT else EQ end

        ;;; Total ordering comparator on exact `Rat` rationals.
        compare-rat :: Rat -> Rat -> Ordering
        compare-rat = a b -> if a < b do LT else if a > b do GT else EQ end

        ;;; Total ordering comparator on `Bool` (`false < true`).
        compare-bool :: Bool -> Bool -> Ordering
        compare-bool = a b -> match (a, b) do
            | (false, true) -> LT
            | (true, false) -> GT
            | _ -> EQ
        end

        ;;; Lexicographic UTF-8 comparator on `String`.
        compare-str :: String -> String -> Ordering
        compare-str = a b -> do
            c = str-compare a b
            if c < 0 do LT else if c > 0 do GT else EQ end
        end

        ;;; Unicode 17.0 canonical (NFC) lexicographic comparator on `String`.
        compare-str-nfc :: String -> String -> Ordering
        compare-str-nfc = a b -> do
            c = str-canon-cmp a b
            if c < 0 do LT else if c > 0 do GT else EQ end
        end

        ;;; Lexicographic comparator on interned `Keyword` values.
        compare-keyword :: Keyword -> Keyword -> Ordering
        compare-keyword = a b -> do
            c = str-compare (to-string a) (to-string b)
            if c < 0 do LT else if c > 0 do GT else EQ end
        end

        ;; --- Comparator Combinators ------------------------------------------

        ;;; Derives a comparator by projecting a key (works directly with `.field`
        ;;; sections, e.g. `compare-by .port compare-int`).
        compare-by = key-fn cmp -> a b -> cmp (key-fn a) (key-fn b)

        ;;; Inverts any comparator into descending order.
        reverse = cmp -> a b -> cmp b a

        ;;; Chains a secondary tie-breaker comparator in data-last pipeline order:
        ;;; `compare-by .host compare-str |> then-compare (compare-by .port compare-int)`.
        then-compare = secondary primary -> a b -> match primary a b do
            | EQ -> secondary a b
            | ord -> ord
        end

        ;;; Stable O(N log N) merge sort parameterized by a 3-way `Ordering` comparator.
        sort-with = cmp coll ->
            list-sort-by (a b -> match cmp a b do | GT -> false | _ -> true end) coll

        ;;; Stable O(N log N) sort by projected key and comparator.
        sort-by = key-fn cmp coll -> sort-with (compare-by key-fn cmp) coll

        ;; --- Value-Level Functor (`make-ops`) --------------------------------

        ;;; Accepts any `{ compare :: a -> a -> Ordering can e, .. }` (an `Ord-Spec` record
        ;;; or a user `module do @pub { compare }; compare = ... end`) and returns a first-class `module` of
        ;;; ordering operations, propagating any `can e` effect automatically.
        make-ops = spec -> module do
            @pub {
                compare, lt, le, gt, ge, eq,
                min, max, clamp, sort, is-sorted, min-in, max-in,
            }

            compare = spec.compare

            lt = a b -> match spec.compare a b do
                | LT -> true
                | _ -> false
            end

            le = a b -> match spec.compare a b do
                | GT -> false
                | _ -> true
            end

            gt = a b -> match spec.compare a b do
                | GT -> true
                | _ -> false
            end

            ge = a b -> match spec.compare a b do
                | LT -> false
                | _ -> true
            end

            eq = a b -> match spec.compare a b do
                | EQ -> true
                | _ -> false
            end

            min = a b -> match spec.compare a b do
                | GT -> b
                | _ -> a
            end

            max = a b -> match spec.compare a b do
                | LT -> b
                | _ -> a
            end

            clamp = lo hi x -> match spec.compare x lo do
                | LT -> lo
                | _ -> match spec.compare x hi do
                    | GT -> hi
                    | _ -> x
                end
            end

            sort = coll ->
                list-sort-by (a b -> match spec.compare a b do | GT -> false | _ -> true end) coll

            is-sorted = coll -> match coll do
                | [] -> true
                | [first-item, ..rest-items] -> do
                    scan = prev remaining -> match remaining do
                        | [] -> true
                        | [next-item, ..tail] -> match spec.compare prev next-item do
                            | GT -> false
                            | _ -> scan next-item tail
                        end
                    end
                    scan first-item rest-items
                end
            end

            min-in = coll -> match coll do
                | [] -> None
                | [first-item, ..rest-items] -> Some (reduce (
                    best item -> match spec.compare item best do | LT -> item | _ -> best end
                ) first-item rest-items)
            end

            max-in = coll -> match coll do
                | [] -> None
                | [first-item, ..rest-items] -> Some (reduce (
                    best item -> match spec.compare item best do | GT -> item | _ -> best end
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
