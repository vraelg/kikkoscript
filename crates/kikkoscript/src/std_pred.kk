;;;; Pure zero-`mut` trait-extensible smartmatch and composable predicate library (`std.pred`).
;;;;
;;;; Import with `use std.pred.{..}` or
;;;; `use std.pred.{ Accepts, accepts, matches, in-range, eq-to, not-eq, one-of, pred-and, pred-or, pred-not, pred-all, pred-any, by }`.
;;;; Lazily loaded when a script references `std.pred` or `Int-Range`.
;;;;
;;;; User-defined nominal records and ADTs can implement `impl Accepts for [My-Pat, My-Val] do ... end`
;;;; to participate directly in `matches pat val`, `xs |> filter (matches pat)`, and `val ~~ pat`.

;;; Inclusive integer range matcher (`lo <= n <= hi`).
record Int-Range = {
    lo :: Int,
    hi :: Int,
}

std = mod do
    @pub { pred }
    pred = mod do
        @pub {
            Accepts, accepts, matches,
            in-range, eq-to, not-eq, one-of,
            pred-and, pred-or, pred-not, pred-all, pred-any,
            by,
        }

        ;;; Open static matching protocol (Passerine/Raku `ACCEPTS` equivalent).
        ;;; Any `impl Accepts for [Pat, Val] [can e]` integrates automatically with
        ;;; `matches pat val` and the infix `val ~~ pat` operator.
        trait Accepts[pat, val] can e = do
            accepts :: pat -> val -> Bool can e
        end

        impl Accepts for [Regex, String] do
            accepts = rx s -> rx s
        end

        impl Accepts for [Set[a], a] do
            accepts = s x -> set-has x s
        end

        impl Accepts for [Map[k, v], k] do
            accepts = m k -> map-has k m
        end

        impl Accepts for [a -> Bool can e, a] can e do
            accepts = p x -> p x
        end

        impl Accepts for [Int-Range, Int] do
            accepts = r n -> n >= r.lo and n <= r.hi
        end

        ;;; Curried data-last matcher (`matches pat val`) for `|>` pipelines,
        ;;; `filter`, `any`, `all`, and `where` contracts.
        matches :: Accepts[pat, val] can e => pat -> val -> Bool can e
        matches = pat val -> accepts pat val

        ;;; Constructs an inclusive integer range matcher (`lo <= n <= hi`).
        in-range :: Int -> Int -> Int-Range
        in-range = lo hi -> Int-Range { lo = lo, hi = hi }

        ;;; Predicate matching values equal to `expected`.
        eq-to = expected val -> val == expected

        ;;; Predicate matching values not equal to `unexpected`.
        not-eq = unexpected val -> val != unexpected

        ;;; Predicate matching values contained in list `allowed`.
        one-of = allowed val -> any (item -> item == val) allowed

        ;;; Short-circuiting logical conjunction of two predicates (`p x and q x`).
        pred-and = p q x -> p x and q x

        ;;; Short-circuiting logical disjunction of two predicates (`p x or q x`).
        pred-or = p q x -> p x or q x

        ;;; Logical negation of a predicate (`not (p x)`).
        pred-not = p x -> not (p x)

        ;;; Returns a predicate satisfied when every predicate in `preds` accepts `x`.
        pred-all = preds x -> all (p -> p x) preds

        ;;; Returns a predicate satisfied when at least one predicate in `preds` accepts `x`.
        pred-any = preds x -> any (p -> p x) preds

        ;;; Projects a value with `proj` (such as `.port`) before testing with `pred`.
        by = proj pred x -> pred (proj x)
    end
end
