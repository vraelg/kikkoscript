;;;; KikkoScript Zero-Allocation Push-Fold Streaming Module (`std.stream`).
;;;;
;;;; Import with `use std.stream.{..}` or `use std.stream.{ collect, to-list, sink-both, then-flow, filtering, mapping, taking }`.
;;;; Pure single-pass push folds (`Continue` / `Reduced`) and composable `Sink`
;;;; records with zero VM opcodes, zero lazy thunks, zero `mut`, and zero
;;;; intermediate list allocations. Works uniformly over lists and
;;;; `std.concurrency` bounded queues.

;;; Push-fold step outcome signaling continuation or early termination.
type Stream-Step[a] =
    | Continue a
    | Reduced a

;;; Composable push-fold consumer record (`init`, `step`, `complete`).
record Sink[i, s, c] = {
    init :: i,
    step :: s,
    complete :: c,
}

std = module do
    @pub { stream }
    stream = module do
        @pub {
            reduced, is-reduced, unreduced, then-flow,
            mapping, filtering, keeping, flat-mapping,
            taking, dropping, taking-while, dropping-while, deduping, chunking,
            to-list, to-set, to-map, to-map-by, to-joined,
            to-sum, to-product, to-count, to-first, to-last, to-any, to-all,
            sink-map, sink-both,
            collect, collect-raw, into-list, into-set, into-map,
            transduce, run, collect-queue,
        }

        ;; --- Step Helpers & Left-to-Right Pipeline Composition ---------------

        ;;; Wraps an accumulator value to signal early termination.
        reduced :: a -> Stream-Step[a]
        reduced = value -> Reduced value

        ;;; Returns `true` when a step signals early termination.
        is-reduced :: Stream-Step[a] -> Bool
        is-reduced = st -> match st do
            | Reduced _ -> true
            | Continue _ -> false
        end

        ;;; Extracts the inner accumulator from either `Continue` or `Reduced`.
        unreduced :: Stream-Step[a] -> a
        unreduced = st -> match st do
            | Continue value | Reduced value -> value
        end

        ;;; Composes two stream transforms in left-to-right data-flow order:
        ;;; `filtering is-even |> then-flow (mapping (n -> n * 10)) |> then-flow (taking 5)`.
        then-flow :: (a -> b can e) -> (b -> c can e) -> a -> c can e
        then-flow = next prev downstream -> prev (next downstream)

        ;; --- Pure Push-Fold Transducers (Zero `mut`, Reusable Across Fibers) -

        ;;; Transforms each surviving element with `f` before forwarding downstream.
        mapping :: (a -> b can e) -> { init :: i, step :: acc -> b -> r can e, complete :: c, .. } -> Sink[i, acc -> a -> r can e, c] can ex
        mapping = f downstream -> Sink {
            init = downstream.init,
            step = acc item -> downstream.step acc (f item),
            complete = downstream.complete,
        }

        ;;; Forwards only elements satisfying `pred`.
        filtering :: (a -> Bool can e) -> { init :: i, step :: acc -> a -> Stream-Step[acc] can e, complete :: c, .. } -> Sink[i, acc -> a -> Stream-Step[acc] can e, c] can ex
        filtering = pred downstream -> Sink {
            init = downstream.init,
            step = acc item -> if pred item do
                downstream.step acc item
            else
                Continue acc
            end,
            complete = downstream.complete,
        }

        ;;; Applies `f :: a -> Option[b]`, forwarding `Some v` values and dropping `None`.
        keeping :: (a -> Option[b] can e) -> { init :: i, step :: acc -> b -> Stream-Step[acc] can e, complete :: c, .. } -> Sink[i, acc -> a -> Stream-Step[acc] can e, c] can ex
        keeping = f downstream -> Sink {
            init = downstream.init,
            step = acc item -> match f item do
                | Some kept -> downstream.step acc kept
                | None -> Continue acc
            end,
            complete = downstream.complete,
        }

        ;;; Expands each element into a list via `f` and forwards each inner item,
        ;;; halting mid-sublist immediately if downstream returns `Reduced`.
        flat-mapping :: (a -> List[b] can e) -> { init :: i, step :: acc -> b -> Stream-Step[acc] can e, complete :: c, .. } -> Sink[i, acc -> a -> Stream-Step[acc] can e, c] can ex
        flat-mapping = f downstream -> Sink {
            init = downstream.init,
            step = acc item -> do
                iter = cur remaining -> match remaining do
                    | [] -> Continue cur
                    | [sub, ..rest] -> match downstream.step cur sub do
                        | Continue next -> iter next rest
                        | Reduced done -> Reduced done
                    end
                end
                iter acc (f item)
            end,
            complete = downstream.complete,
        }

        ;;; Forwards at most `limit` items, signaling `Reduced` on the final item
        ;;; so upstream stops immediately without scanning the remainder.
        taking :: Int -> { init :: () -> acc can ei, step :: acc -> a -> Stream-Step[acc] can es, complete :: acc -> out can ec, .. } -> Sink[() -> (Int, acc) can ei, (Int, acc) -> a -> Stream-Step[(Int, acc)] can es, (Int, acc) -> out can ec] can ex
        taking = limit downstream -> Sink {
            init = -> (limit, downstream.init ()),
            step = (remaining, acc) item -> if remaining <= 0 do
                Reduced (0, acc)
            else
                match downstream.step acc item do
                    | Continue next -> if remaining - 1 <= 0 do
                        Reduced (0, next)
                    else
                        Continue (remaining - 1, next)
                    end
                    | Reduced done -> Reduced (0, done)
                end
            end,
            complete = (_, acc) -> downstream.complete acc,
        }

        ;;; Skips the first `limit` items and forwards all subsequent items.
        dropping :: Int -> { init :: () -> acc can ei, step :: acc -> a -> Stream-Step[acc] can es, complete :: acc -> out can ec, .. } -> Sink[() -> (Int, acc) can ei, (Int, acc) -> a -> Stream-Step[(Int, acc)] can es, (Int, acc) -> out can ec] can ex
        dropping = limit downstream -> Sink {
            init = -> (limit, downstream.init ()),
            step = (remaining, acc) item -> if remaining > 0 do
                Continue (remaining - 1, acc)
            else
                match downstream.step acc item do
                    | Continue next -> Continue (0, next)
                    | Reduced done -> Reduced (0, done)
                end
            end,
            complete = (_, acc) -> downstream.complete acc,
        }

        ;;; Forwards items while `pred item` holds, stopping immediately on the first `false`.
        taking-while :: (a -> Bool can e) -> { init :: i, step :: acc -> a -> Stream-Step[acc] can e, complete :: c, .. } -> Sink[i, acc -> a -> Stream-Step[acc] can e, c] can ex
        taking-while = pred downstream -> Sink {
            init = downstream.init,
            step = acc item -> if pred item do
                downstream.step acc item
            else
                Reduced acc
            end,
            complete = downstream.complete,
        }

        ;;; Drops leading items while `pred item` holds, then forwards all remaining items.
        dropping-while :: (a -> Bool can e) -> { init :: () -> acc can ei, step :: acc -> a -> Stream-Step[acc] can e, complete :: acc -> out can ec, .. } -> Sink[() -> (Bool, acc) can ei, (Bool, acc) -> a -> Stream-Step[(Bool, acc)] can e, (Bool, acc) -> out can ec] can ex
        dropping-while = pred downstream -> Sink {
            init = -> (true, downstream.init ()),
            step = (still-dropping, acc) item -> if still-dropping and pred item do
                Continue (true, acc)
            else
                match downstream.step acc item do
                    | Continue next -> Continue (false, next)
                    | Reduced done -> Reduced (false, done)
                end
            end,
            complete = (_, acc) -> downstream.complete acc,
        }

        ;;; Removes consecutive duplicate items in a single pass.
        deduping :: Eq[a] => { init :: () -> acc can ei, step :: acc -> a -> Stream-Step[acc] can es, complete :: acc -> out can ec, .. } -> Sink[() -> (Option[a], acc) can ei, (Option[a], acc) -> a -> Stream-Step[(Option[a], acc)] can es, (Option[a], acc) -> out can ec] can ex
        deduping = downstream -> Sink {
            init = -> (None, downstream.init ()),
            step = (prev, acc) item -> match prev do
                | Some p if p == item -> Continue (prev, acc)
                | _ -> match downstream.step acc item do
                    | Continue next -> Continue (Some item, next)
                    | Reduced done -> Reduced (Some item, done)
                end
            end,
            complete = (_, acc) -> downstream.complete acc,
        }

        ;;; Groups items into fixed-size `List[a]` batches of `size` (clamped to `>= 1`),
        ;;; flushing any trailing partial batch when the stream completes.
        chunking :: Int -> { init :: () -> acc can ei, step :: acc -> List[a] -> Stream-Step[acc] can e, complete :: acc -> out can e, .. } -> Sink[() -> (List[a], acc) can ei, (List[a], acc) -> a -> Stream-Step[(List[a], acc)] can e, (List[a], acc) -> out can e] can ex
        chunking = size downstream -> do
            cap = if size <= 0 do 1 else size end
            Sink {
                init = -> ([], downstream.init ()),
                step = (buf, acc) item -> do
                    next-buf = [..buf, item]
                    if count next-buf >= cap do
                        match downstream.step acc next-buf do
                            | Continue next -> Continue ([], next)
                            | Reduced done -> Reduced ([], done)
                        end
                    else
                        Continue (next-buf, acc)
                    end
                end,
                complete = (buf, acc) -> if is-empty buf do
                    downstream.complete acc
                else
                    match downstream.step acc buf do
                        | Continue next -> downstream.complete next
                        | Reduced done -> downstream.complete done
                    end
                end,
            }
        end

        ;; --- Composable First-Class `Sink` Records ---------------------------

        ;;; Collects items into a `List[a]` (O(1) amortized append via FBIP).
        to-list :: Sink[() -> List[a] can ei, List[a] -> a -> Stream-Step[List[a]] can es, List[a] -> List[a] can ec]
        to-list = Sink {
            init = -> [],
            step = acc item -> Continue [..acc, item],
            complete = identity,
        }

        ;;; Collects items into a persistent `Set[a]`.
        to-set :: Sink[() -> Set[a] can ei, Set[a] -> a -> Stream-Step[Set[a]] can es, Set[a] -> Set[a] can ec]
        to-set = Sink {
            init = -> set-empty (),
            step = acc item -> Continue (set-conj item acc),
            complete = identity,
        }

        ;;; Collects `(k, v)` pairs into a persistent `Map[k, v]`.
        to-map :: Sink[() -> Map[k, v] can ei, Map[k, v] -> (k, v) -> Stream-Step[Map[k, v]] can es, Map[k, v] -> Map[k, v] can ec]
        to-map = Sink {
            init = -> {},
            step = acc (k, v) -> Continue (map-assoc k v acc),
            complete = identity,
        }

        ;;; Indexes items into a persistent `Map[k, a]` keyed by `key-fn item`.
        to-map-by :: (a -> k can es) -> Sink[() -> Map[k, a] can ei, Map[k, a] -> a -> Stream-Step[Map[k, a]] can es, Map[k, a] -> Map[k, a] can ec]
        to-map-by = key-fn -> Sink {
            init = -> {},
            step = acc item -> Continue (map-assoc (key-fn item) item acc),
            complete = identity,
        }

        ;;; Joins string items with `sep` in a single pass.
        to-joined :: String -> Sink[() -> List[String] can ei, List[String] -> String -> Stream-Step[List[String]] can es, List[String] -> String can ec]
        to-joined = sep -> Sink {
            init = -> [],
            step = acc item -> Continue [..acc, item],
            complete = parts -> str-join sep parts,
        }

        ;;; Sums `Arith` items (`Int`, `Rat`, `Float`, or custom `impl Arith`) in O(1) space.
        to-sum :: Arith[a] => Sink[() -> a can ei, a -> a -> Stream-Step[a] can es, a -> a can ec]
        to-sum = Sink {
            init = -> zero,
            step = acc n -> Continue (add acc n),
            complete = identity,
        }

        ;;; Multiplies `Arith` items (`Int`, `Rat`, `Float`, or custom `impl Arith`) in O(1) space.
        to-product :: Arith[a] => Sink[() -> a can ei, a -> a -> Stream-Step[a] can es, a -> a can ec]
        to-product = Sink {
            init = -> one,
            step = acc n -> Continue (mul acc n),
            complete = identity,
        }

        ;;; Counts surviving items in O(1) space.
        to-count :: Sink[() -> Int can ei, Int -> a -> Stream-Step[Int] can es, Int -> Int can ec]
        to-count = Sink {
            init = -> 0,
            step = acc _ -> Continue (acc + 1),
            complete = identity,
        }

        ;;; Captures the first surviving item as `Option[a]` and stops immediately.
        to-first :: Sink[() -> Option[a] can ei, Option[a] -> a -> Stream-Step[Option[a]] can es, Option[a] -> Option[a] can ec]
        to-first = Sink {
            init = -> None,
            step = _ item -> Reduced (Some item),
            complete = identity,
        }

        ;;; Captures the last surviving item as `Option[a]` in O(1) space.
        to-last :: Sink[() -> Option[a] can ei, Option[a] -> a -> Stream-Step[Option[a]] can es, Option[a] -> Option[a] can ec]
        to-last = Sink {
            init = -> None,
            step = _ item -> Continue (Some item),
            complete = identity,
        }

        ;;; Returns `true` as soon as any surviving item satisfies `pred` (short-circuiting).
        to-any :: (a -> Bool can es) -> Sink[() -> Bool can ei, Bool -> a -> Stream-Step[Bool] can es, Bool -> Bool can ec]
        to-any = pred -> Sink {
            init = -> false,
            step = _ item -> if pred item do Reduced true else Continue false end,
            complete = identity,
        }

        ;;; Returns `false` as soon as any surviving item fails `pred` (short-circuiting).
        to-all :: (a -> Bool can es) -> Sink[() -> Bool can ei, Bool -> a -> Stream-Step[Bool] can es, Bool -> Bool can ec]
        to-all = pred -> Sink {
            init = -> true,
            step = _ item -> if pred item do Continue true else Reduced false end,
            complete = identity,
        }

        ;;; Post-maps the finalized output of a `Sink` (e.g. computing a mean from
        ;;; `sink-both to-sum to-count`).
        sink-map :: (a -> b can e) -> { init :: i, step :: s, complete :: acc -> a can e, .. } -> Sink[i, s, acc -> b can e] can ex
        sink-map = f sink -> Sink {
            init = sink.init,
            step = sink.step,
            complete = acc -> f (sink.complete acc),
        }

        ;;; Runs two `Sink`s in parallel over a single pass, returning `(out-left, out-right)`.
        ;;; If one sink terminates early via `Reduced`, it stops receiving items while the
        ;;; other finishes; once both are `Reduced`, the combined sink terminates immediately.
        sink-both :: { init :: () -> al can ei, step :: al -> a -> Stream-Step[al] can es, complete :: al -> ol can ec, .. } -> { init :: () -> ar can ei, step :: ar -> a -> Stream-Step[ar] can es, complete :: ar -> out-r can ec, .. } -> Sink[() -> (Stream-Step[al], Stream-Step[ar]) can ei, (Stream-Step[al], Stream-Step[ar]) -> a -> Stream-Step[(Stream-Step[al], Stream-Step[ar])] can es, (Stream-Step[al], Stream-Step[ar]) -> (ol, out-r) can ec] can ex
        sink-both = left right -> Sink {
            init = -> (Continue (left.init ()), Continue (right.init ())),
            step = (st-l, st-r) item -> do
                next-l = match st-l do
                    | Continue acc -> left.step acc item
                    | Reduced done -> Reduced done
                end
                next-r = match st-r do
                    | Continue acc -> right.step acc item
                    | Reduced done -> Reduced done
                end
                match (next-l, next-r) do
                    | (Reduced a, Reduced b) -> Reduced (Reduced a, Reduced b)
                    | pair -> Continue pair
                end
            end,
            complete = (st-l, st-r) -> do
                acc-l = match st-l do
                    | Continue a | Reduced a -> a
                end
                acc-r = match st-r do
                    | Continue a | Reduced a -> a
                end
                (left.complete acc-l, right.complete acc-r)
            end,
        }

        ;; --- Stream Drivers (Lists & `std.concurrency` Queues) ---------------

        ;;; Drives a list `coll` through `xform` into `sink` in a single pass with
        ;;; zero intermediate list allocation and early stop on `Reduced`.
        collect :: s -> (s -> { init :: () -> acc can e, step :: acc -> a -> Stream-Step[acc] can e, complete :: acc -> out can e, .. } can e) -> List[a] -> out can e
        collect = sink xform coll -> do
            s = xform sink
            step = acc remaining -> match remaining do
                | [] -> s.complete acc
                | [item, ..rest] -> match s.step acc item do
                    | Continue next -> step next rest
                    | Reduced done -> s.complete done
                end
            end
            step (s.init ()) coll
        end

        ;;; Drives a list directly into `sink` with no intermediate transform.
        collect-raw :: { init :: () -> acc can e, step :: acc -> a -> Stream-Step[acc] can e, complete :: acc -> out can e, .. } -> List[a] -> out can e
        collect-raw = sink coll -> collect sink identity coll

        ;;; Collects a transformed stream into a `List[a]`.
        into-list :: (Sink[() -> List[b] can ei, List[b] -> b -> Stream-Step[List[b]] can es, List[b] -> List[b] can ec] -> { init :: () -> acc can e, step :: acc -> a -> Stream-Step[acc] can e, complete :: acc -> out can e, .. } can e) -> List[a] -> out can e
        into-list = xform coll -> collect to-list xform coll

        ;;; Collects a transformed stream into a persistent `Set[a]`.
        into-set :: (Sink[() -> Set[b] can ei, Set[b] -> b -> Stream-Step[Set[b]] can es, Set[b] -> Set[b] can ec] -> { init :: () -> acc can e, step :: acc -> a -> Stream-Step[acc] can e, complete :: acc -> out can e, .. } can e) -> List[a] -> out can e
        into-set = xform coll -> collect to-set xform coll

        ;;; Collects a transformed stream of `(k, v)` pairs into a `Map[k, v]`.
        into-map :: (Sink[() -> Map[k, v] can ei, Map[k, v] -> (k, v) -> Stream-Step[Map[k, v]] can es, Map[k, v] -> Map[k, v] can ec] -> { init :: () -> acc can e, step :: acc -> a -> Stream-Step[acc] can e, complete :: acc -> out can e, .. } can e) -> List[a] -> out can e
        into-map = xform coll -> collect to-map xform coll

        ;;; Clojure-style reducing entry point using a raw `acc item -> Stream-Step[acc]` step.
        transduce :: (Sink[() -> acc can ei, acc -> b -> Stream-Step[acc] can es, acc -> acc can ec] -> { init :: () -> s-acc can e, step :: s-acc -> a -> Stream-Step[s-acc] can e, complete :: s-acc -> out can e, .. } can e) -> (acc -> b -> Stream-Step[acc] can es) -> acc -> List[a] -> out can e
        transduce = xform step-fn init-val coll ->
            collect (Sink { init = -> init-val, step = step-fn, complete = identity }) xform coll

        ;;; Runs an effectful callback `f` over every surviving item with zero list allocation.
        run :: (Sink[() -> () can ei, () -> b -> Stream-Step[()] can ef, () -> () can ec] -> { init :: () -> acc can e, step :: acc -> a -> Stream-Step[acc] can e, complete :: acc -> out can e, .. } can e) -> (b -> r can ef) -> List[a] -> out can e
        run = xform f coll -> collect (Sink {
            init = -> (),
            step = _ item -> do
                f item
                Continue ()
            end,
            complete = identity,
        }) xform coll

        ;;; Drains any pull source / `std.concurrency` queue (`{ recv :: () -> Option[a] can e, .. }`)
        ;;; through `xform` into `sink` until `None` or early `Reduced`.
        collect-queue :: s -> (s -> { init :: () -> acc can e, step :: acc -> a -> Stream-Step[acc] can e, complete :: acc -> out can e, .. } can e) -> { recv :: () -> Option[a] can e, .. } -> out can e
        collect-queue = sink xform queue -> do
            s = xform sink
            drain = acc -> match queue.recv () do
                | None -> s.complete acc
                | Some item -> match s.step acc item do
                    | Continue next -> drain next
                    | Reduced done -> s.complete done
                end
            end
            drain (s.init ())
        end
    end
end
