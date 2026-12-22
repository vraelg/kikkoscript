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

std = mod do
    @pub { stream }
    stream = mod do
        @pub {
            reduced, is-reduced, unreduced, then-flow,
            mapping, filtering, keeping, flat-mapping,
            taking, dropping, taking-while, dropping-while, dedupe, chunk,
            to-list, to-set, to-map, to-map-by, to-joined,
            to-sum, to-product, to-count, to-first, to-last, to-any, to-all,
            sink-map, sink-both,
            collect, collect-raw, into-list, into-set, into-map,
            transduce, run-stream, collect-queue,
        }

        ;; --- Step Helpers & Left-to-Right Pipeline Composition ---------------

        ;;; Wraps an accumulator value to signal early termination.
        reduced = value -> Reduced value

        ;;; Returns `true` when a step signals early termination.
        is-reduced = st -> match st do
            | Reduced _ -> true
            | Continue _ -> false
        end

        ;;; Extracts the inner accumulator from either `Continue` or `Reduced`.
        unreduced = st -> match st do
            | Continue value -> value
            | Reduced value -> value
        end

        ;;; Composes two stream transforms in left-to-right data-flow order:
        ;;; `filtering is-even |> then-flow (mapping (n -> n * 10)) |> then-flow (taking 5)`.
        then-flow = next prev downstream -> prev (next downstream)

        ; --- Pure Push-Fold Transducers (Zero `mut`, Reusable Across Fibers) -

        ;;; Transforms each surviving element with `f` before forwarding downstream.
        mapping = f downstream -> Sink {
            init = downstream.init,
            step = acc item -> downstream.step acc (f item),
            complete = downstream.complete,
        }

        ;;; Forwards only elements satisfying `pred`.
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
        flat-mapping = f downstream -> Sink {
            init = downstream.init,
            step = acc item -> do
                go = (cur, remaining) -> match remaining do
                    | [] -> Continue cur
                    | [sub, ..rest] -> match downstream.step cur sub do
                        | Continue next -> go (next, rest)
                        | Reduced done -> Reduced done
                    end
                end
                go (acc, f item)
            end,
            complete = downstream.complete,
        }

        ;;; Forwards at most `limit` items, signaling `Reduced` on the final item
        ;;; so upstream stops immediately without scanning the remainder.
        taking = limit downstream -> Sink {
            init = -> (limit, downstream.init ()),
            step = (rem, acc) item -> if rem <= 0 do
                Reduced (0, acc)
            else
                match downstream.step acc item do
                    | Continue next -> if rem - 1 <= 0 do
                        Reduced (0, next)
                    else
                        Continue (rem - 1, next)
                    end
                    | Reduced done -> Reduced (0, done)
                end
            end,
            complete = (_, acc) -> downstream.complete acc,
        }

        ;;; Skips the first `limit` items and forwards all subsequent items.
        dropping = limit downstream -> Sink {
            init = -> (limit, downstream.init ()),
            step = (rem, acc) item -> if rem > 0 do
                Continue (rem - 1, acc)
            else
                match downstream.step acc item do
                    | Continue next -> Continue (0, next)
                    | Reduced done -> Reduced (0, done)
                end
            end,
            complete = (_, acc) -> downstream.complete acc,
        }

        ;;; Forwards items while `pred item` holds, stopping immediately on the first `false`.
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
        dedupe = downstream -> Sink {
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
        chunk = size downstream -> do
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

        ; --- Composable First-Class `Sink` Records ---------------------------

        ;;; Collects items into a list `List[a]` (O(1) amortized append via FBIP).
        to-list = Sink {
            init = -> [],
            step = acc item -> Continue [..acc, item],
            complete = identity,
        }

        ;;; Collects items into a persistent `Set[a]`.
        to-set = Sink {
            init = -> set-empty (),
            step = acc item -> Continue (set-conj item acc),
            complete = identity,
        }

        ;;; Collects `(k, v)` pairs into a persistent `Map[k, v]`.
        to-map = Sink {
            init = -> {},
            step = acc (k, v) -> Continue (map-assoc k v acc),
            complete = identity,
        }

        ;;; Indexes items into a persistent `Map[k, a]` keyed by `key-fn item`.
        to-map-by = key-fn -> Sink {
            init = -> {},
            step = acc item -> Continue (map-assoc (key-fn item) item acc),
            complete = identity,
        }

        ;;; Joins string items with `sep` in a single pass.
        to-joined = sep -> Sink {
            init = -> [],
            step = acc item -> Continue [..acc, item],
            complete = parts -> str-join sep parts,
        }

        ;;; Sums `Arith` items (`Int`, `Rat`, `Float`, or custom `impl Arith`) in O(1) space.
        to-sum = Sink {
            init = -> zero,
            step = acc n -> Continue (add acc n),
            complete = identity,
        }

        ;;; Multiplies `Arith` items (`Int`, `Rat`, `Float`, or custom `impl Arith`) in O(1) space.
        to-product = Sink {
            init = -> one,
            step = acc n -> Continue (mul acc n),
            complete = identity,
        }

        ;;; Counts surviving items in O(1) space.
        to-count = Sink {
            init = -> 0,
            step = acc _ -> Continue (acc + 1),
            complete = identity,
        }

        ;;; Captures the first surviving item as `Option[a]` and stops immediately.
        to-first = Sink {
            init = -> None,
            step = _ item -> Reduced (Some item),
            complete = identity,
        }

        ;;; Captures the last surviving item as `Option[a]` in O(1) space.
        to-last = Sink {
            init = -> None,
            step = _ item -> Continue (Some item),
            complete = identity,
        }

        ;;; Returns `true` as soon as any surviving item satisfies `pred` (short-circuiting).
        to-any = pred -> Sink {
            init = -> false,
            step = _ item -> if pred item do Reduced true else Continue false end,
            complete = identity,
        }

        ;;; Returns `false` as soon as any surviving item fails `pred` (short-circuiting).
        to-all = pred -> Sink {
            init = -> true,
            step = _ item -> if pred item do Continue true else Reduced false end,
            complete = identity,
        }

        ;;; Post-maps the finalized output of a `Sink` (e.g. computing a mean from
        ;;; `sink-both to-sum to-count`).
        sink-map = f sink -> Sink {
            init = sink.init,
            step = sink.step,
            complete = acc -> f (sink.complete acc),
        }

        ;;; Runs two `Sink`s in parallel over a single pass, returning `(out-left, out-right)`.
        ;;; If one sink terminates early via `Reduced`, it stops receiving items while the
        ;;; other finishes; once both are `Reduced`, the combined sink terminates immediately.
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
                    | Continue a -> a
                    | Reduced a -> a
                end
                acc-r = match st-r do
                    | Continue a -> a
                    | Reduced a -> a
                end
                (left.complete acc-l, right.complete acc-r)
            end,
        }

        ; --- Stream Drivers (Lists & `std.concurrency` Queues) ---------------

        ;;; Drives a list `coll` through `xform` into `sink` in a single pass with
        ;;; zero intermediate list allocation and early stop on `Reduced`.
        collect = sink xform coll -> do
            s = xform sink
            go = (acc, remaining) -> match remaining do
                | [] -> s.complete acc
                | [item, ..rest] -> match s.step acc item do
                    | Continue next -> go (next, rest)
                    | Reduced done -> s.complete done
                end
            end
            go (s.init (), coll)
        end

        ;;; Drives a list directly into `sink` with no intermediate transform.
        collect-raw = sink coll -> collect sink identity coll

        ;;; Collects a transformed stream into a `List[a]` list.
        into-list = xform coll -> collect to-list xform coll
        ;;; Collects a transformed stream into a persistent `Set[a]`.
        into-set = xform coll -> collect to-set xform coll
        ;;; Collects a transformed stream of `(k, v)` pairs into a `Map[k, v]`.
        into-map = xform coll -> collect to-map xform coll

        ;;; Clojure-style reducing entry point using a raw `acc item -> Stream-Step[acc]` step.
        transduce = xform step-fn init-val coll ->
            collect (Sink { init = -> init-val, step = step-fn, complete = identity }) xform coll

        ;;; Runs an effectful callback `f` over every surviving item with zero list allocation.
        run-stream = xform f coll -> collect (Sink {
            init = -> (),
            step = _ item -> do
                f item
                Continue ()
            end,
            complete = identity,
        }) xform coll

        ;;; Drains any pull source / `std.concurrency` queue (`{ recv :: () -> Option[a] can e | r }`)
        ;;; through `xform` into `sink` until `None` or early `Reduced`.
        collect-queue = sink xform queue -> do
            s = xform sink
            go = acc -> match queue.recv () do
                | None -> s.complete acc
                | Some item -> match s.step acc item do
                    | Continue next -> go next
                    | Reduced done -> s.complete done
                end
            end
            go (s.init ())
        end
    end
end
