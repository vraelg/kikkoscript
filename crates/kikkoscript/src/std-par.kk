;;;; Optional host-backed data-parallelism module (`std.par`).
;;;;
;;;; Sealed by default in `Host::sandbox` and `Host::new`; Rust hosts opt in via
;;;; `Host::with_par()` (and optionally cap OS threads with
;;;; `Host::with_max_parallel_threads(n)`). Scripts can also intercept `Par-Map`
;;;; locally with `on-effect` for deterministic single-threaded testing.
effect Par-Map

std = module do
    @pub { par }
    par = module do
        @pub { Par-Map, p-map as map, p-filter as filter, p-flat-map as flat-map }

        ;;; Applies a strictly pure function `f` to every element of `xs` across
        ;;; the host's bounded parallel worker pool, preserving exact input order.
        ;;; Annotated arrows are pure by default, so `(a -> b)` statically
        ;;; rejects effectful callbacks before execution.
        p-map :: (a -> b) -> List[a] -> List[b] can Par-Map
        p-map = f xs -> Par-Map (f, xs)

        ;;; Evaluates pure predicate `pred` across `xs` in parallel and returns
        ;;; matching elements in exact input order.
        p-filter :: (a -> Bool) -> List[a] -> List[a] can Par-Map
        p-filter = pred xs -> do
            flags = Par-Map (pred, xs)
            zip xs flags |> filter .1 |> map .0
        end

        ;;; Applies pure `f` across `xs` in parallel and flattens the resulting
        ;;; lists in exact input order.
        p-flat-map :: (a -> List[b]) -> List[a] -> List[b] can Par-Map
        p-flat-map = f xs -> concat (Par-Map (f, xs))
    end
end
