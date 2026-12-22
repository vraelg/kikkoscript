;;;; Optional host-backed data-parallelism module (`std.par`).
;;;;
;;;; Sealed by default in `Host::sandbox` and `Host::new`; Rust hosts opt in via
;;;; `Host::with_par()` (and optionally cap OS threads with
;;;; `Host::with_max_parallel_threads(n)`). Scripts can also intercept `Par-Map`
;;;; locally with `on-effect` for deterministic single-threaded testing.
effect Par-Map

std = mod do
    @pub { par }
    par = mod do
        @pub { par-map, par-filter, par-flat-map }

        ;;; Applies a strictly pure function `f` to every element of `xs` across
        ;;; the host's bounded parallel worker pool, preserving exact input order.
        ;;; Annotated arrows are pure by default, so `(a -> b)` statically
        ;;; rejects effectful callbacks before execution.
        par-map :: (a -> b) -> List[a] -> List[b] can Par-Map
        par-map = f xs -> Par-Map (f, xs)

        ;;; Evaluates pure predicate `pred` across `xs` in parallel and returns
        ;;; matching elements in exact input order.
        par-filter :: (a -> Bool) -> List[a] -> List[a] can Par-Map
        par-filter = pred xs -> do
            flags = Par-Map (pred, xs)
            zip xs flags
                |> filter (pair -> match pair do | (_, keep) -> keep end)
                |> map (pair -> match pair do | (item, _) -> item end)
        end

        ;;; Applies pure `f` across `xs` in parallel and flattens the resulting
        ;;; lists in exact input order.
        par-flat-map :: (a -> List[b]) -> List[a] -> List[b] can Par-Map
        par-flat-map = f xs -> concat (Par-Map (f, xs))
    end
end
