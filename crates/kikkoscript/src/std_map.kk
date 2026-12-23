;;;; Pure-KikkoScript open-map selectors and nested-path combinators (`std.map`).
;;;;
;;;; Lazily loaded when a script references `std.map` or map selector types
;;;; (`Map-Select-Spec`, `Map-Selected`, `Map-Selected-All`).

record Map-Select-Spec[k, v] = {
    required :: List[k],
    defaults :: Map[k, v],
}

record Map-Selected[k, v] = {
    selected :: Map[k, v],
    missing :: List[k],
    excess :: Map[k, v],
}

record Map-Selected-All[k, v] = {
    selected :: Map[k, v],
    missing :: List[k],
}

std = mod do
    @pub { map }
    map = mod do
        @pub {
            select-map, select-all-map,
            map-get-in, map-assoc-in, map-update-in,
            get-in, assoc-in, update-in, deep-merge,
        }

        ;;; Data-driven open map selector (Clojure 1.13 `select-keys` / defaults /
        ;;; missing / excess). Retains only keys in `spec.required` or
        ;;; `spec.defaults`, fills absent defaults, and reports missing keys and
        ;;; excess keys separately.
        select-map :: { required :: List[k], defaults :: Map[k, v], .. } -> Map[k, v] -> Map-Selected[k, v]
        select-map = spec coll -> do
            default-keys = map-keys spec.defaults
            allowed = set-union (set-from default-keys) (set-from spec.required)
            selected = reduce (
                acc key -> match map-get key coll do
                    | Some value -> map-assoc key value acc
                    | None -> acc
                end
            ) spec.defaults (set-to-list allowed)
            missing = filter (key -> not (map-has key selected)) spec.required
            excess = map-filter (key _ -> not (set-has key allowed)) coll
            Map-Selected { selected = selected, missing = missing, excess = excess }
        end

        ;;; Data-driven open map selector retaining all input keys while filling
        ;;; absent defaults from `spec.defaults` and listing missing required keys.
        select-all-map :: { required :: List[k], defaults :: Map[k, v], .. } -> Map[k, v] -> Map-Selected-All[k, v]
        select-all-map = spec coll -> do
            merged = map-merge coll spec.defaults
            missing = filter (key -> not (map-has key merged)) spec.required
            Map-Selected-All { selected = merged, missing = missing }
        end

        ;; Nested-path combinators below remain unannotated (matching `prelude.kk`)
        ;; so direct calls use literal-path peeling without fixing a 2-level scheme.
        ;; TODO: Duplicated alias twins (`map-get-in`/`get-in`, `map-assoc-in`/`assoc-in`,
        ;; `map-update-in`/`update-in`) are subject to removal pending real-world testing.

        ;; TODO: Duplicated alias twin (`map-get-in` / `get-in`) subject to removal pending real-world testing.
        ;;; Looks up a nested key path `path` inside nested persistent maps `coll`,
        ;;; returning `Some value` or `None` if any segment is missing or not a map.
        map-get-in = path coll -> __map-get-in path coll

        ;; TODO: Duplicated alias twin (`map-assoc-in` / `assoc-in`) subject to removal pending real-world testing.
        ;;; Persistently associates `val` at nested key path `path` inside `coll`,
        ;;; creating intermediate maps for missing path segments.
        map-assoc-in = path val coll -> __map-assoc-in path val coll

        ;; TODO: Duplicated alias twin (`map-update-in` / `update-in`) subject to removal pending real-world testing.
        ;;; Persistently updates the value at nested key path `path` inside `coll`,
        ;;; falling back to `fallback` when the path is absent and applying
        ;;; `transform` to produce the replacement value.
        map-update-in = path fallback transform coll -> do
            cur = option-or fallback (__map-get-in path coll)
            __map-assoc-in path (transform cur) coll
        end

        ;; TODO: Duplicated alias twin (`get-in` / `map-get-in`) subject to removal pending real-world testing.
        ;;; Short alias for `map-get-in` (also available directly in the prelude).
        get-in = path coll -> __map-get-in path coll

        ;; TODO: Duplicated alias twin (`assoc-in` / `map-assoc-in`) subject to removal pending real-world testing.
        ;;; Short alias for `map-assoc-in` (also available directly in the prelude).
        assoc-in = path val coll -> __map-assoc-in path val coll

        ;; TODO: Duplicated alias twin (`update-in` / `map-update-in`) subject to removal pending real-world testing.
        ;;; Short alias for `map-update-in` (also available directly in the prelude).
        update-in = path fallback transform coll -> do
            cur = option-or fallback (__map-get-in path coll)
            __map-assoc-in path (transform cur) coll
        end

        ;;; Recursively merges nested persistent maps (`base |> deep-merge override`).
        deep-merge :: Map[k, v] -> Map[k, v] -> Map[k, v]
        deep-merge = override base -> __map-deep-merge override base
    end
end
