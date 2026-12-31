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

std = module do
    @pub { map }
    map = module do
        @pub {
            select, select-all,
            get-in, assoc-in, update-in, deep-merge,
            qualify-keys,
        }

        ;;; Data-driven open map selector (Clojure 1.13 `select-keys` / defaults /
        ;;; missing / excess). Retains only keys in `spec.required` or
        ;;; `spec.defaults`, fills absent defaults, and reports missing keys and
        ;;; excess keys separately.
        select :: { required :: List[k], defaults :: Map[k, v], .. } -> Map[k, v] -> Map-Selected[k, v]
        select = spec coll -> do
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
        select-all :: { required :: List[k], defaults :: Map[k, v], .. } -> Map[k, v] -> Map-Selected-All[k, v]
        select-all = spec coll -> do
            merged = map-merge coll spec.defaults
            missing = filter (key -> not (map-has key merged)) spec.required
            Map-Selected-All { selected = merged, missing = missing }
        end

        ;; Nested-path combinators below remain unannotated (matching `prelude.kk`)
        ;; so direct calls use literal-path peeling without fixing a 2-level scheme.

        ;;; Looks up a nested key path `path` inside nested persistent maps `coll`,
        ;;; returning `Some value` or `None` if any segment is missing or not a map.
        get-in = path coll -> __map-get-in path coll

        ;;; Persistently associates `val` at nested key path `path` inside `coll`,
        ;;; creating intermediate maps for missing path segments.
        assoc-in = path val coll -> __map-assoc-in path val coll

        ;;; Persistently updates the value at nested key path `path` inside `coll`,
        ;;; falling back to `fallback` when the path is absent and applying
        ;;; `transform` to produce the replacement value.
        update-in = path fallback transform coll -> do
            cur = option-or fallback (__map-get-in path coll)
            __map-assoc-in path (transform cur) coll
        end

        ;;; Recursively merges nested persistent maps (`base |> deep-merge override`).
        deep-merge :: Map[k, v] -> Map[k, v] -> Map[k, v]
        deep-merge = override base -> __map-deep-merge override base

        ;;; Qualifies every keyword key in `coll` under unqualified namespace
        ;;; `prefix` (`:db` + `{ :host "a", :tls/verify true }` ->
        ;;; `Ok { :db/host "a", :db.tls/verify true }`). Fails closed on an
        ;;; already-qualified `prefix` (even for empty maps) or any bare dotted
        ;;; key that cannot be qualified after `/`.
        qualify-keys :: Keyword -> Map[Keyword, v] -> Result[Map[Keyword, v], String]
        qualify-keys = prefix coll -> match keyword-qualify prefix :x do
            | Err err -> Err err
            | Ok _ -> try-reduce (
                acc (k, v) -> match keyword-qualify prefix k do
                    | Ok qk -> Ok (map-assoc qk v acc)
                    | Err err -> Err err
                end
            ) (map-empty ()) (map-entries coll)
        end
    end
end
