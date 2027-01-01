//! Integration tests for lazy `std.stream` (zero-allocation push-fold
//! transducers + composable `Sink` records) and `std.ord` (comparator
//! combinators + `make-ops` value-level functor).

#![forbid(unsafe_code)]

use kikkoscript::{
    common::Data, format_source, Host, Session, STD_ORD_SOURCE, STD_STREAM_SOURCE,
};

#[test]
fn std_stream_transducers_sinks_early_stop_and_sink_both() {
    let mut host = Host::new();

    let src = r#"
use std.stream.{
    collect, collect-raw, into-list, into-set, into-map, transduce, run,
    then-flow, mapping, filtering, keeping, flat-mapping, taking, dropping,
    taking-while, dropping-while, deduping, chunking,
    to-list, to-set, to-map, to-map-by, to-joined, to-sum, to-count,
    to-first, to-last, to-any, to-all, sink-both, sink-map, reduced,
}

record Endpoint = {
    id :: String,
    port :: Int,
}

;; 1. Early termination proof via algebraic effect counter:
;;    `range 1 100` has 99 items; `taking 3` after `filtering is-even` must stop
;;    immediately after seeing `6` (only 6 items ever touch `Seen`).
effect Seen
(first-three-evens, seen-count) = run-state 0 (-> do
    on-effect k do
        | Seen _ -> do
            modify-state (n -> n + 1)
            k.resume ()
        end
    end
    pipe = mapping (n -> do
        Seen n
        n
    end)
        |> then-flow (filtering is-even)
        |> then-flow (mapping (n -> n * 10))
        |> then-flow (taking 3)
    collect to-list pipe (range 1 100)
end)

;; 2. Reusable pure transducer (zero `mut`): running the same `taking 2`
;;    pipeline twice produces identical deterministic outputs.
top-two = filtering (n -> n > 10) |> then-flow (taking 2)
run-a = into-list top-two [5, 12, 20, 30, 40]
run-b = into-list top-two [1, 15, 25, 35]

;; 3. `sink-both` + `sink-map`: single-pass sum, count, and exact rational mean
;;    with zero intermediate lists.
to-mean = sink-map ((total, n) -> if n == 0 do rat 0 1 else rat total n end) (sink-both to-sum to-count)
stats = collect (sink-both (sink-both to-sum to-count) to-mean) (filtering is-even) [1, 2, 3, 4, 5, 6]

;; 4. `sink-both` asymmetric early stop: left (`to-first`) stops at item 1 while
;;    right (`to-count`) finishes; both-reduced stops upstream immediately.
asym = collect-raw (sink-both to-first to-count) [10, 20, 30, 40]
(both-early, both-seen) = run-state 0 (-> do
    on-effect k do
        | Seen _ -> do
            modify-state (n -> n + 1)
            k.resume ()
        end
    end
    probe = mapping (n -> do
        Seen n
        n
    end)
    collect (sink-both to-first (to-any (n -> n == 3))) probe [1, 2, 3, 4, 5, 6, 7]
end)

;; 5. `keeping`, `flat-mapping` mid-sublist stop, `dropping`, `taking-while`,
;;    `dropping-while`, `deduping`, and `chunking` (flushing trailing partial batch).
kept = into-list (keeping (n -> if is-even n do Some (n / 2) else None end)) [1, 2, 3, 4, 5, 6]
flat-cut = into-list (flat-mapping (n -> [n, n * 10, n * 100]) |> then-flow (taking 5)) [1, 2, 3]
sliced = into-list (dropping 2 |> then-flow (taking-while (n -> n < 8))) [1, 2, 3, 5, 7, 9, 4]
dropped-w = into-list (dropping-while (n -> n < 5)) [1, 3, 5, 2, 6]
deduped = into-list deduping [1, 1, 2, 2, 2, 3, 1, 1]
chunked = into-list (chunking 2) [1, 2, 3, 4, 5]

;; 6. Sinks: `to-set`, `to-map`, `to-map-by`, `to-string`, `to-last`, `to-all`,
;;    custom user `Sink`, `transduce`, and `run`.
s-set = into-set (mapping (n -> n mod 3)) [1, 2, 3, 4, 5, 6]
s-map = into-map (mapping (n -> (n, n * n))) [2, 3]
eps = [Endpoint { id = "api", port = 443 }, Endpoint { id = "db", port = 5432 }]
by-id = collect-raw (to-map-by .id) eps
joined = collect (to-joined ", ") (mapping to-string) [1, 2, 3]
last-item = collect-raw to-last [7, 8, 9]
all-pos = collect-raw (to-all (n -> n > 0)) [1, 2, -1, 4]

custom-min-max = Sink {
    init = -> None,
    step = acc n -> match acc do
        | None          -> Continue (Some (n, n))
        | Some (lo, hi) -> Continue (Some (if n < lo do n else lo end, if n > hi do n else hi end))
    end,
    complete = identity,
}
mm = collect-raw custom-min-max [4, 1, 9, 2, 7]

transduced = transduce (filtering is-even) (acc n -> if acc + n > 10 do reduced acc else Continue (acc + n) end) 0 [2, 4, 6, 8]

(_, emitted-code) = run-state 0 (-> run (filtering is-odd |> then-flow (taking 2)) (n -> modify-state (acc -> acc * 10 + n)) [2, 3, 4, 5, 7, 9])

(
    (first-three-evens, seen-count, run-a, run-b),
    (stats, asym, both-early, both-seen),
    (kept, flat-cut, sliced, dropped-w, deduped, chunked),
    (set-to-list s-set, map-get 3 s-map, map-get "db" by-id |> map-option .port, joined, last-item, all-pos),
    (mm, transduced, emitted-code),
)
"#;

    let res = host.eval_str(src).expect("std.stream suite must pass");
    let Data::Tuple(groups) = res else {
        panic!("expected 5-tuple result");
    };

    // Group 1: early stop + pure reusability
    assert_eq!(
        groups[0],
        Data::tuple(vec![
            Data::list(vec![Data::Integer(20), Data::Integer(40), Data::Integer(60)]),
            Data::Integer(6),
            Data::list(vec![Data::Integer(12), Data::Integer(20)]),
            Data::list(vec![Data::Integer(15), Data::Integer(25)]),
        ])
    );

    // Group 2: sink-both + sink-map + asymmetric & dual early stop
    let Data::Tuple(g2) = &groups[1] else {
        panic!("expected g2 tuple");
    };
    assert_eq!(
        g2[0],
        Data::tuple(vec![
            Data::tuple(vec![Data::Integer(12), Data::Integer(3)]),
            Data::Rat(Box::new(kikkoscript::common::Rat::new(4, 1).unwrap())),
        ])
    );
    assert_eq!(
        g2[1],
        Data::tuple(vec![
            Data::label("Some", Data::Integer(10)),
            Data::Integer(4),
        ])
    );
    assert_eq!(
        g2[2],
        Data::tuple(vec![
            Data::label("Some", Data::Integer(1)),
            Data::Boolean(true),
        ])
    );
    assert_eq!(g2[3], Data::Integer(3)); // stopped right on item 3 of 7

    // Group 3: combinators
    assert_eq!(
        groups[2],
        Data::tuple(vec![
            Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)]),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(10),
                Data::Integer(100),
                Data::Integer(2),
                Data::Integer(20),
            ]),
            Data::list(vec![Data::Integer(3), Data::Integer(5), Data::Integer(7)]),
            Data::list(vec![Data::Integer(5), Data::Integer(2), Data::Integer(6)]),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(2),
                Data::Integer(3),
                Data::Integer(1),
            ]),
            Data::list(vec![
                Data::list(vec![Data::Integer(1), Data::Integer(2)]),
                Data::list(vec![Data::Integer(3), Data::Integer(4)]),
                Data::list(vec![Data::Integer(5)]),
            ]),
        ])
    );

    // Group 4: sinks
    assert_eq!(
        groups[3],
        Data::tuple(vec![
            Data::list(vec![Data::Integer(0), Data::Integer(1), Data::Integer(2)]),
            Data::label("Some", Data::Integer(9)),
            Data::label("Some", Data::Integer(5432)),
            Data::string("1, 2, 3"),
            Data::label("Some", Data::Integer(9)),
            Data::Boolean(false),
        ])
    );

    // Group 5: custom sink, transduce, run
    assert_eq!(
        groups[4],
        Data::tuple(vec![
            Data::label("Some", Data::tuple(vec![Data::Integer(1), Data::Integer(9)])),
            Data::Integer(6),
            Data::Integer(35),
        ])
    );
}

#[test]
fn std_stream_collect_queue_with_std_concurrency() {
    let mut host = Host::new();

    let src = r#"
use std.concurrency.{ scope, fork, await, cancel-task, make-queue }
use std.stream.{ collect-queue, then-flow, filtering, mapping, taking, sink-both, to-list, to-sum }

scope (s -> do
    q = make-queue s 4
    producer = fork s (-> do
        _ = map (n -> q.send n) (range 1 20)
        q.close ()
    end)
    consumer = fork s (-> do
        pipe = filtering is-even
            |> then-flow (mapping (n -> n * 10))
            |> then-flow (taking 4)
        collect-queue (sink-both to-list to-sum) pipe q
    end)
    res = await s consumer
    cancel-task s producer
    res
end)
"#;

    let (items, total): (Vec<i64>, i64) = host
        .eval_str_as(src)
        .expect("std.stream.collect-queue over std.concurrency queue must pass");
    assert_eq!(items, vec![20, 40, 60, 80]);
    assert_eq!(total, 200);
}

#[test]
fn std_ord_comparators_tie_breaking_and_make_ops_functor() {
    let mut host = Host::new();

    let src = r#"
use std.ord.{
    compare-int, compare-float, compare-rat, compare-bool, compare-str, compare-keyword,
    compare-by, reverse, then-compare, sort-with, sort-by, make-ops,
    int-ops, str-ops, keyword-ops,
}

record Server = {
    host :: String,
    port :: Int,
}

;; 1. Primitive & pre-built ops (`int-ops`, `str-ops`, `keyword-ops`)
sorted-strs = str-ops.sort ["zeta", "alpha", "mu", "beta"]
sorted-kws = keyword-ops.sort [:prod, :dev, :staging, :alpha]
clamped = (int-ops.clamp 1 10 (-5), int-ops.clamp 1 10 7, int-ops.clamp 1 10 99)
extrema = (str-ops.min-in ["zeta", "alpha", "mu"], str-ops.max-in ["zeta", "alpha", "mu"])
sorted-checks = (str-ops.is-sorted sorted-strs, str-ops.is-sorted ["b", "a"])
prim-cmps = (
    compare-float 1.5e0 2.5e0,
    compare-rat (rat 1 3) (rat 1 2),
    compare-bool false true,
)

;; 2. Multi-key lexicographic tie-breaking with `.field` sections + `then-compare` + `reverse`
servers = [
    Server { host = "b.local", port = 443 },
    Server { host = "a.local", port = 8080 },
    Server { host = "a.local", port = 80 },
    Server { host = "b.local", port = 80 },
]
by-host-then-port = compare-by .host compare-str |> then-compare (compare-by .port compare-int)
srv-ops = make-ops (Ord-Spec { compare = by-host-then-port })
sorted-srvs = srv-ops.sort servers |> map (s -> "${s.host}:${s.port}")
desc-ports = sort-by .port (reverse compare-int) servers |> map .port

;; 3. Value-level functor over a plain user `mod` with an algebraic effect:
;;    proves `make-ops` propagates `can e` automatically with zero trait ceremony.
effect Cmp-Tick
counted-ord = module do
    @pub { compare }
    compare = a b -> do
        Cmp-Tick ()
        compare-int a b
    end
end
eff-ops = make-ops counted-ord
(eff-sorted, ticks) = run-state 0 (-> do
    on-effect k do
        | Cmp-Tick () -> do
            modify-state (n -> n + 1)
            k.resume ()
        end
    end
    eff-ops.sort [3, 1, 4, 2]
end)

;; 4. `sort-with` direct helper + `lt`/`le`/`gt`/`ge`/`eq`/`min`/`max`
direct-desc = sort-with (reverse compare-int) [1, 4, 2, 3]
preds = (
    int-ops.lt 1 2,
    int-ops.le 2 2,
    int-ops.gt 3 2,
    int-ops.ge 2 2,
    int-ops.eq 5 5,
    int-ops.min 9 3,
    int-ops.max 9 3,
)

(
    (sorted-strs, sorted-kws, clamped, extrema, sorted-checks, prim-cmps),
    (sorted-srvs, desc-ports),
    (eff-sorted, ticks > 0, direct-desc, preds),
)
"#;

    let res = host.eval_str(src).expect("std.ord suite must pass");
    let Data::Tuple(groups) = res else {
        panic!("expected 3-tuple result");
    };

    assert_eq!(
        groups[0],
        Data::tuple(vec![
            Data::list(vec![
                Data::string("alpha"),
                Data::string("beta"),
                Data::string("mu"),
                Data::string("zeta"),
            ]),
            Data::list(vec![
                Data::keyword("alpha"),
                Data::keyword("dev"),
                Data::keyword("prod"),
                Data::keyword("staging"),
            ]),
            Data::tuple(vec![Data::Integer(1), Data::Integer(7), Data::Integer(10)]),
            Data::tuple(vec![
                Data::label("Some", Data::string("alpha")),
                Data::label("Some", Data::string("zeta")),
            ]),
            Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)]),
            Data::tuple(vec![
                Data::label("LT", Data::Unit),
                Data::label("LT", Data::Unit),
                Data::label("LT", Data::Unit),
            ]),
        ])
    );

    assert_eq!(
        groups[1],
        Data::tuple(vec![
            Data::list(vec![
                Data::string("a.local:80"),
                Data::string("a.local:8080"),
                Data::string("b.local:80"),
                Data::string("b.local:443"),
            ]),
            Data::list(vec![
                Data::Integer(8080),
                Data::Integer(443),
                Data::Integer(80),
                Data::Integer(80),
            ]),
        ])
    );

    assert_eq!(
        groups[2],
        Data::tuple(vec![
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(2),
                Data::Integer(3),
                Data::Integer(4),
            ]),
            Data::Boolean(true),
            Data::list(vec![
                Data::Integer(4),
                Data::Integer(3),
                Data::Integer(2),
                Data::Integer(1),
            ]),
            Data::tuple(vec![
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Integer(3),
                Data::Integer(9),
            ]),
        ])
    );
}

#[test]
fn std_stream_and_ord_session_incremental_loading_and_formatter_idempotency() {
    // 1. Both std modules must format cleanly and idempotently.
    for (name, src) in [
        ("std-stream.kk", STD_STREAM_SOURCE),
        ("std-ord.kk", STD_ORD_SOURCE),
    ] {
        let once = format_source(src).unwrap_or_else(|e| panic!("format {} failed: {}", name, e));
        let twice = format_source(&once)
            .unwrap_or_else(|e| panic!("reformat {} failed: {}", name, e));
        assert_eq!(once, twice, "{} formatting must be idempotent", name);
    }

    // 2. Incremental `Session` lazy-loads `std.stream` and then `std.ord` across separate turns.
    let mut sess = Session::with_prelude().expect("prelude session");
    let v1 = sess
        .eval_str("std.stream.into-list (std.stream.taking 3) [10, 20, 30, 40]")
        .expect("lazy load std.stream in Session");
    assert_eq!(
        v1,
        Data::list(vec![Data::Integer(10), Data::Integer(20), Data::Integer(30)])
    );

    let v2 = sess
        .eval_str("std.ord.str-ops.sort [\"c\", \"a\", \"b\"]")
        .expect("lazy load std.ord after std.stream in Session");
    assert_eq!(
        v2,
        Data::list(vec![
            Data::string("a"),
            Data::string("b"),
            Data::string("c"),
        ])
    );

    let ty = sess
        .type_of("std.ord.compare-keyword :a :b")
        .expect("type_of with std.ord loaded");
    assert_eq!(ty.to_string(), "Ordering");
}
