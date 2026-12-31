//! Wave 13B.1 Phase 4A integration tests:
//! 1. Pure `#![no_std]` `bytes-index-of-byte` and `bytes-last-index-of-byte`.
//! 2. On-demand 20th stdlib module `std.queue` (`opaque record Queue[a]`, O(1)
//!    amortized FIFO operations, `Eq`/`To-String` impls, sealing, purity, and
//!    `std.concurrency` / `std.supervisor` integration).
//! 3. `std.json` `To-Json` / `From-Json` static traits, built-in and custom
//!    impls, `encode`/`encode-pretty`/`decode`/`decode-strict`, composable field
//!    and path decoders, and `std.ii` coexistence.

use kikkoscript::{
    analyze_package_effects, compile_module_with_prelude_cache, compile_with_prelude_checked,
    extract_module_doc, render_module_markdown, run, typecheck_with_prelude, Data, Edition, Host,
    HostBytecode, Module, ModuleCache, Session, Source,
};

#[test]
fn bytes_index_of_byte_and_last_index_of_byte_semantics_purity_and_budget() {
    let src = r#"
find-first :: Int -> Bytes -> Option[Int] can ()
find-first = b hay -> bytes-index-of-byte b hay

find-last :: Int -> Bytes -> Option[Int] can ()
find-last = b hay -> bytes-last-index-of-byte b hay

empty = bytes-empty ()
single = bytes-from-list [42]
hay = bytes-from-list [0, 98, 99, 98, 255, 0, 255]

assert-eq (find-first 0 empty, find-last 0 empty) (None, None)
assert-eq (find-first 42 single, find-last 42 single) (Some 0, Some 0)
assert-eq (find-first 43 single, find-last 43 single) (None, None)

;; Repeated matches and boundary bytes 0 and 255.
assert-eq (find-first 98 hay, find-last 98 hay) (Some 1, Some 3)
assert-eq (find-first 99 hay, find-last 99 hay) (Some 2, Some 2)
assert-eq (find-first 0 hay, find-last 0 hay) (Some 0, Some 5)
assert-eq (find-first 255 hay, find-last 255 hay) (Some 4, Some 6)
assert-eq (find-first 128 hay, find-last 128 hay) (None, None)

;; Out-of-range integer values return None purely with zero Condition effect.
assert-eq (find-first (-1) hay, find-last (-1) hay) (None, None)
assert-eq (find-first 256 hay, find-last 256 hay) (None, None)
assert-eq (find-first (-999999) hay, find-last 999999 hay) (None, None)

;; Curried pipeline data-last ergonomics.
assert-eq (hay |> bytes-index-of-byte 98, hay |> bytes-last-index-of-byte 98) (Some 1, Some 3)
true
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(src)).expect("bytes-*index-of-byte compile");
    assert_eq!(
        run(closure).expect("bytes-*index-of-byte eval"),
        Data::Boolean(true)
    );

    // Explicit top-level zero-effect purity check (without `assert-eq` / `bytes-from-list`).
    let pure_src = r#"
hay = bytes-from-str "abcb"
(
    bytes-index-of-byte 98 hay,
    bytes-last-index-of-byte 98 hay,
    bytes-index-of-byte (-1) hay,
    bytes-last-index-of-byte 256 hay,
)
"#;
    let (pure_closure, pure_inferred) =
        compile_with_prelude_checked(Source::source(pure_src)).expect("pure bytes scan compile");
    assert!(
        pure_inferred.effects.is_empty(),
        "expected pure effect row, got {:?}",
        pure_inferred.effects
    );
    assert_eq!(
        run(pure_closure).expect("pure bytes scan eval"),
        Data::tuple(vec![
            Data::label("Some", Data::Integer(1)),
            Data::label("Some", Data::Integer(3)),
            Data::label("None", Data::Unit),
            Data::label("None", Data::Unit),
        ])
    );

    // Bytecode `.kkb` v2 wire round-trip.
    let mut host = Host::new();
    let bc = host
        .compile_bytecode(Source::source(src))
        .expect("compile bytes-*index-of-byte to HostBytecode");
    let wire = bc.to_bytes().expect("serialize .kkb v2");
    let decoded = HostBytecode::from_bytes(&wire).expect("decode .kkb v2");
    assert_eq!(
        host.run_bytecode(decoded).expect("run decoded .kkb v2"),
        Data::Boolean(true)
    );

    // Step-budget metering on large `Bytes` buffer (64 KiB) for both forward & reverse scan.
    for (op_name, expr) in [
        (
            "bytes-index-of-byte",
            r#"
hay = bytes-from-str (str-repeat 65536 "A")
bytes-index-of-byte 66 hay
"#,
        ),
        (
            "bytes-last-index-of-byte",
            r#"
hay = bytes-from-str (str-repeat 65536 "A")
bytes-last-index-of-byte 66 hay
"#,
        ),
    ] {
        let mut tight = Host::sandbox(200);
        let err = tight
            .eval_str(expr)
            .expect_err("tight step budget must stop large byte scan");
        assert!(
            err.to_string().contains("budget") || err.to_string().contains("Budget"),
            "{} must report budget exhaustion, got {}",
            op_name,
            err
        );

        let mut generous = Host::sandbox(500_000);
        assert_eq!(
            generous
                .eval_str(expr)
                .expect("generous budget must finish large byte scan"),
            Data::label("None", Data::Unit)
        );
    }
}

#[test]
fn std_queue_operations_fifo_eq_tostring_effects_and_persistence() {
    let src = r#"
use std.queue.{
    Queue, empty, singleton, from-list, to-list,
    is-empty, count, peek, push, push-all, pop, filter,
}

q0 :: Queue[Int] = empty ()
assert-eq (is-empty q0, count q0, peek q0, to-list q0, pop q0) (true, 0, None, [], None)

qs = singleton 10
assert-eq (is-empty qs, count qs, peek qs, to-list qs) (false, 1, Some 10, [10])
assert-eq (pop qs |> map-option ((x, rest) -> (x, is-empty rest, to-list rest))) (Some (10, true, []))

;; Interleaved push / push-all / pop across multiple front/back transfers.
q1 = from-list [1, 2] |> push 3 |> push 4
assert-eq (count q1, peek q1, to-list q1) (4, Some 1, [1, 2, 3, 4])

Some (a1, q2) = pop q1
Some (a2, q3) = pop q2
q4 = q3 |> push 5 |> push-all [6, 7]
assert-eq (a1, a2, count q4, peek q4, to-list q4) (1, 2, 5, Some 3, [3, 4, 5, 6, 7])

;; Persistence: q1 is untouched after pops and pushes on derived queues.
assert-eq (to-list q1, count q1) ([1, 2, 3, 4], 4)

;; Drain q4 completely and verify exact FIFO sequence.
drain = q acc -> match pop q do
    | None -> acc
    | Some (x, next-q) -> drain next-q [..acc, x]
end
assert-eq (drain q4 []) [3, 4, 5, 6, 7]

;; `push-all` onto an empty queue and empty list onto a non-empty queue.
qa = empty () |> push-all [10, 20, 30]
qb = qa |> push-all []
assert-eq (to-list qa, to-list qb, count qb) ([10, 20, 30], [10, 20, 30], 3)

;; `impl Eq for Queue[a]` compares canonical FIFO order across different front/back splits.
split-front = from-list [1, 2, 3]
split-back = empty () |> push 1 |> push 2 |> push 3
Some (_, split-mixed) = from-list [0, 1] |> push 2 |> push 3 |> pop
assert-eq (split-front == split-back, split-back == split-mixed, split-front == split-mixed) (true, true, true)
assert-eq (split-front != from-list [1, 2], split-front != from-list [1, 3, 2]) (true, true)

;; Custom `impl Eq` on element type flows through `impl Eq for Queue[a] where Eq[a]`.
record Ci = { raw :: String }
impl Eq for Ci do
    eq = a b -> str-lower a.raw == str-lower b.raw
end
ci-q1 = from-list [Ci { raw = "Alpha" }, Ci { raw = "Beta" }]
ci-q2 = empty () |> push (Ci { raw = "ALPHA" }) |> push (Ci { raw = "beta" })
assert-eq (ci-q1 == ci-q2) true

;; `impl To-String for Queue[a]`.
assert-eq (to-string split-mixed, "${q0}") ("Queue[1, 2, 3]", "Queue[]")

;; Effect-polymorphic `filter` preserves strict FIFO evaluation order.
effect Log-Seen
(filtered-q, seen) = do
    mut trace = []
    res = do
        on-effect k do
            | Log-Seen v -> do
                trace := [..trace, v]
                k.resume ()
            end
        end
        filter (n -> do
            Log-Seen n
            is-even n
        end) split-mixed
    end
    (res, trace)
end
assert-eq (to-list filtered-q, count filtered-q, seen) ([2], 1, [1, 2, 3])
true
"#;
    let (closure, _) = compile_with_prelude_checked(Source::source(src)).expect("std.queue compile");
    assert_eq!(run(closure).expect("std.queue eval"), Data::Boolean(true));

    // O(1) amortized Perceus FBIP push + pop over 3,000 elements under tight memory budget
    // (O(N^2) copying would require >100 MiB; true FBIP runs well within 512 KiB).
    let fbip_src = r#"
use std.queue.{ empty, push, pop, count }

fill = (i, q) -> if i == 0 do
    q
else
    fill (i - 1, push i q)
end

drain = (q, acc) -> match pop q do
    | None -> acc
    | Some (x, rest) -> drain (rest, acc + x)
end

q = fill (3000, empty ())
(count q, drain (q, 0))
"#;
    let (fbip_closure, _) =
        compile_with_prelude_checked(Source::source(fbip_src)).expect("std.queue FBIP compile");
    assert!(
        fbip_closure
            .lambda
            .count_opcode(kikkoscript::common::opcode::Opcode::TakeFieldAt)
            + fbip_closure
                .lambda
                .count_opcode(kikkoscript::common::opcode::Opcode::TakeField)
            >= 2,
        "std.queue must compile dead-base Queue updates with TakeField/TakeFieldAt"
    );
    let fbip_res = Host::sandbox(4_000_000)
        .with_memory_budget(512 * 1024)
        .eval_str(fbip_src)
        .expect("3,000 std.queue pushes and pops must run O(N) within 512 KiB budget");
    assert_eq!(
        fbip_res,
        Data::tuple(vec![Data::Integer(3000), Data::Integer(4_501_500)])
    );
}

#[test]
fn std_queue_opaque_sealing_purity_docs_separate_compilation_and_session() {
    // 1. Opaque record sealing: external construction, field access, update,
    //    destructuring, and `record-to-map` must all be rejected statically.
    let sealed_cases = [
        (
            "construct",
            "use std.queue.{ Queue }\nQueue { front = [], back = [], len = 0 }",
        ),
        (
            "field-access",
            "use std.queue.{ empty }\n(empty ()).front",
        ),
        (
            "field-len",
            "use std.queue.{ empty }\n(empty ()).len",
        ),
        (
            "record-update",
            "use std.queue.{ Queue, empty }\nq = empty ()\nQueue { ..q, len = 99 }",
        ),
        (
            "destructure",
            "use std.queue.{ Queue, empty }\nQueue { front, .. } = empty ()\nfront",
        ),
        (
            "record-to-map",
            "use std.queue.{ empty }\nrecord-to-map (empty ())",
        ),
    ];
    for (label, code) in sealed_cases {
        assert!(
            typecheck_with_prelude(Source::source(code)).is_err(),
            "sealed opaque `std.queue.Queue` must reject {}",
            label
        );
    }

    // 2. Runtime `inspect` redacts opaque `Queue` internals outside `std.queue`.
    let (c, _) = compile_with_prelude_checked(Source::source(
        "use std.queue.{ from-list }\ninspect (from-list [1, 2, 3])",
    ))
    .expect("inspect opaque Queue compile");
    assert_eq!(
        run(c).expect("inspect opaque Queue eval"),
        Data::string("#<Opaque Queue>")
    );

    // 3. `std.queue` is 100% pure-init with zero `Module-Mut` under `analyze_package_effects`.
    let pkg_src = r#"
@pub { enqueue-two }
use std.queue.{ empty, push, to-list }
enqueue-two = a b -> empty () |> push a |> push b |> to-list
"#;
    let pkg_mod = Module::from_parts(Source::named(pkg_src, "src/lib.kk"), Vec::new());
    let report = analyze_package_effects(&pkg_mod, Edition::E2026, true)
        .expect("analyze std.queue package effects");
    assert!(
        report.is_pure(),
        "package using std.queue must be pure, got {:?}",
        report
    );
    assert!(!report.has_module_init_mut());

    // 4. Separate multi-module compilation sharing `Queue[Int]` across module boundaries.
    let producer_src = r#"
@pub { make-work }
use std.queue.{ Queue, empty, push }
make-work :: Int -> Queue[Int]
make-work = n -> empty () |> push n |> push (n + 1)
"#;
    let main_src = r#"
use producer.{ make-work }
use std.queue.{ from-list, pop, to-list }
q = make-work 10
Some (h, rest) = pop q
(q == from-list [10, 11], h, to-list rest)
"#;
    let root = Module::from_parts(
        Source::named(main_src, "main.kk"),
        vec![Module::from_parts(Source::named(producer_src, "producer.kk"), Vec::new())
            .with_name("producer")],
    );
    let mut cache = ModuleCache::new();
    let (closure, _) =
        compile_module_with_prelude_cache(&root, &mut cache).expect("separate compile with Queue");
    assert_eq!(
        run(closure).expect("separate compile eval with Queue"),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Integer(10),
            Data::list(vec![Data::Integer(11)]),
        ])
    );

    // 5. `Session` REPL: lazy load `std.queue`, preserve sealing across prompts,
    //    then lazily load `std.concurrency` and `std.supervisor` in subsequent prompts.
    let mut sess = Session::with_prelude().expect("Session::with_prelude");
    assert_eq!(
        sess.eval_str(
            "use std.queue.{ Queue, empty, push, pop, to-list, from-list }\n\
             q :: Queue[Int] = empty () |> push 1 |> push 2\n\
             (q == from-list [1, 2], inspect q)"
        )
        .expect("prompt 1 loads std.queue with sealed Queue and impl Eq"),
        Data::tuple(vec![Data::Boolean(true), Data::string("#<Opaque Queue>")])
    );
    assert_eq!(
        sess.eval_str("to-list (push 3 q)")
            .expect("prompt 2 uses persisted Queue value across prompts"),
        Data::list(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)])
    );
    assert!(
        sess.eval_str("q.front").is_err(),
        "Session REPL must keep std.queue.Queue sealed across prompts"
    );
    assert_eq!(
        sess.eval_str(
            r#"
use std.concurrency.{ scope, fork, await, make-queue }
scope (s -> do
    ch = make-queue s 2
    p = fork s (-> do
        ch.send 10
        ch.send 20
        ch.close ()
    end)
    c = fork s (-> do
        a = ch.recv ()
        b = ch.recv ()
        (a, b)
    end)
    await s p
    await s c
end)
"#
        )
        .expect("prompt 3 lazily loads std.concurrency backed by std.queue"),
        Data::tuple(vec![
            Data::label("Some", Data::Integer(10)),
            Data::label("Some", Data::Integer(20)),
        ])
    );
    assert_eq!(
        sess.eval_str(
            r#"
use std.supervisor.{ default-opts, child-spec, supervise }
rep = supervise default-opts [child-spec "w1" Temporary (_ -> 7)]
(rep.restarts, rep.intensity-exceeded)
"#
        )
        .expect("prompt 4 lazily loads std.supervisor transitively"),
        Data::tuple(vec![Data::Integer(0), Data::Boolean(false)])
    );

    // 6. `kk doc` extraction for `std-queue.kk` exposes public aliases without private `q-*`.
    let doc = extract_module_doc(Source::named(
        kikkoscript::STD_QUEUE_SOURCE,
        "crates/kikkoscript/src/std-queue.kk",
    ));
    assert!(
        doc.diagnostics.is_empty(),
        "expected zero doc diagnostics for std-queue.kk, got {:?}",
        doc.diagnostics
    );
    let md = render_module_markdown(&doc);
    for expected in [
        "`std.queue.empty`",
        "`std.queue.singleton`",
        "`std.queue.from-list`",
        "`std.queue.to-list`",
        "`std.queue.is-empty`",
        "`std.queue.count`",
        "`std.queue.peek`",
        "`std.queue.push`",
        "`std.queue.push-all`",
        "`std.queue.pop`",
        "`std.queue.filter`",
    ] {
        assert!(
            md.contains(expected),
            "expected {} in std-queue.kk markdown docs",
            expected
        );
    }
    assert!(
        !md.contains("std.queue.q-"),
        "private `q-*` helper names must not leak into std-queue.kk markdown docs"
    );
}

#[test]
fn std_concurrency_uses_std_queue_for_ready_queue_cancel_and_bounded_channels() {
    let src = r#"
use std.concurrency.{ scope, fork, await, yield, cancel-task, make-queue, try-send, try-recv }

;; Bounded channel backpressure + FIFO order + try-send/try-recv + cancel-task on ready queue.
res = scope (s -> do
    q = make-queue s 3
    assert-eq (try-send q 1, try-send q 2, try-send q 3, try-send q 4) (true, true, true, false)
    assert-eq (try-recv q, try-recv q, try-recv q, try-recv q) (Some 1, Some 2, Some 3, None)

    mut cleaned = false
    victim = fork s (-> do
        defer cleaned := true
        yield s
        yield s
        999
    end)
    worker = fork s (-> do
        q.send 10
        q.send 20
        q.send 30
        q.send 40
        q.close ()
    end)
    consumer = fork s (-> do
        go = acc -> match q.recv () do
            | Some v -> go [..acc, v]
            | None -> acc
        end
        go []
    end)
    yield s
    cancel-task s victim
    await s worker
    items = await s consumer
    (items, cleaned)
end)
assert-eq res ([10, 20, 30, 40], true)
true
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(src)).expect("std.concurrency queue compile");
    assert_eq!(
        run(closure).expect("std.concurrency queue eval"),
        Data::Boolean(true)
    );
}

#[test]
fn std_json_traits_custom_record_and_composable_decoders() {
    let src = r#"
use std.json.{
    To-Json, to-json, From-Json, from-json,
    encode, encode-pretty, decode, decode-strict,
    field, field-opt, field-or, at,
    decode-list, decode-map,
    decode-null, decode-bool, decode-int, decode-num, decode-string,
    parse-exact,
}

;; 1. Built-in To-Json / From-Json round-trips across all 9 built-in types.
assert-eq (encode (), decode "null" :: Result[(), String]) ("null", Ok ())
assert-eq (encode true, decode "true" :: Result[Bool, String]) ("true", Ok true)
assert-eq (encode 42, decode "42" :: Result[Int, String]) ("42", Ok 42)
assert-eq (encode 2.5e0, decode "2.5" :: Result[Float, String]) ("2.5", Ok 2.5e0)
;; Float `from-json` widens JSON integer tokens cleanly.
assert-eq (decode "7" :: Result[Float, String]) (Ok 7.0e0)
assert-eq (encode "kikko", decode "\"kikko\"" :: Result[String, String]) ("\"kikko\"", Ok "kikko")
assert-eq (encode (Some 9), decode "9" :: Result[Option[Int], String]) ("9", Ok (Some 9))
assert-eq (encode (None :: Option[Int]), decode "null" :: Result[Option[Int], String]) ("null", Ok None)
assert-eq (encode [1, 2, 3], decode "[1,2,3]" :: Result[List[Int], String]) ("[1,2,3]", Ok [1, 2, 3])
m :: Map[String, Int] = { "a" 1, "b" 2 }
assert-eq (encode m, decode "{\"a\":1,\"b\":2}" :: Result[Map[String, Int], String]) ("{\"a\":1,\"b\":2}", Ok m)
raw-j = Json-Arr [Json-Int 1, Json-Str "ok"]
assert-eq (to-json raw-j, from-json raw-j :: Result[Json, String]) (raw-j, Ok raw-j)

;; Nested generic container round-trip (`Map[String, List[Option[Int]]]`).
nested :: Map[String, List[Option[Int]]] = { "nums" [Some 1, None, Some 3] }
nested-json = encode nested
assert-eq (decode nested-json :: Result[Map[String, List[Option[Int]]], String]) (Ok nested)

;; `encode-pretty` produces indented JSON and `decode-strict` rejects duplicate keys.
assert-eq (str-contains "\n  " (encode-pretty m)) true
assert-eq (is-ok (decode "{\"a\":1,\"a\":2}" :: Result[Map[String, Int], String])) true
assert-eq (is-err (decode-strict "{\"a\":1,\"a\":2}" :: Result[Map[String, Int], String])) true

;; 2. Custom nominal `record` implementing `To-Json` and `From-Json` via field decoders.
record User = {
    name :: String,
    age :: Int,
    nick :: Option[String],
    role :: String,
    tags :: List[String],
}

impl To-Json for User do
    to-json = u -> Json-Obj {
        "name" to-json u.name,
        "age" to-json u.age,
        "nick" to-json u.nick,
        "role" to-json u.role,
        "tags" to-json u.tags,
    }
end

impl From-Json for User do
    from-json = doc ->
        field "name" decode-string doc |> result-and-then (name ->
            field "age" decode-int doc |> result-and-then (age ->
                field-opt "nick" decode-string doc |> result-and-then (nick ->
                    field-or "role" "member" decode-string doc |> result-and-then (role ->
                        field-or "tags" [] (decode-list decode-string) doc |> map-ok (tags ->
                            User { name, age, nick, role, tags }
                        )
                    )
                )
            )
        )
end

alice = User { name = "Alice", age = 31, nick = Some "ali", role = "admin", tags = ["ops", "sec"] }
bob = User { name = "Bob", age = 25, nick = None, role = "member", tags = [] }

assert-eq (decode (encode alice) :: Result[User, String]) (Ok alice)
assert-eq (decode "{\"name\":\"Bob\",\"age\":25}" :: Result[User, String]) (Ok bob)
assert-eq (decode "{\"name\":\"Bob\",\"age\":25,\"nick\":null,\"role\":null}" :: Result[User, String]) (Ok bob)

;; Generic `List[User]` and `Map[String, User]` automatically inherit custom impls.
team = [alice, bob]
assert-eq (decode (encode team) :: Result[List[User], String]) (Ok team)
dir :: Map[String, User] = { "a" alice, "b" bob }
assert-eq (decode-strict (encode dir) :: Result[Map[String, User], String]) (Ok dir)

;; 3. Composable decoders & error diagnostics.
doc = unwrap (parse-exact "{\"users\":[{\"name\":\"Ada\",\"score\":99},{\"name\":\"Lin\",\"score\":\"bad\"}],\"meta\":{\"active\":true,\"ratio\":1.5,\"empty\":null}}")

assert-eq (doc |> at ["users", 0, "name"] decode-string) (Ok "Ada")
assert-eq (doc |> at ["users", 0, "score"] decode-int) (Ok 99)
assert-eq (doc |> at ["meta", "active"] decode-bool) (Ok true)
assert-eq (doc |> at ["meta", "ratio"] decode-num) (Ok 1.5e0)
assert-eq (doc |> at ["meta", "empty"] decode-null) (Ok ())
assert-eq (doc |> at [] (field "meta" (field "active" decode-bool))) (Ok true)

;; Verify informative Err messages (never panics, names field/path/index/key).
err-missing = doc |> field "nope" decode-int
err-non-obj = Json-Int 5 |> field "x" decode-int
err-opt-non-obj = Json-Int 5 |> field-opt "x" decode-int
err-or-non-obj = Json-Int 5 |> field-or "x" 0 decode-int
err-at-missing = doc |> at ["meta", "ghost"] decode-int
err-at-oob = doc |> at ["users", 9, "name"] decode-string
err-at-type = doc |> at ["users", 1, "score"] decode-int
err-at-wrong-container = doc |> at ["meta", 0] decode-int
err-list-idx = Json-Arr [Json-Int 1, Json-Str "oops"] |> decode-list decode-int
err-map-key = Json-Obj { "ok" Json-Int 1, "bad" Json-Bool false } |> decode-map decode-int
err-frac-int = Json-Num 1.5e0 |> decode-int

has-err-sub = needle r -> match r do
    | Err msg -> str-contains needle msg
    | Ok _ -> false
end

assert-eq (has-err-sub "nope" err-missing) true
assert-eq (has-err-sub "x" err-non-obj) true
assert-eq (has-err-sub "x" err-opt-non-obj) true
assert-eq (has-err-sub "x" err-or-non-obj) true
assert-eq (has-err-sub "meta.ghost" err-at-missing) true
assert-eq (has-err-sub "users[9]" err-at-oob) true
assert-eq (has-err-sub "users[1].score" err-at-type) true
assert-eq (has-err-sub "meta[0]" err-at-wrong-container) true
assert-eq (has-err-sub "index 1" err-list-idx) true
assert-eq (has-err-sub "bad" err-map-key) true
assert-eq (is-err err-frac-int) true

;; 4. Effect-polymorphic composable decoder.
effect Count-Decode
(decoded-nums, calls) = do
    mut n = 0
    out = do
        on-effect k do
            | Count-Decode () -> do
                n := n + 1
                k.resume ()
            end
        end
        Json-Arr [Json-Int 10, Json-Int 20, Json-Int 30] |> decode-list (j -> do
            Count-Decode ()
            decode-int j
        end)
    end
    (out, n)
end
assert-eq (decoded-nums, calls) (Ok [10, 20, 30], 3)

;; 5. Coexistence with `std.ii` (`std.ii.from-json` / `std.ii.to-json` unaffected).
ii-val = std.ii.from-json (to-json alice)
assert-eq (std.ii.to-json ii-val |> result-and-then from-json) (Ok alice)
true
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(src)).expect("std.json traits compile");
    assert_eq!(
        run(closure).expect("std.json traits eval"),
        Data::Boolean(true)
    );

    // Bytecode `.kkb` v2 round-trip for `std.json` traits and decoders.
    let mut host = Host::new();
    let bc = host
        .compile_bytecode(Source::source(src))
        .expect("compile std.json traits to HostBytecode");
    let wire = bc.to_bytes().expect("serialize std.json .kkb v2");
    let decoded = HostBytecode::from_bytes(&wire).expect("decode std.json .kkb v2");
    assert_eq!(
        host.run_bytecode(decoded).expect("run decoded std.json .kkb v2"),
        Data::Boolean(true)
    );

    // `Session` REPL round-trip with `std.json` traits + `std.ii`.
    let mut sess = Session::with_prelude().expect("Session::with_prelude");
    sess.eval_str("record Box-Num = { n :: Int }\nb = Box-Num { n = 77 }")
        .expect("prompt 1 defines Box-Num");
    assert_eq!(
        sess.eval_str(
            r#"
use std.json.{ To-Json, to-json, From-Json, from-json, encode, decode, field, decode-int }
impl To-Json for Box-Num do
    to-json = x -> Json-Obj { "n" to-json x.n }
end
impl From-Json for Box-Num do
    from-json = doc -> field "n" decode-int doc |> map-ok (n -> Box-Num { n })
end
s = encode b
decoded :: Result[Box-Num, String] = decode s
ii-rt = std.ii.from-json (to-json b) |> std.ii.to-json
(s, decoded == Ok b, ii-rt == Ok (to-json b))
"#
        )
        .expect("prompt 2 round-trips custom record with std.json and std.ii"),
        Data::tuple(vec![
            Data::string("{\"n\":77}"),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );
}

#[test]
fn audit_r13_a_high_1_opaque_record_update_step_budget_metering() {
    use kikkoscript::Fiber;

    let make_script = |ty_name: &str, iters: usize| {
        format!(
            r#"
opaque record {ty} = {{ n :: Int }}
step = (r, k) -> if k == 0 do
    r
else
    step ({ty} {{ ..r, n = r.n + 1 }}, k - 1)
end
res = step ({ty} {{ n = 0 }}, {iters})
res.n
"#,
            ty = ty_name,
            iters = iters
        )
    };

    // 1. Large 65_536-byte opaque record name doing looped nominal record updates
    //    under a tight 10_000-step budget must exhaust `step_budget` cleanly
    //    (each idempotent seal charges 65_536 / 64 = 1024 work steps before memcmp).
    let big_ty = format!("Big{}", "a".repeat(65_533));
    assert_eq!(big_ty.len(), 65_536);
    let big_src = make_script(&big_ty, 25);
    let (big_closure, _) = compile_with_prelude_checked(Source::source(&big_src))
        .expect("large-name opaque record script must compile");
    let big_err = Fiber::init(big_closure)
        .with_step_budget(10_000)
        .eval()
        .expect_err("tight 10_000 step budget must stop looped updates on 65_536-byte opaque record");
    assert!(
        big_err.to_string().contains("budget") || big_err.to_string().contains("Budget"),
        "expected step budget exhaustion error, got: {}",
        big_err
    );

    // 2. Normal short opaque record updates (< 64 bytes) charge 0 extra work steps
    //    on the idempotent fast path (a 5-byte name and a 32-byte name consume the
    //    exact same number of steps).
    let short_a_src = make_script("Short", 25);
    let short_b_src = make_script("ShortOpaqueRecordTypeNameThirty2", 25);
    let (cl_a, _) = compile_with_prelude_checked(Source::source(&short_a_src))
        .expect("short-name opaque record script A must compile");
    let (cl_b, _) = compile_with_prelude_checked(Source::source(&short_b_src))
        .expect("short-name opaque record script B must compile");
    let mut fib_a = Fiber::init(cl_a).with_step_budget(10_000);
    let mut fib_b = Fiber::init(cl_b).with_step_budget(10_000);
    assert_eq!(
        fib_a.eval().expect("short opaque record script A must succeed"),
        Data::Integer(25)
    );
    assert_eq!(
        fib_b.eval().expect("short opaque record script B must succeed"),
        Data::Integer(25)
    );
    assert_eq!(
        fib_a.remaining_step_budget(),
        fib_b.remaining_step_budget(),
        "short opaque record names (< 64 bytes) must charge 0 extra work steps"
    );
}
