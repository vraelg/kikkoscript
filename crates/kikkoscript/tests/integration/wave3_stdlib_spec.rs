use std::path::Path;

use kikkoscript::{
    analyze_document,
    common::{Data, Module, Source},
    docgen::extract_module_doc,
    format::format_source,
    Host, ResumeSignal, Session,
};

#[test]
fn wave3_prelude_macros_and_opt_pipe() {
    // 1. `comment` discards arbitrary forms (even ill-typed / unbound identifiers) at compile time.
    let comment_out: (i64, ()) = Host::sandbox(100_000)
        .eval_str_as(
            r#"
comment do
    unbound-fn-xyz 1 + "not-a-number"
    more-scratch = totally-missing-symbol
end
c0 = comment
c1 = comment 1 2 3
(42, c0)
"#,
        )
        .expect("`comment` macro must discard bodies without typechecking or evaluating");
    assert_eq!(comment_out, (42, ()));

    // 2. `if-let` (`do ... [else ...] end`, chaining `else if` / `else if-let` / `else when-match`, tuple & record patterns, multiline).
    let if_let_out: Vec<i64> = Host::sandbox(100_000)
        .eval_str_as(
            r#"
record Cfg = { port :: Int, host :: String }
m = { :port 8080 }

a = if-let p = map-get :port m do p + 1 else 0 end
b = if-let p = map-get :missing m do p + 1 else 99 end
c = if-let p = Some (-7) do
    if p > 0 do p else -p end
else
    0
end
d = if-let (x, y) = Some (10, 20) do
    x + y
else
    0
end
e = if-let Cfg { port = p, .. } = Some (Cfg { port = 443, host = "kikko" }) do p else 0 end
f = if-let p = map-get :missing m do
    p
else if-let q = map-get :port m do
    q + 2
else
    -1
end

mut hit = 0
if-let v = Some 5 do
    hit := v * 2
end
if-let v = None do
    hit := 999
end

[a, b, c, d, e, f, hit]
"#,
        )
        .expect("`if-let` macro forms must compile and evaluate cleanly");
    assert_eq!(if_let_out, vec![8081, 99, 7, 30, 443, 8082, 10]);

    // `if-let` statically rejects non-`Option` RHS expressions.
    assert!(
        Host::sandbox(50_000)
            .eval_str("if-let x = 42 do x else 0 end")
            .is_err(),
        "`if-let` must statically reject non-Option scrutinees"
    );

    // 3. `when-match` (Result, list, guard, optional else, chaining, hygiene).
    let when_match_out: Vec<i64> = Host::sandbox(100_000)
        .eval_str_as(
            r#"
r1 = when-match Ok v = Ok 12 do v * 3 else 0 end
r2 = when-match Ok v = Err "nope" do v * 3 else -1 end
r3 = when-match [h, .._] = [7, 8, 9] do
    h + 10
else
    0
end
r4 = when-match [h, .._] = [] do
    h + 10
else
    5
end
r5 = when-match Some n if n > 10 = Some 25 do n else 0 end
r6 = when-match Some n if n > 10 = Some 3 do n else 0 end
r7 = when-match Ok v if v > 100 = Ok 50 do
    v
else when-match Ok v if v > 10 = Ok 50 do
    v + 1
else
    0
end

mut side = 0
when-match Ok v = Ok 4 do
    side := v
end
when-match Ok v = Err "x" do
    side := 999
end

[r1, r2, r3, r4, r5, r6, r7, side]
"#,
        )
        .expect("`when-match` macro forms must compile and evaluate cleanly");
    assert_eq!(when_match_out, vec![36, -1, 17, 5, 25, 0, 51, 4]);

    // 4. `when-pipe` (`cond->>`): evaluates init once, skips disabled steps, preserves hygiene.
    let when_pipe_out: (Vec<i64>, i64, i64, Vec<i64>) = Host::sandbox(100_000)
        .eval_str_as(
            r#"
mut init-calls = 0
mut skipped-calls = 0
make-xs = -> do
    init-calls := init-calls + 1
    [1, 2, 3, 4, 5, 6]
end

;; Outer variable named `__wp` must never be captured by `when-pipe` hygiene.
__wp = 100
res = when-pipe (make-xs ()) do
    | true  -> filter is-even
    | false -> xs -> do
        skipped-calls := skipped-calls + 1
        xs
    end
    | any (x -> x > 3) [1, 4] -> map (n -> n + __wp)
    | true  -> take 2
end

;; Empty clause list evaluates initial expression directly.
untouched = when-pipe [9, 8] do end

(res, init-calls, skipped-calls, untouched)
"#,
        )
        .expect("`when-pipe` macro must evaluate init once, skip false steps, and preserve hygiene");
    assert_eq!(when_pipe_out, (vec![102, 104], 1, 0, vec![9, 8]));

    // 5. `|?>` optional pipeline and `some-pipe` (`some->>`).
    let opt_pipe_out: ((String, String), Option<i64>, Option<i64>, Option<String>) = Host::sandbox(100_000)
        .eval_str_as(
            r#"
strip-https = s -> if str-starts-with "https://" s do Some (str-slice 8 (str-len s) s) else None end
cfg = { :db { :host "https://kikko.local", :port "5432" } }
host-ok = cfg
    |> :db
    |?> :host
    |?> strip-https
    |> option-or "localhost"

host-miss = { :db { :port "5432" } }
    |> :db
    |?> :host
    |?> strip-https
    |> option-or "localhost"

;; Short-circuiting: RHS is never evaluated on `None`.
short-circuited = None |?> (_ -> raise :should/never-run ())

chain-some = some-pipe (Some 5) do
    | n -> Some (n * 2)
    | n -> if n > 5 do Some (n + 1) else None end
end

pipe-macro = some-pipe (map-get :db cfg) do
    :host
    strip-https
end

((host-ok, host-miss), short-circuited, chain-some, pipe-macro)
"#,
        )
        .expect("`|?>` and `some-pipe` must typecheck and short-circuit cleanly");
    assert_eq!(
        opt_pipe_out,
        (
            ("kikko.local".to_string(), "localhost".to_string()),
            None,
            Some(11),
            Some("kikko.local".to_string()),
        )
    );

    // Asymmetric whitespace around `|?>` must be rejected at parse time.
    assert!(
        Host::sandbox(50_000)
            .eval_str("Some 1 |?>Some")
            .is_err(),
        "asymmetric whitespace `a |?>b` must be rejected"
    );
    assert!(
        Host::sandbox(50_000)
            .eval_str("Some 1|?> Some")
            .is_err(),
        "asymmetric whitespace `a|?> b` must be rejected"
    );

    // 6. `tap` emits advisory `:tap/value` warning and returns value unchanged.
    let tap_script = r#"
collect-warnings (-> [1, 2, 3] |> map inc |> tap |> filter is-even |> tap |> sum)
"#;
    let tap_val = Host::sandbox(100_000)
        .eval_str(tap_script)
        .expect("`tap` with `collect-warnings` must succeed");
    assert_eq!(
        tap_val,
        Data::tuple(vec![
            Data::Integer(6),
            Data::list(vec![
                Data::tuple(vec![
                    Data::keyword("tap/value"),
                    Data::list(vec![Data::Integer(2), Data::Integer(3), Data::Integer(4)]),
                ]),
                Data::tuple(vec![
                    Data::keyword("tap/value"),
                    Data::list(vec![Data::Integer(2), Data::Integer(4)]),
                ]),
            ]),
        ])
    );

    // Host `on_warning` observes `:tap/value` via Wave 2 `condition_payload_as`.
    let mut tapped: Vec<Vec<i64>> = Vec::new();
    let mut tap_host = Host::sandbox(100_000).on_warning(|eff| {
        if let Some(xs) = eff.condition_payload_as::<Vec<i64>>("tap/value") {
            tapped.push(xs);
        }
        Ok(ResumeSignal::value(()))
    });
    let host_tap_sum: i64 = tap_host
        .eval_str_as("[10, 20] |> tap |> sum")
        .expect("host `on_warning` must handle `tap` cleanly");
    drop(tap_host);
    assert_eq!(host_tap_sum, 30);
    assert_eq!(tapped, vec![vec![10, 20]]);
}

#[test]
fn wave3_clojure_collection_helpers_and_into() {
    // 1. Sequence & map helpers: zip, zip-with, transpose, map-zip, frequencies,
    //    group-by, index-by, merge-with, update-keys, update-vals, partition,
    //    partition-all, dedupe, distinct, keep, some, select-keys, map-dissoc,
    //    dissoc-keys, rename-keys, set-union, set-intersect, set-diff, set-is-subset.
    let script = r#"
record User = { id :: Int, name :: String }

z1 = zip [1, 2, 3] ["a", "b"]
z2 = zip-with (a b -> a + b) [1, 2, 3] [10, 20]
tr1 = transpose [[1, 2, 3], [4, 5, 6]]
tr2 = transpose [[1, 2, 3], [4, 5]]
tr3 = transpose ([] :: List[List[Int]])
mz = map-zip [:a, :b, :c] [1, 2]

freq = frequencies [:a, :b, :a, :c, :a]
grp = [1, 2, 3, 4, 5] |> group-by is-even
idx = [User { id = 1, name = "ada" }, User { id = 2, name = "grace" }] |> index-by .id

;; Non-commutative `merge-with` verifies `combine existing incoming` order (`base |> merge-with f override`).
mw = { :a [1], :b [2] } |> merge-with (old new -> old ++ new) { :a [9], :c [3] }
uk = { "a" 1, "b" 2 } |> update-keys (s -> "k-" ~ s)
uv = { :a 1, :b 2 } |> update-vals (n -> n * 10)

p1 = partition 2 [1, 2, 3, 4, 5]
p2 = partition-all 2 [1, 2, 3, 4, 5]
p0 = partition 0 [1, 2, 3]
dd = dedupe [1, 1, 2, 2, 2, 1, 3, 3]
ds = distinct [3, 1, 2, 1, 3, 4, 2]
kp = keep (n -> if is-even n do Some (n * 10) else None end) [1, 2, 3, 4]
sm1 = [{ :a 1 }, { :b 2 }, { :b 9 }] |> some :b
sm2 = [{ :a 1 }] |> some :z

sk = { :a 1, :b 2, :c 3 } |> select-keys [:a, :c, :missing]
di = { :a 1, :b 2, :c 3 } |> map-dissoc :b
dk = { :a 1, :b 2, :c 3 } |> dissoc-keys [:a, :c]
;; Swap test for `rename-keys`: `:a` and `:b` swap cleanly without clobbering.
rk = { :a 1, :b 2, :c 3 } |> rename-keys { :a :b, :b :a, :missing :z }

su = #{1, 2} |> set-union #{2, 3}
si = #{1, 2, 3} |> set-intersect #{2, 3, 4}
sd = #{1, 2, 3} |> set-diff #{2}
ss1 = #{1, 2} |> set-is-subset #{1, 2, 3}
ss2 = #{1, 4} |> set-is-subset #{1, 2, 3}

assert-eq z1 [(1, "a"), (2, "b")]
assert-eq z2 [11, 22]
assert-eq tr1 [[1, 4], [2, 5], [3, 6]]
assert-eq tr2 [[1, 4], [2, 5]]
assert-eq tr3 []
assert-eq mz { :a 1, :b 2 }
assert-eq freq { :a 3, :b 1, :c 1 }
assert-eq grp { false [1, 3, 5], true [2, 4] }
assert-eq (map-get 2 idx |> map-option .name) (Some "grace")
assert-eq mw { :a [1, 9], :b [2], :c [3] }
assert-eq uk { "k-a" 1, "k-b" 2 }
assert-eq uv { :a 10, :b 20 }
assert-eq p1 [[1, 2], [3, 4]]
assert-eq p2 [[1, 2], [3, 4], [5]]
assert-eq p0 []
assert-eq dd [1, 2, 1, 3]
assert-eq ds [3, 1, 2, 4]
assert-eq kp [20, 40]
assert-eq sm1 (Some 2)
assert-eq sm2 None
assert-eq sk { :a 1, :c 3 }
assert-eq di { :a 1, :c 3 }
assert-eq dk { :b 2 }
assert-eq rk { :a 2, :b 1, :c 3 }
assert-eq su #{1, 2, 3}
assert-eq si #{2, 3}
assert-eq sd #{1, 3}
assert-eq ss1 true
assert-eq ss2 false
true
"#;
    let ok: bool = Host::sandbox(500_000)
        .eval_str_as(script)
        .expect("all Wave 3 collection helpers must pass");
    assert!(ok);

    // 2. Polymorphic `into` across all 7 built-in impls + custom user `impl Into`.
    let into_script = r#"
record Bag[a] = { items :: List[a] }
impl Into for [Bag[a], List[a]] do
    into = bag xs -> Bag { items = bag.items ++ xs }
end

l1 = [3, 4] |> into [1, 2]
l2 = #{3, 1, 2} |> into [0]
l3 = { :a 1, :b 2 } |> into []
s1 = [1, 2, 1, 3] |> into #{}
s2 = #{2, 3} |> into #{1, 2}
m1 = [(:a, 1), (:b, 2)] |> into {}
m2 = { :b 20, :c 3 } |> into { :a 1, :b 2 }
b1 = [10, 20] |> into (Bag { items = [1] })

assert-eq l1 [1, 2, 3, 4]
assert-eq l2 [0, 1, 2, 3]
assert-eq l3 [(:a, 1), (:b, 2)]
assert-eq s1 #{1, 2, 3}
assert-eq s2 #{1, 2, 3}
assert-eq m1 { :a 1, :b 2 }
assert-eq m2 { :a 1, :b 20, :c 3 }
assert-eq b1.items [1, 10, 20]
true
"#;
    let into_ok: bool = Host::sandbox(200_000)
        .eval_str_as(into_script)
        .expect("`into` trait impls (built-in + custom) must pass");
    assert!(into_ok);

    // 3. `get-in`, `assoc-in`, `update-in`, and `deep-merge` from prelude & `std.map`.
    let nested_script = r#"
use std.map.{ get-in as m-get-in, deep-merge as m-deep-merge }

base :: Map[Keyword, Map[Keyword, String | Int] | Bool] = { :db { :host "localhost", :port 5432 }, :debug false }
override = { :db { :port 6432 } }
merged = base |> deep-merge override

assert-eq (get-in [:db, :host] merged) (Some "localhost")
assert-eq (get-in [:db, :port] merged) (Some 6432)
assert-eq (get-in [:debug] merged) (Some false)
assert-eq (m-get-in [:db, :port] merged) (Some 6432)

updated = merged
    |> assoc-in [:db, :host] "db.internal"
    |> update-in [:db, :port] 5432 (p -> match p do | n if is-int n -> n + 1 | _ -> 5432 end)
assert-eq (get-in [:db, :host] updated) (Some "db.internal")
assert-eq (get-in [:db, :port] updated) (Some 6433)

;; Empty-map fast paths and scalar-replaces-map override.
e1 :: Map[Keyword, Int] = {} |> deep-merge { :a 1 }
e2 :: Map[Keyword, Int] = { :a 1 } |> deep-merge {}
ov-scalar = { :a { :x 1 } } |> m-deep-merge { :a "flat" }
assert-eq e1 { :a 1 }
assert-eq e2 { :a 1 }
assert-eq (map-get :a ov-scalar) (Some "flat")
true
"#;
    let nested_ok: bool = Host::sandbox(200_000)
        .eval_str_as(nested_script)
        .expect("prelude and `std.map` nested path + `deep-merge` helpers must pass");
    assert!(nested_ok);

    // Soundness checks on `deep-merge` & shadowed `get-in`:
    assert!(
        Host::sandbox(50_000)
            .eval_str(r#"{ :a 1 } |> deep-merge { "x" 2 }"#)
            .is_err(),
        "`deep-merge` must statically reject mismatched map key types"
    );
    assert!(
        Host::sandbox(50_000)
            .eval_str(
                r#"
get-in = _ _ -> 42
x :: Option[Int] = get-in [:a] { :a 1 }
x
"#,
            )
            .is_err(),
        "local shadowing of `get-in` must never spoof prelude nested-map path typing"
    );

    // Adversarial DoS check: deep nesting (> 256) in `deep-merge` fails cleanly instead of overflowing stack.
    let mut deep_data = Data::Integer(1);
    for _ in 0..270 {
        let mut m = std::collections::BTreeMap::new();
        m.insert(Data::keyword("k"), deep_data);
        deep_data = Data::map(m);
    }
    let deep_merge_fn = Host::sandbox(100_000)
        .eval_str("a -> b -> a |> deep-merge b")
        .expect("deep-merge wrapper closure must compile");
    let partial = Host::sandbox(100_000)
        .call_fn(&deep_merge_fn, deep_data.clone())
        .expect("partial application of deep-merge must succeed");
    let deep_err = Host::sandbox(200_000)
        .call_fn(&partial, deep_data)
        .expect_err("deeply nested > 256 `deep-merge` must fail cleanly");
    assert!(
        deep_err.to_string().contains("maximum nesting depth"),
        "expected depth cap error, got: {}",
        deep_err
    );
}

#[test]
fn wave3_std_spec_validation_and_explain_data() {
    // 1. Standalone `use std.spec.{..}` without explicit `use std.pred.{..}`:
    //    `pred`, `matching`, `~~`, `all-of`, `and-of`, `or-of`, `by`,
    //    `option`, `result`, `list-of`, `list-bounded`, `set-of`, `map-of`,
    //    `tuple2`, `tuple3`, `explain-data`, `explain-str`, `validate`, `assert-valid`.
    let spec_script = r#"
use std.spec.{
    pred, matching, named,
    and-of, all-of, or-of,
    option, result,
    by, prism,
    list-of, list-bounded, set-of, map-of,
    tuple2, tuple3,
    keys, req-key, opt-key, closed-keys,
    is-valid, explain-data, explain-str, validate, assert-valid,
}
use std.pred.{ in-range, matches }

record Server-Cfg = {
    host :: String,
    port :: Int,
    env :: Keyword,
    tags :: List[String],
}

host-spec = matching :net/host "valid hostname" /^<[a..z0..9.-]>+$/
port-spec = matching :net/port "TCP port 1..65535" (in-range 1 65535)
env-spec  = matching :app/env  "deploy env" #{:dev, :staging, :prod}
tag-spec  = pred :app/tag "non-empty tag" (s -> not (str-is-empty s))

;; `impl Accepts for (Spec a, a)` integrates directly with `~~` and `matches`.
assert-eq ("kikko.local" ~~ host-spec) true
assert-eq ("BAD HOST!" ~~ host-spec) false
assert-eq ([80, 0, 443, 70000] |> filter (matches port-spec)) [80, 443]

;; Nominal record validation via `all-of` + `by`.
server-spec = all-of :net/server [
    by :net/host .host host-spec,
    by :net/port .port port-spec,
    by :app/env  .env  env-spec,
    by :app/tags .tags (list-bounded :app/tags 1 (Some 3) tag-spec),
]

good = Server-Cfg { host = "api.kikko.local", port = 8443, env = :prod, tags = ["edge", "tls"] }
bad  = Server-Cfg { host = "INVALID!", port = -1, env = :canary, tags = ["ok", ""] }

assert-eq (is-valid server-spec good) true
assert-eq (explain-str server-spec good) "Success"
assert-eq (is-ok (validate server-spec good)) true
assert-eq (is-valid server-spec bad) false

bad-report = match explain-data server-spec bad do
    | Some r -> r
    | None -> raise :test/expected-report ()
end
assert-eq bad-report.spec :net/server
;; 4 failures: bad host, bad port, bad env, empty tag at index 1.
assert-eq (count bad-report.problems) 4
bad-str = explain-str server-spec bad
assert (str-contains ":net/host" bad-str) "explain-str must mention :net/host"
assert (str-contains "[1]" bad-str) "explain-str must mention list index [1]"

;; `and-of` short-circuits; `or-of` checks tagged branches.
pos-even = and-of :num/pos-even [
    pred :num/pos "positive" (n -> n > 0),
    pred :num/even "even" is-even,
]
assert-eq (is-valid pos-even 4) true
neg-odd-probs = match explain-data pos-even (-3) do
    | Some r -> count r.problems
    | None -> 0
end
assert-eq neg-odd-probs 1

port-or-zero = or-of :net/port-or-off [
    (:disabled, pred :num/zero "zero" (n -> n == 0)),
    (:enabled, port-spec),
]
assert-eq (is-valid port-or-zero 0) true
assert-eq (is-valid port-or-zero 8080) true
assert-eq (is-valid port-or-zero (-5)) false

;; `option`, `result`, `set-of`, `map-of`, `tuple2`, `tuple3`, `named`.
assert-eq (is-valid (option port-spec) None) true
assert-eq (is-valid (option port-spec) (Some 80)) true
assert-eq (is-valid (option port-spec) (Some 0)) false
assert-eq (is-valid (result port-spec tag-spec) (Ok 443)) true
assert-eq (is-valid (result port-spec tag-spec) (Err "")) false
assert-eq (is-valid (set-of :net/ports port-spec) #{80, 443}) true
assert-eq (is-valid (set-of :net/ports port-spec) #{80, 0}) false
assert-eq (is-valid (map-of :app/headers tag-spec tag-spec) { "x-id" "1" }) true
assert-eq (is-valid (tuple2 :app/pair host-spec port-spec) ("a.local", 80)) true
assert-eq (is-valid (tuple3 :app/triple host-spec port-spec env-spec) ("a.local", 80, :dev)) true
assert-eq (is-valid (named :custom/port port-spec) 80) true

;; Data-driven `keys` (Clojure `s/keys`) with `prism` on heterogeneous maps.
as-str :: (String | Int | Bool) -> Option[String]
as-str = x -> if is-string x do Some x else None end
as-int :: (String | Int | Bool) -> Option[Int]
as-int = x -> if is-int x do Some x else None end
as-bool :: (String | Int | Bool) -> Option[Bool]
as-bool = x -> if is-bool x do Some x else None end

db-keys-spec = keys :db/config (Keys-Spec {
    req = [:db/host, :db/port],
    opt = [:db/tls],
    specs = {
        :db/host (prism :db/host "String" as-str host-spec),
        :db/port (prism :db/port "Int" as-int port-spec),
        :db/tls  (prism :db/tls  "Bool" as-bool (pred :db/tls-flag "bool" (_ -> true))),
    },
    closed = true,
})

valid-db :: Map[Keyword, String | Int | Bool] = { :db/host "db.local", :db/port 5432, :db/tls true }
bad-db   :: Map[Keyword, String | Int | Bool] = { :db/host "db.local", :db/extra 1 }
assert-eq (is-valid db-keys-spec valid-db) true
bad-db-report = match explain-data db-keys-spec bad-db do
    | Some r -> r
    | None -> raise :test/expected-db-report ()
end
;; Missing `:db/port` + unknown `:db/extra`.
assert-eq (count bad-db-report.problems) 2

;; Composable `req-key`, `opt-key`, `closed-keys` + `assert-valid` restart recovery.
mini-spec = all-of :mini/cfg [
    req-key :port port-spec,
    opt-key :backup port-spec,
    closed-keys [:port, :backup],
]
assert-eq (is-valid mini-spec { :port 80 }) true
assert-eq (is-valid mini-spec { :port 80, :rogue 1 }) false

recovered = do
    on-raise do
        | (:std.spec/invalid, report) if is-record report -> do
            match map-get "spec" (record-to-map report) do
                | Some :net/port -> ()
                | _              -> assert false "expected :net/port"
            end
            8080
        end
    end
    assert-valid port-spec (-9)
end
assert-eq recovered 8080
true
"#;
    let spec_ok: bool = Host::sandbox(1_000_000)
        .eval_str_as(spec_script)
        .expect("`std.spec` validation, explain-data, prisms, keys, and restarts must pass");
    assert!(spec_ok);

    // 2. `std.spec` works cleanly without importing `std.pred` at all (direct `val ~~ spec`).
    let standalone_ok: bool = Host::sandbox(200_000)
        .eval_str_as(
            r#"
use std.spec.{ pred, from-regex, one-of, in-range }
pos  = pred :n/pos "positive" (n -> n > 0)
word = from-regex :s/word "lowercase word" /^<[a..z]>+$/
env  = one-of :app/env "env" #{:dev, :prod}
port = in-range :net/port "port" 1 65535
(7 ~~ pos)
    and not (0 ~~ pos)
    and ("kikko" ~~ word)
    and not ("123" ~~ word)
    and (:prod ~~ env)
    and (443 ~~ port)
    and not (0 ~~ port)
"#,
        )
        .expect("standalone `use std.spec` without `std.pred` must resolve `~~` and built-in specs");
    assert!(standalone_ok);

    // 3. `std.spec` works inside REPL `Session` lazy-loading and multi-file `Module`.
    let mut sess = Session::new();
    sess.eval_str(r#"use std.spec.{ pred, is-valid }"#)
        .expect("Session must lazily load `std.spec`");
    let sess_res = sess
        .eval_str(r#"is-valid (pred :k/ok "ok" (n -> n == 7)) 7"#)
        .expect("Session must evaluate `std.spec` expressions");
    assert_eq!(sess_res, Data::Boolean(true));

    let child_src = Source::new(
        r#"
use std.spec.{ pred, is-valid }
@pub { check-pos }
check-pos = n -> is-valid (pred :m/pos "pos" (x -> x > 0)) n
"#,
        Path::new("src/validator.kk"),
    );
    let root_src = Source::new(
        r#"
use validator.{ check-pos }
(check-pos 5, check-pos (-1))
"#,
        Path::new("src/main.kk"),
    );
    let mod_tree = Module::from_parts(root_src, vec![Module::from_parts(child_src, vec![])]);
    let mod_out: (bool, bool) = Host::sandbox(200_000)
        .eval_module_as(&mod_tree)
        .expect("multi-file module using `std.spec` must compile and run cleanly");
    assert_eq!(mod_out, (true, false));
}

#[test]
fn wave3_hygiene_check_lsp_doc_fmt_and_diagnostics() {
    // 1. Formatter semantic equivalence + idempotency on Wave 3 syntax (`|?>`, macros, `std.spec`).
    let sample = r#"
use std.spec.{ pred, is-valid }

;;; Checks whether a config map contains a valid port.
check-cfg = cfg -> do
    port-spec = pred :net/port "positive port" (n -> n > 0)
    cfg
        |> :db
        |?> :port
        |> map-option (p -> is-valid port-spec p)
        |> option-or false
end

val = when-pipe [1, 2, 3, 4] do
    | true -> filter is-even
    | true -> map inc
end

(check-cfg { :db { :port 5432 } }, val)
"#;
    let formatted1 = format_source(sample).expect("Wave 3 sample must format cleanly");
    let formatted2 = format_source(&formatted1).expect("formatted Wave 3 sample must re-format");
    assert_eq!(formatted1, formatted2, "Wave 3 formatter output must be idempotent");

    let eval_orig = Host::sandbox(200_000)
        .eval_str(sample)
        .expect("original sample must evaluate");
    let eval_fmt = Host::sandbox(200_000)
        .eval_str(&formatted1)
        .expect("formatted sample must evaluate");
    assert_eq!(eval_orig, eval_fmt, "formatter must preserve exact runtime semantics");

    // 2. LSP `analyze_document` returns zero diagnostics and populated symbols/hovers on Wave 3 code.
    let analysis = analyze_document(Source::new(sample, Path::new("src/sample.kk")));
    assert!(
        analysis.diagnostics.is_empty(),
        "LSP analyze_document must report zero diagnostics on valid Wave 3 code, got: {:?}",
        analysis.diagnostics
    );
    assert!(
        analysis.symbols.iter().any(|s| s.name == "check-cfg"),
        "LSP document symbols must include `check-cfg`"
    );

    // 3. `kk doc` (`extract_module_doc`) cleanly extracts doc comments from a Wave 3 module.
    let doc_mod = r#"
;;;; Sample configuration validator module using `std.spec` and Wave 3 macros.

use std.spec.{ pred, is-valid }

@pub { check-port }

;;; Validates that `port` lies in the TCP user-port range.
check-port :: Int -> Bool
check-port = port -> is-valid (pred :net/port "valid port" (p -> p > 0)) port
"#;
    let mod_doc = extract_module_doc(Source::new(doc_mod, Path::new("src/validator.kk")));
    assert!(
        mod_doc.symbols.iter().any(|it| it.name == "check-port"),
        "`kk doc` must extract public documented `check-port`, got: {:?}",
        mod_doc.symbols.iter().map(|s| &s.name).collect::<Vec<_>>()
    );

    // 4. Buggy Wave 3 scripts produce clean, non-panicking LSP diagnostics.
    let buggy_cases = [
        ("bad-if-let", "if-let x = 42 do x else 0 end"),
        ("bad-if-let-syntax", "if-let x do 1 else 2 end"),
        ("bad-when-pipe", "when-pipe [1, 2] do | true end"),
        ("bad-some-pipe", "some-pipe 42 do :a end"),
        ("bad-opt-pipe-spacing", "Some 1 |?>Some"),
        ("bad-opt-pipe-type", "42 |?> (x -> Some x)"),
        ("bad-deep-merge-keys", r#"{ :a 1 } |> deep-merge { "x" 2 }"#),
        ("bad-spec-type", "use std.spec.{ pred, is-valid }\nis-valid (pred :n/pos \"p\" (n -> n > 0)) \"str\""),
    ];
    for (label, buggy) in buggy_cases {
        let diag_analysis = analyze_document(Source::new(buggy, Path::new("src/buggy.kk")));
        assert!(
            !diag_analysis.diagnostics.is_empty(),
            "buggy Wave 3 script `{}` must produce an LSP diagnostic",
            label
        );
    }
}

#[test]
fn wave3_r1_c1_deep_merge_type_soundness() {
    // 1. Equal union of distinct map types must widen inner map values across the cross-product,
    //    never short-circuiting to `Map Keyword (Map Keyword Int | Map Keyword String)`.
    let ok_widened: bool = Host::sandbox(200_000)
        .eval_str_as(
            r#"
a :: Map[Keyword, Map[Keyword, Int] | Map[Keyword, String]] = { :x { :k1 1 } }
b :: Map[Keyword, Map[Keyword, Int] | Map[Keyword, String]] = { :x { :k2 "boom" } }
c :: Map[Keyword, Map[Keyword, Int | String]] = a |> deep-merge b
inner = option-or {} (map-get :x c)
k1-ok = match map-get :k1 inner do
    | Some v -> match v do
        | n if is-int n -> n == 1
        | _ -> false
    end
    | None -> false
end
k2-ok = match map-get :k2 inner do
    | Some v -> match v do
        | s if is-string s -> s == "boom"
        | _ -> false
    end
    | None -> false
end
k1-ok and k2-ok
"#,
        )
        .expect("direct deep-merge of map unions must infer the sound merged map type");
    assert!(ok_widened);

    // Assigning the merged result back to the unsound union-of-maps type must be rejected.
    let err_equal_val_union = Host::sandbox(200_000).eval_str(
        r#"
a :: Map[Keyword, Map[Keyword, Int] | Map[Keyword, String]] = { :x { :k1 1 } }
b :: Map[Keyword, Map[Keyword, Int] | Map[Keyword, String]] = { :x { :k2 "boom" } }
c :: Map[Keyword, Map[Keyword, Int] | Map[Keyword, String]] = a |> deep-merge b
c
"#,
    );
    assert!(
        err_equal_val_union.is_err(),
        "deep-merge must reject unsound `Map[Keyword, Map[Keyword, Int] | Map[Keyword, String]]` result type"
    );

    // Mismatched inner key types in equal union must also widen inner keys, not stay closed.
    let err_equal_key_union = Host::sandbox(200_000).eval_str(
        r#"
a :: Map[Keyword, Map[Keyword, Int] | Map[String, Int]] = { :x { :k1 1 } }
b :: Map[Keyword, Map[Keyword, Int] | Map[String, Int]] = { :x { "k2" 2 } }
c :: Map[Keyword, Map[Keyword, Int] | Map[String, Int]] = a |> deep-merge b
c
"#,
    );
    assert!(
        err_equal_key_union.is_err(),
        "deep-merge must reject unsound `Map Keyword (Map Keyword Int | Map String Int)` result type"
    );

    // 2. Partial application and polymorphic wrappers must enforce `DeepMergeClosed`.
    let err_partial = Host::sandbox(200_000).eval_str(
        r#"
f = deep-merge { :db { :host "boom" } }
f { :db { :port 5432 } }
"#,
    );
    assert!(
        err_partial.is_err(),
        "partially applied `deep-merge` must reject mismatched inner map value types"
    );

    let err_poly_wrap = Host::sandbox(200_000).eval_str(
        r#"
wrap = x y -> { :db x } |> deep-merge { :db y }
wrap { :k1 1 } { :k2 "boom" }
"#,
    );
    assert!(
        err_poly_wrap.is_err(),
        "polymorphic `deep-merge` wrapper must reject mismatched inner map value types"
    );

    let err_poly_union = Host::sandbox(200_000).eval_str(
        r#"
wrap = x y -> { :db x } |> deep-merge { :db y }
u1 :: (Map[Keyword, Int] | Map[Keyword, String]) = { :k1 1 }
u2 :: (Map[Keyword, Int] | Map[Keyword, String]) = { :k2 "boom" }
wrap u1 u2
"#,
    );
    assert!(
        err_poly_union.is_err(),
        "polymorphic `deep-merge` wrapper must reject union of distinct map types"
    );

    // Homogeneous polymorphic wrapper instantiation remains sound and ergonomic.
    let ok_poly_homog: i64 = Host::sandbox(200_000)
        .eval_str_as(
            r#"
wrap = x y -> { :db x } |> deep-merge { :db y }
res = wrap { :k1 1 } { :k2 2 }
get-in [:db, :k1] res |> map-option (a -> a + option-or 0 (get-in [:db, :k2] res)) |> option-or 0
"#,
        )
        .expect("homogeneous polymorphic `deep-merge` wrapper must succeed");
    assert_eq!(ok_poly_homog, 3);

    // 3. Constructorless opaque contract wrapping a Map is rejected at parse time;
    //    explicit opaque ADT / opaque record values are atomic overrides in `deep-merge`.
    let err_map_contract = Host::sandbox(200_000)
        .eval_str(
            r#"
opaque type Single-Map = Map[Keyword, Int] where m -> map-count m == 1
0
"#,
        )
        .expect_err("constructorless opaque type contract must be rejected");
    let contract_msg = format!("{err_map_contract:?}");
    assert!(
        contract_msg.contains("must declare at least one `|` constructor"),
        "expected explicit constructor parse error, got: {contract_msg}"
    );

    // Non-map opaque record contracts (atomic override) widen cleanly in `deep-merge`.
    let ok_scalar_contract: bool = Host::sandbox(200_000)
        .eval_str_as(
            r#"
opaque record Port = { value :: Int } where p -> p.value > 0
p :: Port = Port { value = 80 }
m = { :port p } |> deep-merge { :host "localhost" }
map-count m == 2
"#,
        )
        .expect("opaque record contract values in `deep-merge` must work cleanly");
    assert!(ok_scalar_contract);
}

#[test]
fn wave3_r1_c2_deep_merge_dag_step_budget_enforced() {
    // 1. 25-level shared binary DAG (depth 25 < static limit 32, `2^25` = 33.5M nodes at runtime).
    //    Step-budget ONLY (no memory budget) must abort promptly inside `Builtin::MapDeepMerge`.
    let mut script25 = String::from("m0 = { :a 1 }\n");
    for i in 1..=25 {
        script25.push_str(&format!("m{i} = {{ :l m{prev}, :r m{prev} }}\n", prev = i - 1));
    }
    script25.push_str("m25 |> deep-merge m25\n");

    let err = Host::new()
        .with_step_budget(10_000)
        .eval_str(&script25)
        .expect_err("shared-DAG `deep-merge` must hit step budget instead of hanging");
    let msg = format!("{err:?}");
    assert!(
        msg.contains("StepBudget") || msg.contains("step budget") || msg.contains("budget"),
        "expected step-budget error on shared-DAG deep-merge, got: {msg}"
    );

    // 2. 35-level nested map type exceeds C1 static depth limit (32) and fails closed at compile time.
    let mut script35 = String::from("m0 = { :a 1 }\n");
    for i in 1..=35 {
        script35.push_str(&format!("m{i} = {{ :l m{prev}, :r m{prev} }}\n", prev = i - 1));
    }
    script35.push_str("m35 |> deep-merge m35\n");
    let err35 = Host::new()
        .with_step_budget(10_000)
        .eval_str(&script35)
        .expect_err("35-level nested map type must fail closed at compile time");
    let msg35 = format!("{err35:?}");
    assert!(
        msg35.contains("depth limit"),
        "expected static depth limit error on 35-level nested map type, got: {msg35}"
    );
}

#[test]
fn wave3_r1_h1_into_standalone_empty_targets_and_m1_smartmatch() {
    let ok: bool = Host::sandbox(500_000)
        .eval_str_as(
            r#"
use std.spec.{ pred, option, result, list-of, set-of, map-of, in-range }

;; H1: Standalone empty-collection targets in `into` without downstream unification.
s1 = [1, 2, 1] |> into #{}
assert-eq (set-count s1) 2
assert-eq ([1, 2, 1] |> into #{} |> set-count) 2
assert-eq ([(:a, 1), (:b, 2)] |> into {} |> map-count) 2
assert-eq ({ :a 1, :b 2 } |> into [] |> count) 2
assert-eq ([] |> into [1, 2] |> count) 2
assert-eq ([1, 2, 1] |> into #{} |> into [] |> count) 2

;; Polymorphic wrapper calling `into #{}` with a concrete list head preserves polymorphism.
dedup-set = x -> [x] |> into #{}
assert-eq (set-count (dedup-set 1)) 1
assert-eq (set-count (dedup-set "hi")) 1

;; M1: Smartmatch `~~` with polymorphic/empty LHS values and nested vars in `pat`.
port-spec = in-range :net/port "port" 1 65535
tag-spec  = pred :app/tag "tag" (s -> not (str-is-empty s))

assert-eq (None ~~ (option port-spec)) true
assert-eq ([] ~~ (list-of :net/ports port-spec)) true
assert-eq (#{} ~~ (set-of :net/ports port-spec)) true
assert-eq ({} ~~ (map-of :app/h tag-spec port-spec)) true
assert-eq (Ok 443 ~~ (result port-spec tag-spec)) true
assert-eq (Some 1 ~~ (option (pred :k/ok "ok" (_ -> true)))) true
true
"#,
        )
        .expect("H1 standalone empty `into` and M1 polymorphic `~~` specs must all compile and pass");
    assert!(ok);

    // Top-level `[1, 2, 1] |> into #{}` must resolve to concrete `Set Int`.
    let analysis = analyze_document(Source::new(
        "res = [1, 2, 1] |> into #{}\nres",
        Path::new("src/into_check.kk"),
    ));
    assert!(
        analysis.diagnostics.is_empty(),
        "standalone `into #{{}}` must have zero diagnostics, got: {:?}",
        analysis.diagnostics
    );
    let res_sym = analysis
        .symbols
        .iter()
        .find(|s| s.name == "res")
        .expect("symbol `res` must be present");
    assert_eq!(res_sym.detail.as_deref(), Some("Set[Int]"));
}

#[test]
fn wave3_r1_h2_macro_boundaries_pipelines_and_nesting() {
    let ok: bool = Host::sandbox(500_000)
        .eval_str_as(
            r#"
;; 1. Discarded / non-taken branches must NEVER execute trailing `|>` pipelines.
mut ran = false
mark = _ -> do
    ran := true
end
comment 123 |> mark
assert-eq ran false
if-let _ = None do () |> mark end
assert-eq ran false
when-match Ok _ = Err "e" do () |> mark end
assert-eq ran false

;; Matches `if true do 10 else 20 |> inc end` == 10.
assert-eq (if-let p = Some 5 do 10 else 20 |> inc end) 10

;; 2. Idiomatic pipelines inside macro expressions and branches.
cfg-ports = { :port 8080 }
cfg-db = { :db { :host "db.local" } }
assert-eq (if-let p = cfg-ports |> map-get :port do p else 3000 end) 8080
assert-eq (if-let p = map-get :port cfg-ports do p |> inc else 0 end) 8081
assert-eq (when-match Ok v = "42" |> parse-int do v else 0 end) 42
assert-eq (when-pipe [1, 2, 3, 4] |> filter is-even do | true -> map inc end) [3, 5]
assert-eq (when-pipe [1, 2, 3, 4] |> filter is-even do | true -> map inc end |> sum) 8
assert-eq (some-pipe cfg-db |> :db do :host end) (Some "db.local")
assert-eq (some-pipe cfg-db |> :db do :host end |> option-or "none") "db.local"

;; 3. Nested `if-let` / `when-match` inside `if ... do ... else ... end` and `if` conditions.
cond = true
assert-eq (if cond do if-let x = Some 1 do x else 0 end else 99 end) 1
assert-eq (if false do if-let x = Some 1 do x else 0 end else 99 end) 99
assert-eq (if cond do when-match Ok x = Ok 1 do x else 0 end else 99 end) 1
assert-eq (if false do when-match Ok x = Ok 1 do x else 0 end else 99 end) 99
assert-eq (if if-let x = Some true do x else false end do 1 else 2 end) 1
assert-eq (if if-let x = Some false do x else true end do 1 else 2 end) 2
assert-eq (if (if-let _ = Some 1 do () end) == () do 1 else 2 end) 1

;; 4. Optional-`else` `do ... end` nested inside an outer `if-let` / `when-match` scrutinee.
assert-eq (if-let x = if-let _ = Some 1 do () end |> (_ -> Some 7) do x else 0 end) 7
assert-eq (when-match Some x = when-match Some _ = Some 1 do () end |> (_ -> Some 8) do x else 0 end) 8
assert-eq (if-let x = if-let y = Some 1 do Some y else None end do x else 0 end) 1
assert-eq (when-match Some x = when-match Some y = Some 7 do Some (y + 1) else None end do x else 0 end) 8
;; 5. Mixed `if` / `if-let` / `when-match` chains sharing ONE closing `end`.
assert-eq (if false do 1 else if-let x = None do x else when-match Ok v = Ok 42 do v else 0 end) 42
assert-eq (if-let x = None do x else if true do 77 else 0 end) 77
true
"#,
        )
        .expect("all H2 macro boundary, pipeline, and nesting cases must compile and pass");
    assert!(ok);
}

#[test]
fn wave3_r1_h3_union_and_intersection_trait_coherence_and_matching() {
    // 1. Coherence must reject overlapping `(Int | a)` vs `(Bool | Int)` (reached via aliases).
    let overlap_union = Host::sandbox(200_000).eval_str(
        r#"
type Int-Or[a] = Int | a
type Bool-Or-Int = Bool | Int
trait Tag[a] = do tag :: a -> String end
impl Tag for Int-Or[a] do tag = _ -> "first" end
impl Tag for Bool-Or-Int do tag = _ -> "second" end
()
"#,
    );
    assert!(
        overlap_union.is_err(),
        "coherence must reject overlapping `impl Tag for (Int | a)` and `impl Tag for (Bool | Int)`"
    );

    // 2. Coherence must reject overlapping `(Int | a)` vs `Int`.
    let overlap_collapsed = Host::sandbox(200_000).eval_str(
        r#"
type Int-Or[a] = Int | a
trait Tag[a] = do tag :: a -> String end
impl Tag for Int-Or[a] do tag = _ -> "first" end
impl Tag for Int do tag = _ -> "second" end
()
"#,
    );
    assert!(
        overlap_collapsed.is_err(),
        "coherence must reject overlapping `impl Tag for (Int | a)` and `impl Tag for Int`"
    );

    // 3. [R14-B-MED-1] Transparent union aliases cannot bypass forbidden `impl` target
    //    validation, while concrete base-type `impl`s remain allowed and unambiguous.
    let union_alias_impl_a = Host::sandbox(200_000).eval_str(
        r#"
type Str-Or[a] = String | a
trait Tag[a] = do tag :: a -> String end
impl Tag for Str-Or[a] do tag = _ -> "has-string" end
()
"#,
    );
    assert!(
        union_alias_impl_a.is_err(),
        "post-expansion validation must reject `impl Tag for Str-Or[a]` (expands to union)"
    );

    let union_alias_impl_b = Host::sandbox(200_000).eval_str(
        r#"
type Int-Or-Str = Int | String
trait Tag2[a] = do tag2 :: a -> String end
impl Tag2 for Int-Or-Str do tag2 = _ -> "union" end
()
"#,
    );
    assert!(
        union_alias_impl_b.is_err(),
        "post-expansion validation must reject `impl Tag2 for Int-Or-Str` (expands to union)"
    );

    let ok: (String, String) = Host::sandbox(200_000)
        .eval_str_as(
            r#"
trait Tag2[a] = do tag2 :: a -> String end
impl Tag2 for Int do tag2 = _ -> "int" end
impl Tag2 for String do tag2 = _ -> "string" end
(tag2 42, tag2 "hi")
"#,
        )
        .expect("concrete base-type impls must succeed");
    assert_eq!(ok, ("int".to_string(), "string".to_string()));
}

#[test]
fn wave3_r1_h4_session_with_prelude_and_sandbox_nested_map_paths() {
    for mut sess in [
        Session::with_prelude().expect("Session::with_prelude must succeed"),
        Session::sandbox().expect("Session::sandbox must succeed"),
    ] {
        let r1 = sess
            .eval_str("get-in [:db, :port] { :db { :port 5432 } } |> map-option inc")
            .expect("prelude `get-in` must infer nested map leaf type in Session");
        assert_eq!(format!("{r1}"), "Some 5433");

        let r2 = sess
            .eval_str("{ :db { :port 5432 } } |> assoc-in [:db, :port] 6432 |> get-in [:db, :port]")
            .expect("prelude `assoc-in` must infer nested map leaf type in Session");
        assert_eq!(format!("{r2}"), "Some 6432");

        let r3 = sess
            .eval_str("{ :db { :port 5432 } } |> update-in [:db, :port] 0 inc |> get-in [:db, :port]")
            .expect("prelude `update-in` must infer nested map leaf type in Session");
        assert_eq!(format!("{r3}"), "Some 5433");

        let r4 = sess
            .eval_str(
                r#"{ :db { :port 5432 } } |> deep-merge { :db { :host "localhost" } } |> get-in [:db, :host]"#,
            )
            .expect("prelude `deep-merge` must infer nested map types in Session");
        assert_eq!(format!("{r4}"), "Some localhost");

        // `use std.map.{ get-in }` in one prompt and across two prompts.
        let r5 = sess
            .eval_str("use std.map.{ get-in }\nget-in [:db, :port] { :db { :port 5432 } } |> map-option inc")
            .expect("`use std.map.{ get-in }` must preserve nested map path typing in Session");
        assert_eq!(format!("{r5}"), "Some 5433");

        let r6 = sess
            .eval_str("get-in [:db, :port] { :db { :port 10 } } |> map-option inc")
            .expect("imported `std.map.get-in` must persist nested map path typing across prompts");
        assert_eq!(format!("{r6}"), "Some 11");

        // Shadowing `get-in` with a user function must NOT trigger std.map special-casing.
        sess.eval_str("get-in = x -> x + 1")
            .expect("user shadowing of `get-in` must succeed");
        let r7 = sess
            .eval_str("get-in 41")
            .expect("shadowed `get-in` must use user function typing");
        assert_eq!(r7, Data::Integer(42));
    }
}

#[test]
fn wave3_r1_m2_opt_pipe_hover_and_l2_spec_and_group_by() {
    // M2: Hovering RHS function `strip-https` in `x |?> strip-https` must report its function
    //     type (`String -> Option String`), not the synthesized call's `Option String`.
    let src_text = r#"strip-https = s -> Some s
res = Some "https://a" |?> strip-https
res
"#;
    let analysis = analyze_document(Source::new(src_text, Path::new("src/opt_hover.kk")));
    assert!(
        analysis.diagnostics.is_empty(),
        "opt_hover sample must have zero diagnostics, got: {:?}",
        analysis.diagnostics
    );
    // 0-based line 1, column of `strip-https` in `res = Some "https://a" |?> strip-https`.
    let line2 = src_text.lines().nth(1).unwrap();
    let col = line2.find("strip-https").unwrap();
    let hover_ty = analysis
        .hover_at(1, col)
        .expect("hover on RHS of `|?>` must be populated");
    assert!(
        hover_ty.contents.contains("->"),
        "hover on `strip-https` in `x |?> strip-https` must report function type, got: {}",
        hover_ty.contents
    );

    // L2: Duplicate `req` keys in `std.spec.keys` emit one problem, and `group-by` scales linearly.
    let ok: bool = Host::sandbox(200_000)
        .eval_str_as(
            r#"
use std.spec.{ keys, explain-data, is-valid }

ks = keys :app/cfg (Keys-Spec { req = [:a, :a], opt = [], specs = {}, closed = false })
assert-eq (is-valid ks {}) false
probs = match explain-data ks {} do
    | Some r -> count r.problems
    | None -> 0
end
assert-eq probs 1

;; `group-by` into a single large bucket runs cleanly within tight step budget.
grouped = group-by (_ -> :all) (range 0 500)
assert-eq (count (map-get-or :all [] grouped)) 500
true
"#,
        )
        .expect("L2 `std.spec.keys` dedup and `group-by` CoW scaling must pass");
    assert!(ok);
}

#[test]
fn wave3_r2_audit_regressions() {
    // R2-H1 Repro 1: `use std.map.{ get-in }` shadowed by `get-in = _ _ -> 42` in the same prompt
    // must NOT leave `"get-in"` in `std_map_path_names` on Prompt 2.
    {
        let mut sess = Session::with_prelude().expect("Session::with_prelude must succeed");
        sess.eval_str("use std.map.{ get-in }\nget-in = _ _ -> 42")
            .expect("same-prompt shadow of imported `get-in` must succeed");
        let err = sess.eval_str(
            "x :: Option[Int] = get-in [:a] { :a 1 }\nmatch x do | Some n -> n + 1 | None -> 0 end",
        );
        assert!(
            err.is_err(),
            "shadowed `get-in` must NOT be statically typed as `Option Int` on Prompt 2"
        );
        let ok_val = sess
            .eval_str("get-in [:a] { :a 1 }")
            .expect("shadowed `get-in` returns its actual Int value");
        assert_eq!(ok_val, Data::Integer(42));
    }

    // R2-H1 Repro 2: Shadowing `std` before `use std.map.{ get-in }` in the same prompt
    // must NOT spoof `std_map_path_names` on Prompt 2.
    {
        let mut sess = Session::with_prelude().expect("Session::with_prelude must succeed");
        sess.eval_str(
            r#"
std = module do
    @pub { map }
    map = module do
        @pub { get-in }
        get-in = _ _ -> 42
    end
end
use std.map.{ get-in }
"#,
        )
        .expect("same-prompt shadow of `std` before `use std.map.{ get-in }` must succeed");
        let err = sess.eval_str(
            "x :: Option[Int] = get-in [:a] { :a 1 }\nmatch x do | Some n -> n + 1 | None -> 0 end",
        );
        assert!(
            err.is_err(),
            "spoofed `std.map.get-in` must NOT be statically typed as `Option Int` on Prompt 2"
        );
        let ok_val = sess
            .eval_str("get-in [:a] { :a 1 }")
            .expect("shadowed `std.map.get-in` returns its actual Int value");
        assert_eq!(ok_val, Data::Integer(42));
    }

    // R2-H2: Adversarial 8-member union overlap check must finish promptly (bounded backtracking)
    // and fail closed rather than hanging for millions of branches.
    let start = std::time::Instant::now();
    let res = Host::sandbox(100_000).eval_str(
        r#"
type U1[a, b, c, d, e, f, g, h] = List[a] | List[b] | List[c] | List[d] | List[e] | List[f] | List[g] | List[h]
type U2[a, b, c, d, e, f, g]   = List[a] | List[b] | List[c] | List[d] | List[e] | List[f] | List[g] | Keyword
trait Boom[a] = do boom :: a -> Int end
impl Boom for U1[a, b, c, d, e, f, g, h] do boom = _ -> 1 end
impl Boom for U2[a, b, c, d, e, f, g]   do boom = _ -> 2 end
()
"#,
    );
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs() < 2,
        "R2-H2 union overlap check must complete promptly via step budget, took {:?}",
        elapsed
    );
    assert!(
        res.is_err(),
        "R2-H2 adversarial 8-member union overlap check must fail closed on budget exhaustion"
    );

    // R2-M1: `if-let` / `when-match` / `when-pipe` with `do ... end` scrutinees and `do ... end` bodies.
    let m1_ok: bool = Host::sandbox(500_000)
        .eval_str_as(
            r#"
assert-eq (if-let x = do Some 1 end do x else 0 end) 1
assert-eq (when-match Ok v = do Ok 1 end do v else 0 end) 1
assert-eq (if-let x = do Some 1 end do x + 1 else 0 end) 2
assert-eq (if if-let x = do Some true end do x else false end do 1 else 2 end) 1
assert-eq (if-let x = if-let y = do Some 1 end do Some y else None end do x else 0 end) 1
assert-eq (if-let x = do Some 1 end |> map-option inc do x else 0 end) 2
assert-eq (when-pipe do [1, 2, 3, 4] end do | true -> filter is-even end) [2, 4]
assert-eq (if if-let _ = Some 1 do () end == () do 1 else 2 end) 1
mut seen = 0
if-let x = do Some 9 end do
    seen := x
end
assert-eq seen 9
true
"#,
        )
        .expect("R2-M1 `do ... end` scrutinees in `if-let`/`when-match`/`when-pipe` must compile and pass");
    assert!(m1_ok);

    // R2-M2: Constructorless opaque alias wrapping a `Map` is rejected at parse time;
    // explicit-constructor `opaque type` ADTs wrapping a `Map` or `Int` stay atomic
    // (never recursively merging inner maps) under `deep-merge`.
    assert!(
        Host::sandbox(200_000)
            .check_str("opaque type Cap-Map = Map[Keyword, Int]\n0\n")
            .is_err(),
        "constructorless opaque type alias wrapping `Map` must be rejected"
    );
    let cap_mod = Source::new(
        r#"
@pub { Cap-Map, single-cap, cap-count, Token, mk-token }
opaque type Cap-Map = | Cap-Map Map[Keyword, Int]
single-cap :: Keyword -> Cap-Map
single-cap = k -> Cap-Map { k 1 }
cap-count :: Cap-Map -> Int
cap-count = c -> match c do | Cap-Map m -> map-count m end

opaque type Token = | Token Int
mk-token :: Int -> Token
mk-token = n -> Token n
"#,
        Path::new("src/cap.kk"),
    );
    let ok_caller = Source::new(
        r#"
use cap.{ single-cap, cap-count, mk-token }
m1 = { :x (single-cap :a) } |> deep-merge { :x (single-cap :b) }
m2 = { :t (mk-token 1) } |> deep-merge { :t (mk-token 2) }
(option-or 0 (map-option cap-count (:x m1)) == 1) and (map-count m2 == 1)
"#,
        Path::new("src/main.kk"),
    );
    let ok_tree = Module::from_parts(ok_caller, vec![Module::from_parts(cap_mod, vec![])]);
    let ok_token: bool = Host::sandbox(200_000)
        .eval_module_as(&ok_tree)
        .expect("explicit-constructor opaque ADTs must override atomically in `deep-merge`");
    assert!(ok_token);
}
