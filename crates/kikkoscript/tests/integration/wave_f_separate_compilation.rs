use kikkoscript::{
    compile_module_with_prelude_cache, Data, Fiber, Host, HostBytecode, Module, ModuleCache, Source,
};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "kk_wave_f_{}_{}_{}_{}",
            label,
            std::process::id(),
            nanos,
            id
        ));
        std::fs::create_dir_all(&path).expect("create temp test dir");
        TempDir { path }
    }

    fn write(&self, rel: &str, content: &str) {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            std::fs::create_dir_all(parent).expect("create parent dirs");
        }
        std::fs::write(&full, content).expect("write module file");
    }

    fn load_module(&self) -> Module {
        Module::new_from_dir(&self.path).expect("load module tree")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn eval_module(dir: &TempDir, cache: &mut ModuleCache) -> Data {
    let module = dir.load_module();
    let (closure, _ty) =
        compile_module_with_prelude_cache(&module, cache).expect("separate compile");
    Fiber::init(closure)
        .with_step_budget(500_000)
        .eval()
        .expect("eval compiled module")
}

#[test]
fn module_cache_hits_misses_and_incremental_leaf_invalidation() {
    let dir = TempDir::new("cache_invalidation");
    dir.write("util.kk", "@pub { tag }\ntag = 'v1'\n");
    dir.write("a.kk", "@pub { base }\nbase = 10\n");
    dir.write("b.kk", "@pub { doubled }\nuse a.{ base }\ndoubled = base * 2\n");
    dir.write(
        "main.kk",
        "use b.{ doubled }\nuse util.{ tag }\n(doubled, tag)\n",
    );

    let mut cache = ModuleCache::new();
    let out1 = eval_module(&dir, &mut cache);
    assert_eq!(out1, Data::tuple(vec![Data::Integer(20), Data::string("v1")]));
    // 3 child modules (`util`, `a`, `b`) compiled cold -> 3 misses, 0 hits.
    assert_eq!(cache.len(), 3);
    assert_eq!(cache.misses(), 3);
    assert_eq!(cache.hits(), 0);

    // Recompile with zero edits -> all 3 child modules hit cache.
    let out2 = eval_module(&dir, &mut cache);
    assert_eq!(out2, out1);
    assert_eq!(cache.len(), 3);
    assert_eq!(cache.misses(), 3);
    assert_eq!(cache.hits(), 3);

    // Edit only `main.kk` -> all 3 child modules still hit cache.
    dir.write(
        "main.kk",
        "use b.{ doubled }\nuse util.{ tag }\n(doubled + 5, tag)\n",
    );
    let out3 = eval_module(&dir, &mut cache);
    assert_eq!(out3, Data::tuple(vec![Data::Integer(25), Data::string("v1")]));
    assert_eq!(cache.len(), 3);
    assert_eq!(cache.misses(), 3);
    assert_eq!(cache.hits(), 6);

    // Edit leaf `a.kk` implementation body while keeping its public interface
    // (`@pub { base }`, `base :: Int`) identical: `a` recompiles, `b` hits via
    // early cutoff (reusing its cached bytecode against `a`'s new `init_lambda`),
    // and unrelated sibling `util` hits the cache.
    dir.write("a.kk", "@pub { base }\nbase = 100\n");
    let out4 = eval_module(&dir, &mut cache);
    assert_eq!(out4, Data::tuple(vec![Data::Integer(205), Data::string("v1")]));
    assert_eq!(cache.len(), 4);
    assert_eq!(cache.misses(), 4);
    assert_eq!(cache.hits(), 8);
    assert_eq!(cache.early_cutoff_hits(), 1);

    // Edit leaf `a.kk` public interface (adding an exported binding changes its
    // `InterfaceHash`): `a` and its dependent `b` both miss and recompile, while
    // unrelated sibling `util` still hits the cache.
    dir.write("a.kk", "@pub { base, bonus }\nbase = 100\nbonus = 7\n");
    let out5 = eval_module(&dir, &mut cache);
    assert_eq!(out5, Data::tuple(vec![Data::Integer(205), Data::string("v1")]));
    assert_eq!(cache.len(), 6);
    assert_eq!(cache.misses(), 6);
    assert_eq!(cache.hits(), 9);
    assert_eq!(cache.early_cutoff_hits(), 1);
}

#[test]
fn arbitrary_depth_nested_module_traits_and_boundary_contracts() {
    let dir = TempDir::new("deep_traits_contracts");
    dir.write(
        "deep.kk",
        r#"
@pub { outer }

outer = module do
    @pub { mid }
    mid = module do
        @pub { inner }
        inner = module do
            @pub { Label, label-of, Positive }

            trait Label[a] = do
                label-of :: a -> String
            end

            impl Label for Int = do
                label-of = n -> "int:" ~ (to-string n)
            end

            type Positive = Int where x -> x > 0
        end
    end
end
"#,
    );
    dir.write(
        "main.kk",
        r#"
use deep.{ outer }
use outer.mid.inner.{ label-of, Positive }

check-pos :: Positive -> String can Condition
check-pos = n -> label-of n

check-pos 7
"#,
    );

    let mut cache = ModuleCache::new();
    let ok = eval_module(&dir, &mut cache);
    assert_eq!(ok, Data::string("int:7"));

    // Boundary contract violation across the 3-level nested module rejects -3 at runtime.
    dir.write(
        "main.kk",
        r#"
use deep.{ outer }
use outer.mid.inner.{ label-of, Positive }

check-pos :: Positive -> String can Condition
check-pos = n -> label-of n

check-pos (-3)
"#,
    );
    let module = dir.load_module();
    let (closure, _) =
        compile_module_with_prelude_cache(&module, &mut cache).expect("typecheck contract");
    let err = Fiber::init(closure)
        .with_step_budget(500_000)
        .eval()
        .expect_err("contract violation must trap at runtime");
    assert!(
        err.kind() == "Contract" || err.kind() == "Condition" || err.kind() == "Unhandled Effect",
        "expected contract trap, got: {:?}",
        err
    );
}

#[test]
fn diamond_effects_unify_and_distinct_same_name_effects_stay_separate() {
    let dir = TempDir::new("diamond_effects");
    dir.write("a.kk", "@pub { Ping }\neffect Ping\n");
    dir.write(
        "b.kk",
        "@pub { call-b }\nuse a.{ Ping }\ncall-b = x -> Ping (x + 1)\n",
    );
    dir.write(
        "c.kk",
        "@pub { call-c }\nuse a.{ Ping }\ncall-c = x -> Ping (x + 10)\n",
    );
    dir.write(
        "main.kk",
        r#"
use a.{ Ping }
use b.{ call-b }
use c.{ call-c }

do
    on-effect k do
        | Ping n -> k.resume (n * 2)
    end
    (call-b 5) + (call-c 5)
end
"#,
    );

    let mut cache = ModuleCache::new();
    // (5 + 1) * 2 + (5 + 10) * 2 = 12 + 30 = 42.
    let val = eval_module(&dir, &mut cache);
    assert_eq!(val, Data::Integer(42));

    // Distinct same-named `effect Ping` in two independent modules must NOT collide.
    let dir2 = TempDir::new("distinct_same_name_effects");
    dir2.write(
        "left.kk",
        "@pub { Ping, fire-left }\neffect Ping\nfire-left = x -> Ping x\n",
    );
    dir2.write(
        "right.kk",
        "@pub { Ping, fire-right }\neffect Ping\nfire-right = x -> Ping x\n",
    );
    dir2.write(
        "main.kk",
        r#"
use left.{ Ping as Left-Ping, fire-left }
use right.{ Ping as Right-Ping, fire-right }

do
    on-effect k do
        | Right-Ping n -> k.resume (n * 100)
    end
    do
        on-effect k do
            | Left-Ping n -> k.resume (n * 10)
        end
        (fire-left 3) + (fire-right 4)
    end
end
"#,
    );

    let mut cache2 = ModuleCache::new();
    // 3 * 10 + 4 * 100 = 430.
    let val2 = eval_module(&dir2, &mut cache2);
    assert_eq!(val2, Data::Integer(430));
}

#[test]
fn diamond_trait_impl_deduplicates_and_conflicting_impls_fail_coherence() {
    let dir = TempDir::new("diamond_traits");
    dir.write(
        "base.kk",
        r#"
@pub { Describe, describe }

trait Describe[a] = do
    describe :: a -> String
end

impl Describe for Int = do
    describe = n -> "n=" ~ (to-string n)
end
"#,
    );
    dir.write("left.kk", "@pub use base.{..}\n");
    dir.write("right.kk", "@pub use base.{..}\n");
    dir.write(
        "main.kk",
        r#"
use left.{..}
use right.{..}

describe 99
"#,
    );

    let mut cache = ModuleCache::new();
    let val = eval_module(&dir, &mut cache);
    assert_eq!(val, Data::string("n=99"));

    // Independent overlapping `impl Describe for Int` in `left` and `right` must be
    // rejected by coherence when `main` imports both.
    let conflict = TempDir::new("conflict_traits");
    conflict.write(
        "base.kk",
        r#"
@pub { Describe, describe }

trait Describe[a] = do
    describe :: a -> String
end
"#,
    );
    conflict.write(
        "left.kk",
        r#"
@pub use base.{..}
impl Describe for Int = do
    describe = _ -> "left"
end
"#,
    );
    conflict.write(
        "right.kk",
        r#"
@pub use base.{..}
impl Describe for Int = do
    describe = _ -> "right"
end
"#,
    );
    conflict.write(
        "main.kk",
        r#"
use left.{..}
use right.{..}

describe 1
"#,
    );

    let mut ccache = ModuleCache::new();
    let module = conflict.load_module();
    let err = compile_module_with_prelude_cache(&module, &mut ccache)
        .expect_err("overlapping impls from distinct origins must fail coherence");
    let msg = format!("{}", err);
    assert!(
        msg.to_lowercase().contains("conflict")
            || msg.to_lowercase().contains("overlap")
            || msg.to_lowercase().contains("duplicate"),
        "expected coherence error, got: {}",
        msg
    );
}

#[test]
fn cross_module_opaque_sealing_for_adt_and_record() {
    let dir = TempDir::new("opaque_sealing");
    dir.write(
        "vault.kk",
        r#"
@pub { Secret-Adt, Secret-Rec, Secret-Port, mk-adt, read-adt, mk-rec, read-rec, mk-port, read-port }

opaque type Secret-Adt = | Boxed Int
opaque record Secret-Rec = { code :: Int }
opaque record Secret-Port = { value :: Int } where p -> p.value > 0

mk-adt = n -> Boxed n
read-adt = x -> match x do
    | Boxed n -> n
end

mk-rec = n -> Secret-Rec { code = n }
read-rec :: Secret-Rec -> Int
read-rec = r -> r.code

mk-port :: Int -> Secret-Port can Condition
mk-port = n -> Secret-Port { value = n }

read-port :: Secret-Port -> Int
read-port = p -> p.value
"#,
    );
    dir.write(
        "main.kk",
        r#"
use vault.{ mk-adt, read-adt, mk-rec, read-rec, mk-port, read-port }

a = mk-adt 10
r = mk-rec 20
p = mk-port 30
(read-adt a) + (read-rec r) + (read-port p)
"#,
    );

    let mut cache = ModuleCache::new();
    let ok = eval_module(&dir, &mut cache);
    assert_eq!(ok, Data::Integer(60));

    // Attempt 1: forge opaque ADT directly by passing a raw Int to `read-adt`.
    dir.write(
        "main.kk",
        "use vault.{ read-adt }\nread-adt 123\n",
    );
    let err_forge = compile_module_with_prelude_cache(&dir.load_module(), &mut cache)
        .expect_err("passing raw Int for opaque ADT must be rejected");
    let _ = err_forge;

    // Attempt 2: read field directly from opaque record outside `vault`.
    dir.write(
        "main.kk",
        "use vault.{ mk-rec }\nr = mk-rec 7\nr.code\n",
    );
    let err_rec = compile_module_with_prelude_cache(&dir.load_module(), &mut cache)
        .expect_err("direct field access on opaque record outside module must be rejected");
    let _ = err_rec;

    // Attempt 3: pattern-match opaque ADT constructor outside `vault`.
    dir.write(
        "main.kk",
        r#"
use vault.{ mk-adt }
match (mk-adt 7) do
    | Boxed n -> n
end
"#,
    );
    let err_adt = compile_module_with_prelude_cache(&dir.load_module(), &mut cache)
        .expect_err("matching opaque ADT constructor outside module must be rejected");
    let _ = err_adt;

    // Attempt 4: forge opaque record with contract outside `vault`.
    dir.write(
        "main.kk",
        "use vault.{ Secret-Port }\nSecret-Port { value = 80 }\n",
    );
    let err_port = compile_module_with_prelude_cache(&dir.load_module(), &mut cache)
        .expect_err("constructing opaque record with contract outside module must be rejected");
    let _ = err_port;
}

#[test]
fn cross_module_std_combinations_and_authentic_std_spans() {
    // Exercise std.fmt + std.pred + std.json + std.map + std.cli + std.os + std.supervisor + std.concurrency
    let src = r#"
use std.fmt.{ to-string }
use std.pred.{ accepts }
use std.json.{ parse-exact, stringify, get-in, as-int }
use std.map.{ get-in as map-get-in }
use std.cli.{ parse-args, has-flag, get-arg }
use std.supervisor.{ supervise, default-opts, child-spec }

parsed = match (parse-exact '{"a":{"b":7}}') do
    | Ok v -> v
    | Err _ -> Json-Null
end
nested = match (get-in ["a", "b"] parsed) do
    | Some j -> as-int j
    | None -> None
end
m-nested = map-get-in [:a, :b] { :a { :b 9 } }
pred-ok = (accepts /^<[a..z]>+$/ "hello") and ("hello" ~~ /^<[a..z]>+$/) and (2 ~~ #{1, 2, 3})
spec = Cmd-Spec (Cmd-Info {
    name = "demo",
    version = "1.0",
    about = "demo",
    flags = [Flag-Spec { name = "verbose", short = Some "v", help = "verbose" }],
    opts = [],
    args = [Arg-Spec { name = "input", required = true, variadic = false, help = "input" }],
    subcommands = [],
    subcommand-required = true,
})
cli-ok = match (parse-args spec ["-v", "pos1"]) do
    | Cli-Ok r -> (has-flag "verbose" r) and (get-arg 0 r == Some "pos1")
    | _ -> false
end
sup-out = supervise default-opts [
    child-spec "w" Temporary (_ -> 42)
]
((to-string 7, nested), (pred-ok, cli-ok), (stringify (Json-Arr [Json-Int 1, Json-Int 2]), sup-out.restarts == 0 and m-nested == Some 9))
"#;
    let out: ((String, Option<i64>), (bool, bool), (String, bool)) = Host::sandbox(5_000_000)
        .eval_str_as(src)
        .expect("std module combination");
    assert_eq!(
        out,
        (
            ("7".to_string(), Some(7)),
            (true, true),
            ("[1,2]".to_string(), true)
        )
    );

    // Verify authentic `<prelude>` spans survive inside cached pre-compiled prelude.
    let err = Host::sandbox(200_000)
        .eval_str(
            r#"
use std.json.{ stringify }
unwrap None
"#,
        )
        .expect_err("unwrap None must fail with a trace");
    let rendered = format!("{}", err);
    assert!(
        rendered.contains("<prelude>"),
        "expected authentic <prelude> span in trace, got: {}",
        rendered
    );
}

#[test]
fn top_level_mut_isolation_across_diamond_and_runs_and_purity_flag() {
    let dir = TempDir::new("mut_isolation");
    dir.write("pure_mod.kk", "@pub { k }\nk = 123\n");
    dir.write(
        "counter.kk",
        r#"
@pub { bump, current }
mut count = 0
bump = _ -> do
    count := count + 1
    count
end
current = _ -> count
"#,
    );
    dir.write(
        "b.kk",
        "@pub { bump-b }\nuse counter.{ bump }\nbump-b = _ -> bump ()\n",
    );
    dir.write(
        "c.kk",
        "@pub { bump-c }\nuse counter.{ bump }\nbump-c = _ -> bump ()\n",
    );
    dir.write(
        "main.kk",
        r#"
use pure_mod.{ k }
use counter.{ current }
use b.{ bump-b }
use c.{ bump-c }

r1 = bump-b ()
r2 = bump-c ()
r3 = current ()
(k, r1, r2, r3)
"#,
    );

    let mut cache = ModuleCache::new();
    let module = dir.load_module();
    let (closure, _) =
        compile_module_with_prelude_cache(&module, &mut cache).expect("compile diamond mut");

    // Verify purity classification in cached `ModuleInterface`s.
    let pure_iface = cache
        .values()
        .find(|m| m.interface.canonical_name == "pure_mod")
        .expect("pure_mod cached");
    assert!(
        pure_iface.interface.is_pure_init,
        "pure_mod must be marked is_pure_init == true"
    );
    let counter_iface = cache
        .values()
        .find(|m| m.interface.canonical_name == "counter")
        .expect("counter cached");
    assert!(
        !counter_iface.interface.is_pure_init,
        "counter with top-level `mut` must be marked is_pure_init == false"
    );

    // Run 1: `counter` initializes ONCE per run and is shared between `b` and `c`.
    let out1 = Fiber::init(closure.clone())
        .with_step_budget(500_000)
        .eval()
        .expect("run 1");
    assert_eq!(
        out1,
        Data::tuple(vec![
            Data::Integer(123),
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(2),
        ])
    );

    // Run 2: fresh Fiber execution starts with a fresh `mut count = 0` (zero state bleed).
    let out2 = Fiber::init(closure)
        .with_step_budget(500_000)
        .eval()
        .expect("run 2");
    assert_eq!(out2, out1);
}

#[test]
fn kkb_v2_round_trip_of_separately_compiled_script_with_std_and_globals() {
    let src = r#"
use std.json.{ stringify }
use std.fmt.{ to-string }

payload = Json-Obj { "who" (Json-Str who), "answer" (Json-Int (base + 1)) }
(to-string base) ~ ":" ~ (stringify payload)
"#;
    let host = Host::sandbox(1_000_000)
        .with_value("who", "kikko".to_string())
        .with_value("base", 41_i64);
    let bc = host
        .compile_bytecode(Source::source(src))
        .expect("compile bytecode");
    let bytes = bc.to_bytes().expect("serialize kkb v2");
    let restored = HostBytecode::from_bytes(&bytes).expect("deserialize kkb v2");

    let mut runner = Host::sandbox(1_000_000)
        .with_value("who", "kikko".to_string())
        .with_value("base", 41_i64);
    let result = runner
        .run_bytecode(restored)
        .expect("run deserialized kkb v2");
    assert_eq!(result, Data::string(r#"41:{"answer":42,"who":"kikko"}"#));
}

#[test]
fn separate_compilation_preserves_std_map_path_exports_and_soundness() {
    let dir = TempDir::new("std_map_path_exports");
    dir.write(
        "helper.kk",
        "@pub use std.map.{ get-in, assoc-in, update-in, select }\n",
    );
    dir.write(
        "main.kk",
        r#"
use helper
use helper.{ get-in as hgi }

a = helper.get-in [:a, :b] { :a { :b 41 } } |> map-option inc
b = helper.assoc-in [:a, :b] 7 { :a { :b 1 } } |> helper.get-in [:a, :b]
c = helper.update-in [:a, :b] 0 inc { :a { :b 9 } } |> hgi [:a, :b]
spec = Map-Select-Spec { required = [:k], defaults = {} }
d = helper.select spec { :k 1 }
_ = d
(a, b, c)
"#,
    );

    let mut cache = ModuleCache::new();
    let out = eval_module(&dir, &mut cache);
    assert_eq!(out.to_string(), "(Some 42, Some 7, Some 10)");

    // Recompile `main.kk` against the cached `helper.kk` interface with each
    // unsound or bare extraction form; every one must fail statically during
    // type-checking (never due to an unbound module name).
    let bad_mains = [
        (
            "unsound empty-path get-in ascription",
            "use helper\nx :: Option[Int] = helper.get-in [] { :a 1 }\nx\n",
        ),
        ("bare helper.get-in", "use helper\nf = helper.get-in\nf\n"),
        (
            "bare helper.assoc-in",
            "use helper\nf = helper.assoc-in\nf\n",
        ),
        (
            "bare helper.update-in",
            "use helper\nf = helper.update-in\nf\n",
        ),
        (
            "structural extraction via id helper",
            "use helper\nid = x -> x\nx :: Option[Int] = (id helper).get-in [] { :a 1 }\nx\n",
        ),
        (
            "structural extraction via polymorphic field projection",
            "use helper\nextract = r -> r.get-in\nextract helper\n",
        ),
        (
            "nominal record pattern match on helper",
            "use helper\nrecord Map-Like = { get-in :: Int }\nmatch helper do\n    | Map-Like { get-in = g } -> g\n    | _ -> 0\nend\n",
        ),
        (
            "unsound empty-path ascription through renamed import from helper",
            "use helper.{ get-in as hgi }\nx :: Option[Int] = hgi [] { :a 1 }\nx\n",
        ),
        (
            "bare renamed import from helper",
            "use helper.{ get-in as hgi }\nf = hgi\nf\n",
        ),
        (
            "record-merge helper as override",
            "use helper\nrecord Patch = { get-in :: Int }\nrecord-merge helper (Patch { get-in = 42 })\n",
        ),
        (
            "record-merge helper as base",
            "use helper\nrecord Patch = { get-in :: Int }\nrecord-merge (Patch { get-in = 42 }) helper\n",
        ),
        (
            "record-merge (id helper)",
            "use helper\nrecord Patch = { get-in :: Int }\nid = x -> x\nrecord-merge (id helper) (Patch { get-in = 42 })\n",
        ),
        (
            "record-to-map helper",
            "use helper\nrecord-to-map helper\n",
        ),
        (
            "nominal record update spread on helper",
            "use helper\nrecord Tagged = { tag :: Int }\nTagged { ..helper, tag = 1 }\n",
        ),
        (
            "record-merge std.map as override",
            "use helper\nrecord Patch = { get-in :: Int }\nrecord-merge std.map (Patch { get-in = 42 })\n",
        ),
        (
            "record-merge (id std.map)",
            "use helper\nrecord Patch = { get-in :: Int }\nid = x -> x\nrecord-merge (id std.map) (Patch { get-in = 42 })\n",
        ),
        (
            "record-to-map std.map",
            "use helper\nrecord-to-map std.map\n",
        ),
        (
            "nominal record update spread on std.map",
            "use helper\nrecord Tagged = { tag :: Int }\nTagged { ..std.map, tag = 1 }\n",
        ),
    ];

    for (label, bad_src) in bad_mains {
        dir.write("main.kk", bad_src);
        let module = dir.load_module();
        let err = compile_module_with_prelude_cache(&module, &mut cache)
            .expect_err(&format!("separate compilation must statically reject {}", label));
        let msg = err.to_string();
        assert!(
            !msg.contains("referenced before assignment")
                && !msg.contains("Anonymous record literals"),
            "{} failed with unexpected syntax/unbound error instead of static type error: {}",
            label,
            msg
        );
    }
}
