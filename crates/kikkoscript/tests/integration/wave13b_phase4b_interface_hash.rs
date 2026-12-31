use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use kikkoscript::{
    analyze_package_effects, compile_module_with_prelude_cache, Data, Edition, Fiber,
    InterfaceHash, Module, ModuleCache, MODULE_MUT_CAPABILITY,
};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "kk_w13b_p4b_ih_{}_{}_{}",
            label,
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        TempDir { path }
    }

    fn write(&self, rel: &str, content: &str) {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, content).expect("write module file");
    }

    fn load_module(&self) -> Module {
        Module::new_from_dir(&self.path).expect("load module tree")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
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

fn latest_interface_hash(cache: &ModuleCache, canonical_name: &str) -> Vec<InterfaceHash> {
    let mut hashes: Vec<InterfaceHash> = cache
        .values()
        .filter(|m| m.interface.canonical_name == canonical_name)
        .map(|m| m.interface.interface_hash())
        .collect();
    hashes.sort();
    hashes.dedup();
    hashes
}

#[test]
fn early_cutoff_on_private_body_edit_and_polymorphic_var_alpha_stability() {
    let dir = TempDir::new("private_edit_alpha");
    dir.write(
        "a.kk",
        r#"
@pub { compute, id-poly, Tag, Ping, fire-ping, Describe, describe }

priv-helper :: Int -> Int
priv-helper = x -> x + 1

compute :: Int -> Int
compute = x -> priv-helper x

id-poly = x -> x

type Tag = | Wrap Int
effect Ping

fire-ping = x -> Ping x

trait Describe[a] = do
    describe :: a -> String
end

impl Describe for Tag = do
    describe = t -> match t do
        | Wrap n -> "v1:" ~ (to-string n)
    end
end
"#,
    );
    dir.write(
        "b.kk",
        r#"
@pub { run-b }
use a.{..}

run-b = n -> do
    on-effect k do
        | Ping v -> k.resume (v * 10)
    end
    base = compute (id-poly n)
    tagged = Wrap base
    (fire-ping base, describe tagged)
end
"#,
    );
    dir.write("main.kk", "use b.{ run-b }\nrun-b 5\n");

    let mut cache = ModuleCache::new();
    let out1 = eval_module(&dir, &mut cache);
    assert_eq!(
        out1,
        Data::tuple(vec![Data::Integer(60), Data::string("v1:6")])
    );
    assert_eq!(cache.misses(), 2);
    assert_eq!(cache.hits(), 0);
    assert_eq!(cache.early_cutoff_hits(), 0);

    // Edit private helper body (allocating extra local inference variables
    // before `id-poly`, `Tag`, `Ping`, and `impl Describe`) and edit the impl
    // method body without changing any exported type, effect, trait, or shape.
    dir.write(
        "a.kk",
        r#"
@pub { compute, id-poly, Tag, Ping, fire-ping, Describe, describe }

priv-helper :: Int -> Int
priv-helper = x -> do
    step1 = x * 2
    step2 = step1 + 10
    step3 = [step1, step2]
    _ = step3
    step2
end

compute :: Int -> Int
compute = x -> priv-helper x

id-poly = x -> x

type Tag = | Wrap Int
effect Ping

fire-ping = x -> Ping x

trait Describe[a] = do
    describe :: a -> String
end

impl Describe for Tag = do
    describe = t -> match t do
        | Wrap n -> "v2:" ~ (to-string n)
    end
end
"#,
    );

    let out2 = eval_module(&dir, &mut cache);
    // Runtime executes `a`'s new body (`5 * 2 + 10 = 20`, `20 * 10 = 200`, `"v2:20"`).
    assert_eq!(
        out2,
        Data::tuple(vec![Data::Integer(200), Data::string("v2:20")])
    );
    // Only `a` missed and recompiled; `b` hit via early cutoff (zero recompiles of `b`).
    assert_eq!(cache.misses(), 3);
    assert_eq!(cache.hits(), 1);
    assert_eq!(cache.early_cutoff_hits(), 1);
    assert_eq!(
        latest_interface_hash(&cache, "a").len(),
        1,
        "a.kk InterfaceHash must remain identical across private body edits"
    );
}

#[test]
fn transitive_chain_a_b_c_early_cutoff_recompiles_only_a() {
    let dir = TempDir::new("chain_abc");
    dir.write(
        "a.kk",
        "@pub { step-a }\npriv-offset = 1\nstep-a :: Int -> Int\nstep-a = x -> x + priv-offset\n",
    );
    dir.write(
        "b.kk",
        "@pub { step-b }\nuse a.{ step-a }\nstep-b :: Int -> Int\nstep-b = x -> (step-a x) * 2\n",
    );
    dir.write(
        "c.kk",
        "@pub { step-c }\nuse b.{ step-b }\nstep-c :: Int -> Int\nstep-c = x -> (step-b x) + 3\n",
    );
    dir.write("main.kk", "use c.{ step-c }\nstep-c 10\n");

    let mut cache = ModuleCache::new();
    // Cold: `a`, `b`, `c` all miss -> 3 misses, 0 hits.
    assert_eq!(eval_module(&dir, &mut cache), Data::Integer(25));
    assert_eq!(cache.misses(), 3);
    assert_eq!(cache.hits(), 0);
    assert_eq!(cache.early_cutoff_hits(), 0);

    // Edit `a.kk`'s private constant `priv-offset` from 1 to 100.
    dir.write(
        "a.kk",
        "@pub { step-a }\npriv-offset = 100\nstep-a :: Int -> Int\nstep-a = x -> x + priv-offset\n",
    );
    // `(10 + 100) * 2 + 3 = 223`.
    assert_eq!(eval_module(&dir, &mut cache), Data::Integer(223));
    // Only `a` recompiled (+1 miss); BOTH `b` and `c` hit via early cutoff (+2 hits).
    assert_eq!(cache.misses(), 4);
    assert_eq!(cache.hits(), 2);
    assert_eq!(cache.early_cutoff_hits(), 2);
    assert_eq!(cache.len(), 4);
}

#[test]
fn interface_hash_invalidates_on_every_compiler_observable_change() {
    // 1. Public signature change.
    {
        let dir = TempDir::new("inv_sig");
        dir.write("a.kk", "@pub { val }\nval :: Int = 1\n");
        dir.write("b.kk", "@pub { read-val }\nuse a.{ val }\nread-val = () -> val\n");
        dir.write("main.kk", "use b.{ read-val }\nread-val ()\n");

        let mut cache = ModuleCache::new();
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(1));
        assert_eq!(cache.misses(), 2);

        dir.write("a.kk", "@pub { val }\nval :: String = \"one\"\n");
        assert_eq!(eval_module(&dir, &mut cache), Data::string("one"));
        assert_eq!(cache.misses(), 4, "signature change must invalidate b.kk");
        assert_eq!(latest_interface_hash(&cache, "a").len(), 2);
    }

    // 2. Variant A record field default change.
    {
        let dir = TempDir::new("inv_rec_default");
        dir.write(
            "a.kk",
            "@pub { Cfg }\nrecord Cfg = { host :: String = \"localhost\", port :: Int = 8080 }\n",
        );
        dir.write(
            "b.kk",
            "@pub { default-port }\nuse a.{ Cfg }\ndefault-port = () -> (Cfg { .. }).port\n",
        );
        dir.write("main.kk", "use b.{ default-port }\ndefault-port ()\n");

        let mut cache = ModuleCache::new();
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(8080));
        assert_eq!(cache.misses(), 2);

        dir.write(
            "a.kk",
            "@pub { Cfg }\nrecord Cfg = { host :: String = \"localhost\", port :: Int = 9090 }\n",
        );
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(9090));
        assert_eq!(
            cache.misses(),
            4,
            "Variant A record default change must invalidate b.kk"
        );
        assert_eq!(latest_interface_hash(&cache, "a").len(), 2);
    }

    // 3. Exported macro body change (and early cutoff on unrelated private edit above macro).
    {
        let dir = TempDir::new("inv_macro");
        dir.write(
            "a.kk",
            "@pub { add-k, helper }\nhelper = x -> x + 1\nmacro add-k = [x] -> quote (helper $x + 10)\n",
        );
        dir.write(
            "b.kk",
            "@pub { run-m }\nuse a.{ add-k }\nrun-m = n -> add-k n\n",
        );
        dir.write("main.kk", "use b.{ run-m }\nrun-m 5\n");

        let mut cache = ModuleCache::new();
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(16));
        assert_eq!(cache.misses(), 2);

        // Editing `helper` body (even changing line offsets above `macro add-k`)
        // preserves the macro body AST and triggers early cutoff on `b.kk`.
        dir.write(
            "a.kk",
            "@pub { add-k, helper }\nhelper = x -> do\n    tmp = x + 2\n    tmp\nend\nmacro add-k = [x] -> quote (helper $x + 10)\n",
        );
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(17));
        assert_eq!(
            cache.misses(),
            3,
            "private helper edit above macro must early-cutoff b.kk"
        );
        assert_eq!(cache.early_cutoff_hits(), 1);

        // Editing the exported macro body itself must invalidate `b.kk`.
        dir.write(
            "a.kk",
            "@pub { add-k, helper }\nhelper = x -> do\n    tmp = x + 2\n    tmp\nend\nmacro add-k = [x] -> quote (helper $x + 100)\n",
        );
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(107));
        assert_eq!(
            cache.misses(),
            5,
            "exported macro body edit must invalidate b.kk"
        );
        assert_eq!(latest_interface_hash(&cache, "a").len(), 2);
    }

    // 4. `effect` declaration add / reorder changes `EffectTag::id` and invalidates `b.kk`.
    {
        let dir = TempDir::new("inv_effect");
        dir.write(
            "a.kk",
            "@pub { Ping, fire }\neffect Ping\nfire = x -> Ping x\n",
        );
        dir.write(
            "b.kk",
            "@pub { handle-fire }\nuse a.{ Ping, fire }\nhandle-fire = x -> do\n    on-effect k do\n        | Ping v -> k.resume (v + 1)\n    end\n    fire x\nend\n",
        );
        dir.write("main.kk", "use b.{ handle-fire }\nhandle-fire 41\n");

        let mut cache = ModuleCache::new();
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(42));
        assert_eq!(cache.misses(), 2);

        // Insert another effect declaration before `Ping`, shifting `Ping`'s `local_idx`.
        dir.write(
            "a.kk",
            "@pub { Ping, fire }\neffect Unused-First\neffect Ping\nfire = x -> Ping x\n",
        );
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(42));
        assert_eq!(
            cache.misses(),
            4,
            "reordering/adding effect declaration must change EffectTag::id and invalidate b.kk"
        );
        assert_eq!(latest_interface_hash(&cache, "a").len(), 2);
    }

    // 5. `trait` / `impl` change invalidates `b.kk`.
    {
        let dir = TempDir::new("inv_trait_impl");
        dir.write(
            "a.kk",
            r#"
@pub { Show-Tag, show-tag }
trait Show-Tag[a] = do
    show-tag :: a -> String
end
impl Show-Tag for Int = do
    show-tag = n -> "int:" ~ (to-string n)
end
"#,
        );
        dir.write(
            "b.kk",
            "@pub { render }\nuse a.{..}\nrender :: Int -> String\nrender = n -> show-tag n\n",
        );
        dir.write("main.kk", "use b.{ render }\nrender 7\n");

        let mut cache = ModuleCache::new();
        assert_eq!(eval_module(&dir, &mut cache), Data::string("int:7"));
        assert_eq!(cache.misses(), 2);

        // Add a second impl in `a.kk` -> changes `trait_exports.impls` and `shape`.
        dir.write(
            "a.kk",
            r#"
@pub { Show-Tag, show-tag }
trait Show-Tag[a] = do
    show-tag :: a -> String
end
impl Show-Tag for Int = do
    show-tag = n -> "int:" ~ (to-string n)
end
impl Show-Tag for String = do
    show-tag = s -> "str:" ~ s
end
"#,
        );
        assert_eq!(eval_module(&dir, &mut cache), Data::string("int:7"));
        assert_eq!(
            cache.misses(),
            4,
            "adding an impl in a.kk must invalidate b.kk"
        );
        assert_eq!(latest_interface_hash(&cache, "a").len(), 2);
    }

    // 6. `has_module_init_mut` flip invalidates `b.kk`.
    {
        let dir = TempDir::new("inv_mut_flip");
        dir.write("a.kk", "@pub { get-n }\nget-n :: () -> Int\nget-n = () -> 5\n");
        dir.write(
            "b.kk",
            "@pub { call-n }\nuse a.{ get-n }\ncall-n = () -> get-n ()\n",
        );
        dir.write("main.kk", "use b.{ call-n }\ncall-n ()\n");

        let mut cache = ModuleCache::new();
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(5));
        assert_eq!(cache.misses(), 2);

        dir.write(
            "a.kk",
            "@pub { get-n }\nmut state = 5\nget-n :: () -> Int\nget-n = () -> do\n    state := state + 1\n    state\nend\n",
        );
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(6));
        assert_eq!(
            cache.misses(),
            4,
            "has_module_init_mut flip must invalidate b.kk"
        );
        assert_eq!(latest_interface_hash(&cache, "a").len(), 2);
    }

    // 7. Export shape reorder invalidates `b.kk`.
    {
        let dir = TempDir::new("inv_shape_order");
        dir.write("a.kk", "@pub { x, y }\nx = 1\ny = 2\n");
        dir.write(
            "b.kk",
            "@pub { sum-xy }\nuse a.{ x, y }\nsum-xy = x + y\n",
        );
        dir.write("main.kk", "use b.{ sum-xy }\nsum-xy\n");

        let mut cache = ModuleCache::new();
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(3));
        assert_eq!(cache.misses(), 2);

        dir.write("a.kk", "@pub { y, x }\nx = 1\ny = 2\n");
        assert_eq!(eval_module(&dir, &mut cache), Data::Integer(3));
        assert_eq!(
            cache.misses(),
            4,
            "export shape reorder must invalidate b.kk"
        );
        assert_eq!(latest_interface_hash(&cache, "a").len(), 2);
    }
}

#[test]
fn opaque_sealing_and_effect_isolation_stay_sound_under_early_cutoff() {
    // 1. Opaque ADT + record sealing across private body edit and early-cutoff hit.
    let dir = TempDir::new("opaque_early_cutoff");
    dir.write(
        "vault.kk",
        r#"
@pub { Token, Box-Rec, mk-tok, read-tok, mk-box, read-box }

opaque type Token = | Mk-Tok Int
opaque record Box-Rec = { secret :: Int }

priv-mix = n -> n + 1

mk-tok :: Int -> Token
mk-tok = n -> Mk-Tok (priv-mix n)

read-tok :: Token -> Int
read-tok = t -> match t do
    | Mk-Tok v -> v
end

mk-box :: Int -> Box-Rec
mk-box = n -> Box-Rec { secret = priv-mix n }

read-box :: Box-Rec -> Int
read-box = r -> r.secret
"#,
    );
    dir.write(
        "consumer.kk",
        r#"
@pub { roundtrip }
use vault.{ mk-tok, read-tok, mk-box, read-box }
roundtrip = n -> (read-tok (mk-tok n)) + (read-box (mk-box n))
"#,
    );
    dir.write("main.kk", "use consumer.{ roundtrip }\nroundtrip 10\n");

    let mut cache = ModuleCache::new();
    assert_eq!(eval_module(&dir, &mut cache), Data::Integer(22));
    assert_eq!(cache.misses(), 2);

    // Edit `vault.kk`'s private helper `priv-mix` (`n + 1` -> `n * 3`).
    dir.write(
        "vault.kk",
        r#"
@pub { Token, Box-Rec, mk-tok, read-tok, mk-box, read-box }

opaque type Token = | Mk-Tok Int
opaque record Box-Rec = { secret :: Int }

priv-mix = n -> n * 3

mk-tok :: Int -> Token
mk-tok = n -> Mk-Tok (priv-mix n)

read-tok :: Token -> Int
read-tok = t -> match t do
    | Mk-Tok v -> v
end

mk-box :: Int -> Box-Rec
mk-box = n -> Box-Rec { secret = priv-mix n }

read-box :: Box-Rec -> Int
read-box = r -> r.secret
"#,
    );
    assert_eq!(eval_module(&dir, &mut cache), Data::Integer(60));
    assert_eq!(cache.misses(), 3);
    assert_eq!(cache.early_cutoff_hits(), 1);

    // Sealing must still reject forging or piercing `Box-Rec` / `Token` against the warm cache.
    dir.write("main.kk", "use vault.{ mk-box }\nb = mk-box 5\nb.secret\n");
    assert!(
        compile_module_with_prelude_cache(&dir.load_module(), &mut cache).is_err(),
        "direct field access on sealed opaque record must fail after early cutoff"
    );
    dir.write(
        "main.kk",
        "use vault.{ mk-tok }\nmatch (mk-tok 5) do | Mk-Tok v -> v end\n",
    );
    assert!(
        compile_module_with_prelude_cache(&dir.load_module(), &mut cache).is_err(),
        "matching sealed opaque ADT constructor must fail after early cutoff"
    );

    // 2. Effect analysis detects newly added `Read-Env` or `Module-Mut` in a child
    //    even when its exported value scheme stays `() -> Option[String]` / `() -> Int`.
    let pkg = TempDir::new("effect_isolation_ec");
    pkg.write("leaf.kk", "@pub { get-val }\nget-val = () -> Some \"ok\"\n");
    pkg.write(
        "main.kk",
        "@pub { run-all }\nuse leaf.{ get-val }\nrun-all = () -> get-val ()\n",
    );
    let rep_pure = analyze_package_effects(&pkg.load_module(), Edition::E2026, true)
        .expect("analyze pure package");
    assert!(rep_pure.is_pure(), "expected pure report: {:?}", rep_pure);

    pkg.write(
        "leaf.kk",
        "@pub { get-val }\nuse std.os.{ env }\nget-val = () -> env \"SECRET\"\n",
    );
    let rep_env = analyze_package_effects(&pkg.load_module(), Edition::E2026, true)
        .expect("analyze Read-Env package");
    assert!(
        rep_env.effect_names.contains("Read-Env"),
        "expected Read-Env in report: {:?}",
        rep_env
    );

    pkg.write(
        "leaf.kk",
        "@pub { get-val }\nmut counter = 0\nget-val = () -> do\n    counter := counter + 1\n    Some (to-string counter)\nend\n",
    );
    let rep_mut = analyze_package_effects(&pkg.load_module(), Edition::E2026, true)
        .expect("analyze Module-Mut package");
    assert!(
        rep_mut.effect_names.contains(MODULE_MUT_CAPABILITY),
        "expected Module-Mut in report: {:?}",
        rep_mut
    );
}

#[test]
fn remediation_provenance_segments_and_bounded_module_cache() {
    // MUST-FIX #10a: `ModuleId::provenance_for_segments` length-prefixes segments so
    // a segment containing `.` can never collide with nested segments.
    let p_flat = kikkoscript::ModuleId::provenance_for_segments(&["a.b"], true, false);
    let p_nested = kikkoscript::ModuleId::provenance_for_segments(&["a", "b"], true, false);
    assert_ne!(
        p_flat, p_nested,
        "provenance_for_segments must distinguish [\"a.b\"] from [\"a\", \"b\"]"
    );

    // Child module names containing `.` or `/` are rejected cleanly during tree pre-read.
    let bad_child = Module::from_parts(
        kikkoscript::Source::named("@pub { x }\nx = 1\n", "a.b.kk"),
        Vec::new(),
    )
    .with_name("a.b");
    let bad_root = Module::from_parts(
        kikkoscript::Source::named("1\n", "main.kk"),
        vec![bad_child],
    );
    let mut cache = ModuleCache::new();
    let bad_err = compile_module_with_prelude_cache(&bad_root, &mut cache)
        .expect_err("child module name containing `.` must be rejected")
        .to_string();
    assert!(
        bad_err.contains("Invalid child module name"),
        "expected invalid child module name diagnostic, got: {}",
        bad_err
    );

    // MUST-FIX #10b: Bounded `ModuleCache::with_max_entries` enforces capacity cap
    // via LRU eviction and prunes stale `by_id` entries.
    let mut bounded = ModuleCache::with_max_entries(2);
    assert_eq!(bounded.max_entries(), 2);

    let make_single = |mod_name: &str, val: i64| {
        Module::from_parts(
            kikkoscript::Source::named(
                &format!("use {0}.{{ v }}\nv\n", mod_name),
                "main.kk",
            ),
            vec![Module::from_parts(
                kikkoscript::Source::named(&format!("@pub {{ v }}\nv = {}\n", val), &format!("{}.kk", mod_name)),
                Vec::new(),
            )
            .with_name(mod_name)],
        )
    };

    compile_module_with_prelude_cache(&make_single("m1", 1), &mut bounded)
        .expect("compile m1");
    assert_eq!(bounded.len(), 1);
    let id_m1 = bounded.values().next().unwrap().interface.id;

    compile_module_with_prelude_cache(&make_single("m2", 2), &mut bounded)
        .expect("compile m2");
    assert_eq!(bounded.len(), 2);
    let id_m2 = bounded
        .values()
        .find(|m| m.interface.id != id_m1)
        .unwrap()
        .interface
        .id;

    // Touch m1 so m2 becomes least-recently used.
    assert!(bounded.get(&id_m1).is_some());

    // Inserting m3 must evict m2 and keep m1 + m3 (len capped at 2).
    compile_module_with_prelude_cache(&make_single("m3", 3), &mut bounded)
        .expect("compile m3");
    assert_eq!(bounded.len(), 2, "ModuleCache must respect max_entries=2");
    assert!(
        bounded.get(&id_m1).is_some(),
        "recently touched m1 must remain in bounded ModuleCache"
    );
    assert!(
        bounded.get(&id_m2).is_none(),
        "evicted m2 must be pruned from bounded ModuleCache by_id index"
    );
}

#[test]
fn audit_r1_module_cache_get_returns_rebound_id_and_dep_order_after_early_cutoff() {
    // [A-MED-2] After an early-cutoff recompile of `b -> a` producing `b_id_2`,
    // `cache.get(&b_id_2)` must return a module with `interface.id == b_id_2`
    // and `interface.dep_order` pointing at `a`'s NEW `ModuleId` (not `a_id_1`).
    let dir = TempDir::new("early_cutoff_cache_get_rebound");
    dir.write(
        "a.kk",
        r#"@pub { val }
val :: Int -> Int
val = x -> x + 1
"#,
    );
    dir.write(
        "b.kk",
        r#"@pub { use-val }
use a.{ val }
use-val :: Int -> Int
use-val = x -> val x
"#,
    );
    dir.write("main.kk", "use b.{ use-val }\nuse-val 10\n");

    let mut cache = ModuleCache::new();
    assert_eq!(eval_module(&dir, &mut cache), Data::Integer(11));

    let a_id_1 = cache
        .values()
        .find(|m| m.interface.canonical_name == "a")
        .expect("cached module a v1")
        .interface
        .id;
    let b_id_1 = cache
        .values()
        .find(|m| m.interface.canonical_name == "b")
        .expect("cached module b v1")
        .interface
        .id;

    // Private-body edit to `a.kk` preserves its InterfaceHash and triggers early-cutoff on `b.kk`.
    dir.write(
        "a.kk",
        r#"@pub { val }
val :: Int -> Int
val = x -> x + 100
"#,
    );
    assert_eq!(eval_module(&dir, &mut cache), Data::Integer(110));
    assert!(
        cache.early_cutoff_hits() >= 1,
        "expected at least 1 early-cutoff hit on module b"
    );

    let a_id_2 = cache
        .values()
        .filter(|m| m.interface.canonical_name == "a")
        .map(|m| m.interface.id)
        .find(|id| *id != a_id_1)
        .expect("cached module a v2");
    let b_id_2 = cache
        .values()
        .find(|m| m.interface.canonical_name == "b")
        .expect("cached module b v2")
        .interface
        .id;
    assert_ne!(b_id_1, b_id_2, "rebound module b must have a fresh ModuleId");

    let got_b = cache
        .get(&b_id_2)
        .expect("cache.get(&b_id_2) must succeed after early-cutoff hit");
    assert_eq!(
        got_b.interface.id, b_id_2,
        "cache.get(&b_id_2) must return rebound interface.id == b_id_2"
    );
    assert!(
        got_b.interface.dep_order().iter().any(|(_, id)| *id == a_id_2),
        "rebound b dep_order must contain a's new ModuleId"
    );
    assert!(
        !got_b.interface.dep_order().iter().any(|(_, id)| *id == a_id_1),
        "rebound b dep_order must not retain a's superseded pre-edit ModuleId"
    );
    assert!(
        cache.get(&b_id_1).is_none(),
        "superseded b_id_1 must not return a module with mismatched interface.id"
    );
}
