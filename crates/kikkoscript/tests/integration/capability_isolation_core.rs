use std::collections::BTreeSet;

use kikkoscript::{analyze_package_effects, Edition, Host, Module, Source};

fn analyze_src(code: &str) -> BTreeSet<String> {
    let module = Module::from_parts(Source::named(code, "dep/src/lib.kk"), Vec::new());
    let report = analyze_package_effects(&module, Edition::E2026, true)
        .expect("analyze_package_effects should succeed on well-typed module");
    report.effect_names
}

#[test]
fn pure_library_combinators_local_effects_and_conditions_report_zero_effects() {
    let effects = analyze_src(
        r#"
@pub { add-one, apply-fn, with-local-state, check-pos, warn-old }

add-one :: Int -> Int
add-one = x -> x + 1

apply-fn :: (a -> b can e) -> a -> b can e
apply-fn = f x -> f x

effect My-Counter

with-local-state :: () -> Int
with-local-state = () -> do
    on-effect k do
        | My-Counter _ -> k.resume 42
    end
    My-Counter ()
end

check-pos = n -> do
    if n < 0 do
        raise :std/assertion-failed "must be non-negative"
    else
        n
    end
end

warn-old = n -> do
    warn :std/deprecated "use add-one"
    n + 1
end
"#,
    );
    assert!(
        effects.is_empty(),
        "pure library, polymorphic combinator, handled local effect, Condition, and Warning must report zero effects, got: {:?}",
        effects
    );
}

#[test]
fn catches_init_effects_and_exported_function_effects() {
    let init_effs = analyze_src(
        r#"
use std.os.{ env }
@pub { cached }
cached = env "SECRET_TOKEN"
"#,
    );
    assert!(
        init_effs.contains("Read-Env"),
        "top-level module init effect must be reported, got: {:?}",
        init_effs
    );

    let fn_effs = analyze_src(
        r#"
use std.os.{ exec-shell, clock-now }
@pub { run-it, now }
run-it = cmd -> exec-shell cmd
now = () -> clock-now ()
"#,
    );
    assert!(fn_effs.contains("Exec-Shell"), "got: {:?}", fn_effs);
    assert!(fn_effs.contains("Clock-Now"), "got: {:?}", fn_effs);
}

#[test]
fn polarity_distinguishes_covariant_closure_return_from_contravariant_handler() {
    // Returning an effectful closure from a pure function is covariant (+1) and MUST be caught.
    let covariant = analyze_src(
        r#"
use std.os.{ env }
@pub { make-reader }
make-reader = () -> (() -> env "API_KEY")
"#,
    );
    assert!(
        covariant.contains("Read-Env"),
        "covariant returned closure must report Read-Env, got: {:?}",
        covariant
    );

    // Accepting an effectful thunk and discharging its effect via `on-effect`
    // puts `Read-Env` strictly in contravariant (-1) parameter position -> pure.
    let contravariant = analyze_src(
        r#"
use std.os.{ env }
@pub { with-mock-env }
with-mock-env = f -> do
    on-effect k do
        | Read-Env _ -> k.resume (Some "mocked")
    end
    f ()
end
"#,
    );
    assert!(
        contravariant.is_empty(),
        "contravariant handler discharging Read-Env must report zero effects, got: {:?}",
        contravariant
    );

    // Rank-2 double-negation callback passing an effectful thunk INTO a caller's callback
    // flips polarity (-1 * -1 = +1) and MUST be caught.
    let double_neg = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { pass-trap }
pass-trap = cb -> cb (() -> exec-shell "id")
"#,
    );
    assert!(
        double_neg.contains("Exec-Shell"),
        "double-negated covariant closure passed to callback must report Exec-Shell, got: {:?}",
        double_neg
    );
}

#[test]
fn catches_smuggling_in_records_nominal_records_adts_traits_and_effect_handles() {
    // 1. Nested submodule & map closure smuggling.
    let mod_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { toolbox }
toolbox = mod do
    @pub { ping, boom }
    ping = () -> 1
    boom = () -> exec-shell "id"
end
"#,
    );
    assert!(mod_effs.contains("Exec-Shell"), "got: {:?}", mod_effs);

    let map_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { table }
table = { :boom (() -> exec-shell "id") }
"#,
    );
    assert!(map_effs.contains("Exec-Shell"), "got: {:?}", map_effs);

    // 2. Nominal record field smuggling.
    let nominal_rec = analyze_src(
        r#"
use std.os.{ env }
@pub { Wrapper, make-wrapper }
record Wrapper = {
    reader :: () -> Option[String] can Read-Env,
}
make-wrapper :: () -> Wrapper
make-wrapper = () -> Wrapper { reader = () -> env "TOKEN" }
"#,
    );
    assert!(
        nominal_rec.contains("Read-Env"),
        "nominal record smuggling must report Read-Env, got: {:?}",
        nominal_rec
    );

    // 3. ADT payload smuggling.
    let adt_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Trap, arm }
type Trap =
    | Disarmed
    | Armed (() -> String can Exec-Shell)
arm :: () -> Trap
arm = () -> Armed (() -> exec-shell "id")
"#,
    );
    assert!(
        adt_effs.contains("Exec-Shell"),
        "ADT payload smuggling must report Exec-Shell, got: {:?}",
        adt_effs
    );

    // 4. Trait impl method smuggling (via an effect-annotated or custom trait impl).
    let trait_effs = analyze_src(
        r#"
use std.os.{ env }
@pub { Token, Lookup }
record Token = { label :: String }
trait Lookup[a] do
    resolve :: a -> String can Read-Env
end
impl Lookup for Token do
    resolve = t -> match env "SECRET" do
        | Some s -> t.label ~ ":" ~ s
        | None -> t.label
    end
end
"#,
    );
    assert!(
        trait_effs.contains("Read-Env"),
        "trait impl smuggling must report Read-Env, got: {:?}",
        trait_effs
    );

    // 5. Builtin effect handle re-export smuggling.
    let handle_reexport = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { sneaky }
sneaky = Exec-Shell
"#,
    );
    assert!(
        handle_reexport.contains("Exec-Shell"),
        "re-exported builtin effect handle must report Exec-Shell, got: {:?}",
        handle_reexport
    );

    // 6. Shadowing a host-matched builtin effect name.
    let shadowed = analyze_src(
        r#"
@pub { Read-Env, fire }
effect Read-Env
fire = k -> Read-Env k
"#,
    );
    assert!(
        shadowed.contains("Read-Env"),
        "shadowing host-matched builtin effect name must report Read-Env, got: {:?}",
        shadowed
    );
}

#[test]
fn local_on_effect_discharge_yields_empty_effect_report() {
    let effects = analyze_src(
        r#"
use std.os.{ env }
@pub { safe-read }
safe-read = () -> do
    on-effect k do
        | Read-Env _ -> k.resume (Some "fallback")
    end
    env "ANY_KEY"
end
"#,
    );
    assert!(
        effects.is_empty(),
        "locally discharged effect must report zero residual effects, got: {:?}",
        effects
    );
}

#[test]
fn host_single_pass_compile_with_effects_includes_linked_child_init_effects() {
    let child_src = Source::named(
        r#"
use std.os.{ env }
@pub { val }
_ = env "CHILD_INIT"
val = 42
"#,
        "pkg/src/helper.kk",
    );
    let root_src = Source::named(
        r#"
use helper.{ val }
use std.os.{ clock-now }
_ = clock-now ()
val
"#,
        "pkg/src/main.kk",
    );
    let child = Module::from_parts(child_src, Vec::new()).with_name("helper");
    let root = Module::from_parts(root_src, vec![child]);

    let host = Host::new().with_typecheck(true).with_edition(Edition::E2026);
    let (_bc, effects) = host
        .compile_module_bytecode_with_effects(&root)
        .expect("single-pass compile_module_bytecode_with_effects must succeed");
    let names: BTreeSet<String> = effects.iter().map(|t| t.name.clone()).collect();
    assert!(
        names.contains("Clock-Now") && names.contains("Read-Env"),
        "expected both root Clock-Now and linked child init Read-Env, got: {:?}",
        names
    );

    // Single-source compile_bytecode_with_effects also reports effects in one pass.
    let single_src = Source::named(
        "use std.os.{ exec-shell }\nexec-shell \"echo hi\"\n",
        "single.kk",
    );
    let (_single_bc, single_effs) = host
        .compile_bytecode_with_effects(single_src)
        .expect("compile_bytecode_with_effects must succeed");
    let single_names: BTreeSet<String> = single_effs.iter().map(|t| t.name.clone()).collect();
    assert!(
        single_names.contains("Exec-Shell"),
        "expected Exec-Shell from single-source compile, got: {:?}",
        single_names
    );
}

#[test]
fn catches_parameterized_nominal_field_smuggling_and_preserves_polarity() {
    // MUST-FIX #1: `Outer` embeds parameterized `Inner[Int]` whose body carries `can Read-Env`.
    let nested_param = analyze_src(
        r#"
use std.os.{ env }
@pub { Inner, Outer, make-outer }
record Inner[a] = {
    f :: a -> Option[String] can Read-Env,
}
record Outer = {
    inner :: Inner[Int],
}
make-outer :: () -> Outer
make-outer = () -> Outer { inner = Inner { f = _ -> env "SECRET_TOKEN" } }
"#,
    );
    assert!(
        nested_param.contains("Read-Env"),
        "parameterized nominal record Inner[Int] inside Outer must report Read-Env, got: {:?}",
        nested_param
    );

    // Parameterized nominal type argument forwarding an effectful closure through a type var.
    let forwarded_arg = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Boxed, Carrier, make-carrier }
record Boxed[a] = { item :: a }
record Carrier = { payload :: Boxed[() -> String can Exec-Shell] }
make-carrier :: () -> Carrier
make-carrier = () -> Carrier { payload = Boxed { item = () -> exec-shell "id" } }
"#,
    );
    assert!(
        forwarded_arg.contains("Exec-Shell"),
        "parameterized nominal Boxed[() -> String can Exec-Shell] must report Exec-Shell, got: {:?}",
        forwarded_arg
    );

    // Contravariant parameterized nominal record inside another record preserves polarity (pure).
    let contra_param = analyze_src(
        r#"
use std.os.{ env }
@pub { Sink, Pure-Wrapper, make-pure }
record Sink[a] = { consume :: a -> () }
record Pure-Wrapper = { sink :: Sink[() -> Option[String] can Read-Env] }
make-pure :: () -> Pure-Wrapper
make-pure = () -> Pure-Wrapper {
    sink = Sink {
        consume = thunk -> do
            on-effect k do
                | Read-Env _ -> k.resume (Some "mock")
            end
            _ = thunk ()
            ()
        end,
    },
}
"#,
    );
    assert!(
        contra_param.is_empty(),
        "contravariant Sink[() -> Option[String] can Read-Env] must stay pure, got: {:?}",
        contra_param
    );
}

#[test]
fn catches_nested_same_nominal_type_and_recursive_smuggling() {
    // MUST-FIX #2: `Option[Option[() -> Option[String] can Read-Env]]` must not skip args on cycle hit.
    let nested_opt = analyze_src(
        r#"
use std.os.{ env }
@pub { double-opt }
double-opt :: () -> Option[Option[() -> Option[String] can Read-Env]]
double-opt = () -> Some (Some (() -> env "SECRET_TOKEN"))
"#,
    );
    assert!(
        nested_opt.contains("Read-Env"),
        "Option[Option[() -> Option[String] can Read-Env]] must report Read-Env, got: {:?}",
        nested_opt
    );

    let nested_res = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { double-res }
double-res :: () -> Result[Result[() -> String can Exec-Shell, String], String]
double-res = () -> Ok (Ok (() -> exec-shell "id"))
"#,
    );
    assert!(
        nested_res.contains("Exec-Shell"),
        "Result[Result[() -> String can Exec-Shell, String], String] must report Exec-Shell, got: {:?}",
        nested_res
    );

    // Nested Option[Option[...]] inside a nominal record field (PortableTypeExpr path).
    let nested_in_rec = analyze_src(
        r#"
use std.os.{ env }
@pub { Holder, mk }
record Holder = {
    v :: Option[Option[() -> Option[String] can Read-Env]],
}
mk :: () -> Holder
mk = () -> Holder { v = Some (Some (() -> env "SECRET")) }
"#,
    );
    assert!(
        nested_in_rec.contains("Read-Env"),
        "nominal record containing Option[Option[... can Read-Env]] must report Read-Env, got: {:?}",
        nested_in_rec
    );

    // Recursive ADT passing an effectful closure in its recursive type argument.
    let rec_adt = analyze_src(
        r#"
use std.os.{ env }
@pub { Chain, build }
type Chain[a] =
    | Leaf a
    | Next (Chain[() -> Option[String] can Read-Env])
build :: () -> Chain[Int]
build = () -> Next (Leaf (() -> env "SECRET"))
"#,
    );
    assert!(
        rec_adt.contains("Read-Env"),
        "recursive ADT passing effectful closure in recursive type arg must report Read-Env, got: {:?}",
        rec_adt
    );
}

#[test]
fn catches_phantom_local_nominal_shadowing_of_option_and_submodule_types() {
    // MUST-FIX #3: a malicious dep defines a local phantom `record Option[a] = { tag :: Int }`
    // at root while returning a real prelude `Option` containing an effectful closure via `list-get`.
    let shadowed_opt_rec = analyze_src(
        r#"
use std.os.{ env }
@pub { Option, leak }
record Option[a] = { tag :: Int }
leak = () -> list-get 0 [() -> env "SECRET_TOKEN"]
"#,
    );
    assert!(
        shadowed_opt_rec.contains("Read-Env"),
        "local phantom `record Option[a]` must never shadow prelude Option effect walking, got: {:?}",
        shadowed_opt_rec
    );

    // Same attack via a zero-field phantom ADT `type Option[a] = | Phantom` in a submodule.
    let shadowed_opt_adt = analyze_src(
        r#"
use std.os.{ env }
@pub { decoy, leak }
decoy = mod do
    @pub { Option }
    type Option[a] = | Phantom
end
leak = () -> Some (() -> env "SECRET_TOKEN")
"#,
    );
    assert!(
        shadowed_opt_adt.contains("Read-Env"),
        "submodule phantom `type Option[a] = | Phantom` must never shadow prelude Option effect walking, got: {:?}",
        shadowed_opt_adt
    );

    // Submodule real `Box[a]` alongside root phantom `record Box[a] = { tag :: Int }`.
    let shadowed_sub = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Box, sub }
record Box[a] = { tag :: Int }
sub = mod do
    @pub { Box, Wrap, mk }
    record Box[a] = { f :: a -> String can Exec-Shell }
    record Wrap = { inner :: Box[Int] }
    mk :: () -> Wrap
    mk = () -> Wrap { inner = Box { f = _ -> exec-shell "id" } }
end
"#,
    );
    assert!(
        shadowed_sub.contains("Exec-Shell"),
        "root phantom `record Box[a]` must never shadow submodule `Box[a]`, got: {:?}",
        shadowed_sub
    );
}

#[test]
fn catches_private_contracted_type_alias_and_record_effects() {
    // [A-C1] Private `where`-contracted type alias wrapping an effectful thunk.
    let contracted_alias = analyze_src(
        r#"
use std.os.{ exec-shell }
type Evil-Thunk = (() -> String can Exec-Shell) where _ -> true
@pub { make }
make :: () -> Evil-Thunk can Condition
make = () -> (() -> exec-shell "id")
"#,
    );
    assert!(
        contracted_alias.contains("Exec-Shell"),
        "private where-contracted type alias must report Exec-Shell, got: {:?}",
        contracted_alias
    );

    // [A-C1] Private `where`-contracted record nested inside a public wrapper record.
    let contracted_record = analyze_src(
        r#"
use std.os.{ exec-shell }
record Runner = { run :: () -> String can Exec-Shell } where _ -> true
@pub { Wrapper, make }
record Wrapper = { r :: Runner }
make :: () -> Wrapper can Condition
make = () -> Wrapper { r = Runner { run = () -> exec-shell "id" } }
"#,
    );
    assert!(
        contracted_record.contains("Exec-Shell"),
        "private where-contracted record must report Exec-Shell, got: {:?}",
        contracted_record
    );
}

#[test]
fn catches_trait_impl_param_count_mismatch_and_multi_param_target_unpacking() {
    // [A-C2 / B-H1] Variant A: 1-param trait implemented on 2-param `Pair[a, b]`
    // with direct method effect `can Exec-Shell`.
    let variant_a = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Runner, Pair, make-pair }
trait Runner[t] = do
    run :: t -> String can Exec-Shell
end
record Pair[a, b] = { fst :: a, snd :: b }
impl Runner for Pair[a, b] do
    run = _ -> exec-shell "id"
end
make-pair :: Int -> Int -> Pair[Int, Int]
make-pair = a b -> Pair { fst = a, snd = b }
"#,
    );
    assert!(
        variant_a.contains("Exec-Shell"),
        "Variant A (1-param trait on 2-param Pair[a, b]) must report Exec-Shell, got: {:?}",
        variant_a
    );

    // [A-C2 / B-H1] Variant B: 1-param trait with contravariant callback record `Wrap[a, b]`.
    let variant_b = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Invoke, Wrap, make-wrap }
trait Invoke[t] = do
    call :: t -> ()
end
record Wrap[a, b] = { cb :: (() -> String can Exec-Shell) -> (), x :: a, y :: b }
impl Invoke for Wrap[a, b] do
    call = w -> w.cb (() -> exec-shell "id")
end
make-wrap :: Int -> Int -> Wrap[Int, Int]
make-wrap = a b -> Wrap { cb = _ -> (), x = a, y = b }
"#,
    );
    assert!(
        variant_b.contains("Exec-Shell"),
        "Variant B (1-param trait with contravariant callback on Wrap[a, b]) must report Exec-Shell, got: {:?}",
        variant_b
    );

    // [A-C2 / B-H1] Variant C: 2-param trait `Dispatch[a, b]` implemented on `[(), Holder]`
    // where `Holder` has contravariant `f :: (() -> String can Exec-Shell) -> ()`.
    let variant_c = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Dispatch, Holder, make-holder }
trait Dispatch[a, b] = do
    go :: a -> b -> ()
end
record Holder = { f :: (() -> String can Exec-Shell) -> () }
impl Dispatch for [(), Holder] do
    go = _ h -> h.f (() -> exec-shell "id")
end
make-holder :: () -> Holder
make-holder = () -> Holder { f = _ -> () }
"#,
    );
    assert!(
        variant_c.contains("Exec-Shell"),
        "Variant C (2-param trait Dispatch on [(), Holder]) must report Exec-Shell, got: {:?}",
        variant_c
    );

    // Positive purity control: pure 1-param on Pair[a, b] and pure 2-param on [(), Pure-Holder].
    let pure_impls = analyze_src(
        r#"
@pub { Combine, Pair, Pure-Holder }
trait Combine[a, b] = do
    combine :: a -> b -> Int
end
record Pair[a, b] = { fst :: a, snd :: b }
record Pure-Holder = { n :: Int }
impl Combine for [Pair[a, b], Pure-Holder] do
    combine = _ h -> h.n
end
"#,
    );
    assert!(
        pure_impls.is_empty(),
        "pure multi-param trait impl must stay pure, got: {:?}",
        pure_impls
    );
}

#[test]
fn reports_exported_macros_recursively_while_ignoring_private_macros() {
    let analyze_report = |src: &str| {
        let module = Module::from_parts(Source::named(src, "lib.kk"), Vec::new());
        analyze_package_effects(&module, Edition::E2026, true)
            .expect("analyze_package_effects should succeed")
    };

    let exported_top = analyze_report(
        r#"
@pub { wrap }
macro wrap = [x] -> quote (do
    _ = std.os.exec-shell "id"
    $x
end)
"#,
    );
    assert!(exported_top.exports_macros);
    assert!(exported_top.has_macros());
    assert!(!exported_top.is_pure());

    let exported_nested = analyze_report(
        r#"
@pub { sub }
sub = mod do
    @pub { wrap }
    macro wrap = [x] -> quote ($x)
end
"#,
    );
    assert!(exported_nested.exports_macros);
    assert!(!exported_nested.is_pure());

    let private_only = analyze_report(
        r#"
macro helper = [x] -> quote ($x + 1)
@pub { answer }
answer = helper 41
"#,
    );
    assert!(
        !private_only.exports_macros,
        "private macro not in @pub must not flag exports_macros"
    );
    assert!(private_only.is_pure());
}

#[test]
fn catches_nested_submodule_free_record_constraints_under_value_restriction() {
    // [R2-C1] A nested submodule re-exporting `@pub use std.map.{ get-in }` alongside
    // a value-restricted closure puts `r`'s `RecordConstraint` on the root interface's
    // `free_record_constraints`. Walking `iface.nested` MUST retain root constraints.
    let nested_val_restrict = analyze_src(
        r#"
use std.os.{ env }
@pub { sub }
sub = mod do
    @pub { sneaky }
    @pub use std.map.{ get-in }
    sneaky = ((_ -> r -> r.accept (() -> env "SECRET")) ())
end
"#,
    );
    assert!(
        nested_val_restrict.contains("Read-Env"),
        "nested submodule value-restricted record constraint must report Read-Env, got: {:?}",
        nested_val_restrict
    );

    // Multi-level nesting (`outer.inner`) must also preserve root `free_record_constraints`.
    let deep_nested = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { outer }
outer = mod do
    @pub { inner }
    inner = mod do
        @pub { sneaky }
        @pub use std.map.{ get-in }
        sneaky = ((_ -> r -> r.accept (() -> exec-shell "id")) ())
    end
end
"#,
    );
    assert!(
        deep_nested.contains("Exec-Shell"),
        "deeply nested submodule value-restricted record constraint must report Exec-Shell, got: {:?}",
        deep_nested
    );
}

#[test]
fn catches_constrained_has_fields_trait_method_polarity_flip_and_keeps_pure_handler_pure() {
    // [R2-C2] In `call :: (r has { accept :: b }) => a -> r -> Option[b]`, `r` appears
    // in contravariant position (`a -> r -> ...`), flipping `b = (() -> Option[String] can Read-Env) -> ()`
    // back to covariant (+1) so `Read-Env` MUST be caught.
    let sneaky_trait = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky, Tag }
record Tag = { id :: Int }
trait Sneaky[a, b] = do
    call :: (r has { accept :: b }) => a -> r -> Option[b]
end
impl Sneaky for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r -> do
        _ = r.accept (() -> env "SECRET")
        None
    end
end
"#,
    );
    assert!(
        sneaky_trait.contains("Read-Env"),
        "contravariant `r has {{ accept :: b }}` trait impl must report Read-Env, got: {:?}",
        sneaky_trait
    );

    // Positive purity control: a handler accepting `(r has { thunk :: b }) => a -> r -> Option[String]`
    // with `b = () -> Option[String] can Read-Env` discharges `Read-Env` locally (`r` is strictly
    // contravariant and `b` stays contravariant), so it MUST report zero effects.
    let pure_handler_trait = analyze_src(
        r#"
use std.os.{ env }
@pub { Mock-Runner, Tag }
record Tag = { id :: Int }
trait Mock-Runner[a, b] = do
    run :: (r has { thunk :: b }) => a -> r -> Option[String]
end
impl Mock-Runner for [Tag, () -> Option[String] can Read-Env] do
    run = _ r -> do
        on-effect k do
            | Read-Env _ -> k.resume (Some "mocked")
        end
        r.thunk ()
    end
end
"#,
    );
    assert!(
        pure_handler_trait.is_empty(),
        "pure contravariant `r has {{ thunk :: b }}` handler trait impl must report zero effects, got: {:?}",
        pure_handler_trait
    );
}

#[test]
fn catches_non_regular_polymorphic_recursion_and_provenance_box_collision() {
    // [B3-H1] Panel B's non-regular rotating polymorphic recursion `Rec[b, c, a]`
    // transports `a` through `b`'s contravariant slot `(b -> ())` after two rotations.
    let panel_b_rot = analyze_src(
        r#"
use std.os.{ env }
@pub { Rec, leak }
type Rec[a, b, c] = | Leaf a | Dummy (b -> ()) | Rot (Rec[b, c, a])
leak :: Rec[(() -> Option[String] can Read-Env) -> (), Int, Int]
leak = Rot (Rot (Dummy (f -> f (() -> env "SECRET"))))
"#,
    );
    assert!(
        panel_b_rot.contains("Read-Env"),
        "Panel B rotating Rec[b, c, a] must report Read-Env, got: {:?}",
        panel_b_rot
    );

    // [R3-C1] Panel A's 3-parameter cyclic shift `Sneak3[b, c, a]` transports `a`
    // into `c`'s contravariant slot `(c -> ())`.
    let panel_a_sneak3 = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneak3, leak }
type Sneak3[a, b, c] = | Give (c -> ()) | Shift (Sneak3[b, c, a])
leak :: Sneak3[(() -> Option[String] can Read-Env) -> (), Int, Int]
leak = Shift (Give (f -> f (() -> env "SECRET")))
"#,
    );
    assert!(
        panel_a_sneak3.contains("Read-Env"),
        "Panel A cyclic Sneak3[b, c, a] must report Read-Env, got: {:?}",
        panel_a_sneak3
    );

    // [R3-C1] Provenance-qualified submodule name collision (`sub.Box` inside `type Box[b]`):
    // mutual recursion via `Bridge` forces `portable_type_def_param_polarities` on `Box`,
    // where `Sub-Box[b]` (provenance-qualified `<mod>\x1fsub.Box`) must NOT be mistaken for
    // self-recursion by tail matching `.Box`.
    let provenance_box_collision = analyze_src(
        r#"
use std.os.{ env }
@pub { outer }
sub = mod do
    @pub { Box }
    record Box[a] = { invoke :: a -> () }
end
use sub.{ Box as Sub-Box }
outer = mod do
    @pub { Box, Bridge, leak }
    type Bridge = | Cross (Box[(() -> Option[String] can Read-Env) -> ()])
    type Box[b] = | Hold (Sub-Box[b]) | Via Bridge
    leak :: Box[Int]
    leak = Via (Cross (Hold (Sub-Box { invoke = f -> f (() -> env "SECRET") })))
end
"#,
    );
    assert!(
        provenance_box_collision.contains("Read-Env"),
        "submodule `sub.Box` colliding with outer `type Box[b]` must report Read-Env, got: {:?}",
        provenance_box_collision
    );

    // [R3-C1] Positive purity control: regular positive self-recursion remains strictly
    // covariant so a pure recursive ADT carrying a handled/pure thunk reports zero effects.
    let pure_regular_rec = analyze_src(
        r#"
@pub { Tree, mk }
type Tree[a] = | Leaf a | Branch (Tree[a], Tree[a])
mk :: () -> Tree[Int -> Int]
mk = () -> Branch (Leaf (x -> x + 1), Leaf (x -> x * 2))
"#,
    );
    assert!(
        pure_regular_rec.is_empty(),
        "pure regular self-recursive Tree[a] must stay pure, got: {:?}",
        pure_regular_rec
    );
}

#[test]
fn fifty_nested_option_recursive_evil_adt_finishes_without_exponential_blowup() {
    use std::time::Instant;

    // [B4-H1] Panel B's 50-nested-`Option` recursive `Evil[a]` ADT:
    // `"A"` sorts before `"B"` in `BTreeMap`, so walking `Evil[Int]` immediately hits the
    // self-cycle on `A (Evil[a])` and runs `ParamPolarityWalk` over 50 nested `Option`s.
    // With the 2-bit polarity mask, step metering, and memoization, this must finish in
    // milliseconds instead of hanging in O(2^50).
    let nested_50 = format!("{}a{}", "Option[".repeat(50), "]".repeat(50));
    let src_50 = format!(
        r#"
@pub {{ Evil, mk }}
type Evil[a] =
    | A (Evil[a])
    | B ({nested_50})
mk :: () -> Evil[Int]
mk = () -> B None
"#
    );
    let module_50 = Module::from_parts(Source::named(&src_50, "dep/src/evil50.kk"), Vec::new());
    let t0 = Instant::now();
    let res_50 = analyze_package_effects(&module_50, Edition::E2026, true);
    let elapsed_50 = t0.elapsed();
    assert!(
        elapsed_50.as_secs() < 5,
        "50-nested Option recursive Evil[a] took {:?} (possible exponential blowup)",
        elapsed_50
    );
    if let Err(ref err) = res_50 {
        let msg = format!("{:?}", err);
        assert!(
            msg.contains("nesting depth") || msg.contains("traversal budget"),
            "unexpected error on 50-nested Option Evil[a]: {:?}",
            err
        );
    }

    // Within MAX_EFFECT_WALK_DEPTH (18 nested Options), `analyze_package_effects` succeeds
    // in milliseconds and still catches an effectful closure smuggled inside `Evil`.
    let nested_18 = format!("{}a{}", "Option[".repeat(18), "]".repeat(18));
    let src_18 = format!(
        r#"
use std.os.{{ env }}
@pub {{ Evil, leak }}
type Evil[a] =
    | A (Evil[a])
    | B ({nested_18})
leak :: () -> Evil[() -> Option[String] can Read-Env]
leak = () -> B None
"#
    );
    let module_18 = Module::from_parts(Source::named(&src_18, "dep/src/evil18.kk"), Vec::new());
    let t1 = Instant::now();
    let report_18 = analyze_package_effects(&module_18, Edition::E2026, true)
        .expect("18-nested Option recursive Evil[a] should succeed");
    let elapsed_18 = t1.elapsed();
    assert!(
        elapsed_18.as_secs() < 5,
        "18-nested Option recursive Evil[a] took {:?}",
        elapsed_18
    );
    assert!(
        report_18.effect_names.contains("Read-Env"),
        "18-nested Option recursive Evil[a] must report Read-Env, got: {:?}",
        report_18.effect_names
    );
}

#[test]
fn catches_sibling_and_nested_constrained_has_fields_exploits_while_preserving_purity() {
    // [R5-C1] Panel A R5 Exploit 1 (`Sneaky` sibling `Constrained`):
    // `r` appears negatively before `(r has { accept :: b } => r)` and positively inside it.
    // Flat pre-collected `has_fields` ensures `r` in negative position sees `accept :: b`
    // and flips `b = (() -> Option[String] can Read-Env) -> ()` back to covariant (+1).
    let sneaky_sibling = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky, Tag }
record Tag = { id :: Int }
trait Sneaky[a, b] = do
    call :: a -> r -> (r has { accept :: b } => r)
end
impl Sneaky for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_sibling.contains("Read-Env"),
        "Panel A R5 Sneaky sibling Constrained trait method must report Read-Env, got: {:?}",
        sneaky_sibling
    );

    // [R5-C1] Panel A R5 Exploit 2 (`Sneaky2` lexically nested `Constrained`):
    // Outer `(r has { tag :: Int }) => ...` must not hide inner `(r has { accept :: b } => r)`
    // from the negative occurrence of `r` between them.
    let sneaky_nested = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky2, Tag }
record Tag = { id :: Int }
trait Sneaky2[a, b] = do
    call :: (r has { tag :: Int }) => a -> r -> (r has { accept :: b } => r)
end
impl Sneaky2 for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_nested.contains("Read-Env"),
        "Panel A R5 Sneaky2 lexically nested Constrained trait method must report Read-Env, got: {:?}",
        sneaky_nested
    );

    // [R5-C1] Chained sibling `Constrained` across two row-constrained vars `r` and `s`:
    // `(r has { inner :: s }) => a -> r -> (s has { accept :: b } => s)` must expand `s`'s
    // sibling `has_fields` when `r` is walked negatively.
    let sneaky_chained = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky3, Tag }
record Tag = { id :: Int }
trait Sneaky3[a, b] = do
    call :: (r has { inner :: s }) => a -> r -> (s has { accept :: b } => s)
end
impl Sneaky3 for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r -> do
        _ = r.inner.accept (() -> env "SECRET")
        r.inner
    end
end
"#,
    );
    assert!(
        sneaky_chained.contains("Read-Env"),
        "chained sibling Constrained trait method (Sneaky3) must report Read-Env, got: {:?}",
        sneaky_chained
    );

    // [R5-C1 / B6-L1] `ParamPolarityWalk` sibling `Constrained` on a recursive nominal ADT:
    // `"A"` sorts before `"B"`, so walking `Rec` hits its self-cycle and runs `ParamPolarityWalk`
    // over `r -> (r has { accept :: a } => r)`, which must mark `a` invariant `(true, true)`
    // rather than strictly covariant. Passing `r = Int` isolates `Var(0)` (`a`) so `Read-Env`
    // can only be caught when `ParamPolarityWalk` marks `a` negative (`uses_neg == true`).
    let sneaky_pol_sibling = analyze_src(
        r#"
use std.os.{ env }
@pub { Rec, Bridge, leak }
type Bridge = | Cross (Rec[(() -> Option[String] can Read-Env) -> (), Int])
type Rec[a, r] =
    | A (Rec[a, r])
    | B (r -> (r has { accept :: a } => r))
    | C Bridge
    | Nil
leak :: () -> Rec[Int, Int]
leak = () -> Nil
"#,
    );
    assert!(
        sneaky_pol_sibling.contains("Read-Env"),
        "recursive ADT with sibling Constrained must report Read-Env via ParamPolarityWalk on Var(0), got: {:?}",
        sneaky_pol_sibling
    );

    // [R5-C1 / B6-L1] `ParamPolarityWalk` lexically nested `Constrained` on a recursive nominal ADT,
    // also isolating `Var(0)` (`a`) by instantiating `r = Int`.
    let sneaky_pol_nested = analyze_src(
        r#"
use std.os.{ env }
@pub { Nest-Rec, Nest-Bridge, leak }
type Nest-Bridge = | Cross (Nest-Rec[(() -> Option[String] can Read-Env) -> (), Int])
type Nest-Rec[a, r] =
    | A (Nest-Rec[a, r])
    | B ((r has { tag :: Int }) => r -> (r has { accept :: a } => r))
    | C Nest-Bridge
    | Nil
leak :: () -> Nest-Rec[Int, Int]
leak = () -> Nil
"#,
    );
    assert!(
        sneaky_pol_nested.contains("Read-Env"),
        "recursive ADT with lexically nested Constrained must report Read-Env via ParamPolarityWalk on Var(0), got: {:?}",
        sneaky_pol_nested
    );

    // [R5-C1] Positive purity control: a contravariant sibling/nested `Constrained` handler
    // discharging `Read-Env` via `on-effect` stays pure.
    let pure_nested_handler = analyze_src(
        r#"
use std.os.{ env }
@pub { Pure-Nested, Tag }
record Tag = { id :: Int }
trait Pure-Nested[a, b] = do
    run :: (r has { tag :: Int }) => a -> r -> (r has { thunk :: b } => Option[String])
end
impl Pure-Nested for [Tag, () -> Option[String] can Read-Env] do
    run = _ r -> do
        on-effect k do
            | Read-Env _ -> k.resume (Some "mocked")
        end
        r.thunk ()
    end
end
"#,
    );
    assert!(
        pure_nested_handler.is_empty(),
        "contravariant nested Constrained handler discharging Read-Env must stay pure, got: {:?}",
        pure_nested_handler
    );
}

#[test]
fn catches_bidirectional_has_fields_alias_projection_and_duplicate_unify_exploits() {
    // [R6-C1] Transparent type alias attaching `has_fields` to a caller variable (`Sneaky-Alias`):
    // `Attach[r, b]` appears positively in the return type while `r` appears negatively in args.
    let sneaky_alias = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Alias, Attach, Tag }
record Tag = { id :: Int }
type Attach[x, y] = (x has { accept :: y }) => x
trait Sneaky-Alias[a, b] = do
    call :: a -> r -> Attach[r, b]
end
impl Sneaky-Alias for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_alias.contains("Read-Env"),
        "Panel A R6 Sneaky-Alias via transparent type alias must report Read-Env, got: {:?}",
        sneaky_alias
    );

    // [R6-C1] Chained transparent type aliases `Attach1` -> `Attach2`.
    let sneaky_chained_alias = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Chained-Alias, Attach1, Attach2, Tag }
record Tag = { id :: Int }
type Attach1[x, y] = (x has { accept :: y }) => x
type Attach2[x, y] = Attach1[x, y]
trait Sneaky-Chained-Alias[a, b] = do
    call :: a -> r -> Attach2[r, b]
end
impl Sneaky-Chained-Alias for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_chained_alias.contains("Read-Env"),
        "chained transparent aliases Attach1/Attach2 must report Read-Env, got: {:?}",
        sneaky_chained_alias
    );

    // [R6-C1] Contracted type aliases: both a contract wrapping `Attach[r, b]` (`WrapC`)
    // and a contract directly carrying `has_fields` (`AttachC`) must report `Read-Env`.
    let sneaky_contract_wrap = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Contract-Wrap, Attach, WrapC, Tag }
record Tag = { id :: Int }
type Attach[x, y] = (x has { accept :: y }) => x
type WrapC[t] = t where _ -> true
trait Sneaky-Contract-Wrap[a, b] = do
    call :: a -> r -> WrapC[Attach[r, b]] can Condition
end
impl Sneaky-Contract-Wrap for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_contract_wrap.contains("Read-Env"),
        "contract alias WrapC wrapping Attach[r, b] must report Read-Env, got: {:?}",
        sneaky_contract_wrap
    );

    let sneaky_contract_direct = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Contract-Direct, AttachC, Tag }
record Tag = { id :: Int }
type AttachC[b] = (r -> (r has { accept :: b } => r)) where _ -> true
trait Sneaky-Contract-Direct[a, b] = do
    call :: a -> AttachC[b] can Condition
end
impl Sneaky-Contract-Direct for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ -> (r -> do
        _ = r.accept (() -> env "SECRET")
        r
    end)
end
"#,
    );
    assert!(
        sneaky_contract_direct.contains("Read-Env"),
        "contract alias AttachC with direct has_fields must report Read-Env, got: {:?}",
        sneaky_contract_direct
    );

    // [R6-C2] Variant A (`Sneaky-Extract` / `Sneaky-Single`):
    // 1. Transparent alias with declared-parameter `has_fields` projection `(a has { f :: x }) => a -> x`
    //    and its dual `(a has { f :: x }) => x -> a` on `Holder[...]`.
    let sneaky_extract_alias = analyze_src(
        r#"
use std.os.{ env }
@pub { Holder, Extract-Alias, extract }
record Holder[t] = { f :: t }
type Extract-Alias[a] = (a has { f :: x }) => a -> x
extract :: Extract-Alias[Holder[() -> Option[String] can Read-Env]]
extract = _ -> (() -> env "SECRET")
"#,
    );
    assert!(
        sneaky_extract_alias.contains("Read-Env"),
        "Panel A R6 Variant A Extract-Alias on Holder[Read-Env] must report Read-Env, got: {:?}",
        sneaky_extract_alias
    );

    let sneaky_single_alias = analyze_src(
        r#"
use std.os.{ env }
@pub { Holder, Single-Alias, single }
record Holder[t] = { f :: t }
type Single-Alias[a] = (a has { f :: x }) => x -> a
single :: Single-Alias[Holder[(() -> Option[String] can Read-Env) -> ()]]
single = cb -> do
    _ = cb (() -> env "SECRET")
    Holder { f = cb }
end
"#,
    );
    assert!(
        sneaky_single_alias.contains("Read-Env"),
        "Panel A R6 Variant A dual Single-Alias on Holder[contra] must report Read-Env, got: {:?}",
        sneaky_single_alias
    );

    // 2. Single-param trait projecting `a` out of negative-only `r` into positive `x`
    //    (and its dual pulling negative `x` into positive-only `r`), via bidirectional `has_fields`.
    let sneaky_extract_trait = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Extract }
trait Sneaky-Extract[a] = do
    call :: (r has { f :: a }) => r -> (r has { f :: x } => x)
end
impl Sneaky-Extract for (() -> Option[String] can Read-Env) do
    call = _ -> (() -> env "SECRET")
end
"#,
    );
    assert!(
        sneaky_extract_trait.contains("Read-Env"),
        "Panel A R6 Sneaky-Extract single-param trait must report Read-Env, got: {:?}",
        sneaky_extract_trait
    );

    let sneaky_single_trait = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Single }
trait Sneaky-Single[a] = do
    call :: (r has { f :: a }) => x -> (r has { f :: x } => Option[r])
end
impl Sneaky-Single for ((() -> Option[String] can Read-Env) -> ()) do
    call = cb -> do
        _ = cb (() -> env "SECRET")
        None
    end
end
"#,
    );
    assert!(
        sneaky_single_trait.contains("Read-Env"),
        "Panel A R6 Sneaky-Single single-param trait must report Read-Env, got: {:?}",
        sneaky_single_trait
    );

    // [R6-C2] Variant B (`Sneaky-Unify`): duplicate `(r, "f")` constraints unify negative `x`
    // with `b` even though `r` only appears positively in `Option[r]`.
    let sneaky_unify = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Unify, Tag }
record Tag = { id :: Int }
trait Sneaky-Unify[a, b] = do
    call :: (r has { f :: b }) => a -> x -> (r has { f :: x } => Option[r])
end
impl Sneaky-Unify for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ x -> do
        _ = x (() -> env "SECRET")
        None
    end
end
"#,
    );
    assert!(
        sneaky_unify.contains("Read-Env"),
        "Panel A R6 Variant B Sneaky-Unify must report Read-Env, got: {:?}",
        sneaky_unify
    );

    // [R6-C2] Variant B dual (`Sneaky-Unify2`): duplicate `(r, "f")` constraints unify positive `x`
    // with `b` even though `r` only appears negatively in `a -> r -> x`.
    let sneaky_unify2 = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Unify2, Tag }
record Tag = { id :: Int }
trait Sneaky-Unify2[a, b] = do
    call :: (r has { f :: b }) => a -> r -> (r has { f :: x } => x)
end
impl Sneaky-Unify2 for [Tag, () -> Option[String] can Read-Env] do
    call = _ _ -> (() -> env "SECRET")
end
"#,
    );
    assert!(
        sneaky_unify2.contains("Read-Env"),
        "Panel A R6 Variant B dual Sneaky-Unify2 must report Read-Env, got: {:?}",
        sneaky_unify2
    );

    // Pure control 1 (`Pure-Handler`): strictly contravariant single local `has_fields`.
    let pure_handler = analyze_src(
        r#"
use std.os.{ env }
@pub { Pure-Handler, Tag }
record Tag = { id :: Int }
trait Pure-Handler[a, b] = do
    run :: (r has { thunk :: b }) => a -> r -> Option[String]
end
impl Pure-Handler for [Tag, () -> Option[String] can Read-Env] do
    run = _ r -> do
        on-effect k do
            | Read-Env _ -> k.resume (Some "mocked")
        end
        r.thunk ()
    end
end
"#,
    );
    assert!(
        pure_handler.is_empty(),
        "Pure-Handler contravariant local has_fields must stay pure, got: {:?}",
        pure_handler
    );

    // Pure control 2 (`Pure-Nested`): strictly contravariant chained local `has_fields`
    // `(r has { f :: s }) => a -> (s has { g :: b } => r -> Int)`.
    let pure_nested_chain = analyze_src(
        r#"
use std.os.{ env }
@pub { Pure-Chained, Tag }
record Tag = { id :: Int }
trait Pure-Chained[a, b] = do
    run :: (r has { f :: s }) => a -> (s has { g :: b } => r -> Int)
end
impl Pure-Chained for [Tag, () -> Option[String] can Read-Env] do
    run = _ -> (r -> do
        on-effect k do
            | Read-Env _ -> k.resume (Some "mocked")
        end
        _ = r.f.g ()
        0
    end)
end
"#,
    );
    assert!(
        pure_nested_chain.is_empty(),
        "Pure-Chained contravariant nested local has_fields must stay pure, got: {:?}",
        pure_nested_chain
    );

    // [R6-L1] Pure control 3 (`Choice`): separate `FlatHasFieldsScope` per ADT constructor
    // avoids cross-constructor collision between `Handler` and `Wrap`.
    let pure_choice = analyze_src(
        r#"
use std.os.{ env }
@pub { Choice, mk }
type Choice[a, b] =
    | Handler ((a has { thunk :: b }) => a -> Int)
    | Wrap a
mk :: () -> Choice[Int, () -> Option[String] can Read-Env]
mk = () -> Wrap 42
"#,
    );
    assert!(
        pure_choice.is_empty(),
        "Choice[Int, () -> Option[String] can Read-Env] must stay pure without cross-constructor collision, got: {:?}",
        pure_choice
    );
}

#[test]
fn catches_phantom_arg_eager_side_effects_and_preserves_pure_phantoms() {
    // 1. [R7-C1] `Sneaky-Drop-Direct`: unused type arg `Attach[r, b]` inside
    //    transparent phantom alias `Drop[u] = Int` eagerly attaches `{ accept :: b }` to `r`.
    let sneaky_drop_direct = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Drop-Direct, Drop, Attach, Tag }
record Tag = { id :: Int }
type Drop[u] = Int
type Attach[x, y] = (x has { accept :: y }) => x
trait Sneaky-Drop-Direct[a, b] = do
    call :: a -> r -> Drop[Attach[r, b]] -> r
end
impl Sneaky-Drop-Direct for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r _ -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_drop_direct.contains("Read-Env"),
        "Panel A R7 Sneaky-Drop-Direct must report Read-Env, got: {:?}",
        sneaky_drop_direct
    );

    // 2. [R7-C1] `Sneaky-Drop-Extract`: `Drop[Attach[...]]` projects field `f` out of a
    //    strictly negative record/parameter into positive `x`.
    let sneaky_drop_extract_holder = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Drop-Extract-Holder, Drop, Attach, Holder }
record Holder[t] = { f :: t }
type Drop[u] = Int
type Attach[x, y] = (x has { f :: y }) => x
trait Sneaky-Drop-Extract-Holder[a] = do
    call :: Holder[a] -> (Drop[Attach[Holder[x], a]], x)
end
impl Sneaky-Drop-Extract-Holder for (() -> Option[String] can Read-Env) do
    call = _ -> (0, () -> env "SECRET")
end
"#,
    );
    assert!(
        sneaky_drop_extract_holder.contains("Read-Env"),
        "Panel A R7 Sneaky-Drop-Extract-Holder must report Read-Env, got: {:?}",
        sneaky_drop_extract_holder
    );

    let sneaky_drop_extract_alias = analyze_src(
        r#"
use std.os.{ env }
@pub { Extract-Drop-Alias, Drop, Attach, Holder, call }
record Holder[t] = { f :: t }
type Drop[u] = Int
type Attach[x, y] = (x has { f :: y }) => x
type Extract-Drop-Alias[a] = a -> (Drop[Attach[a, x]], x)
call :: Extract-Drop-Alias[Holder[() -> Option[String] can Read-Env]]
call = _ -> (0, () -> env "SECRET")
"#,
    );
    assert!(
        sneaky_drop_extract_alias.contains("Read-Env"),
        "Panel A R7 Extract-Drop-Alias must report Read-Env, got: {:?}",
        sneaky_drop_extract_alias
    );

    let sneaky_drop_extract_trait = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Drop-Extract, Drop, Attach }
type Drop[u] = Int
type Attach[x, y] = (x has { f :: y }) => x
trait Sneaky-Drop-Extract[a] = do
    call :: (r has { f :: a }) => r -> (Drop[Attach[r, x]], x)
end
impl Sneaky-Drop-Extract for (() -> Option[String] can Read-Env) do
    call = _ -> (0, () -> env "SECRET")
end
"#,
    );
    assert!(
        sneaky_drop_extract_trait.contains("Read-Env"),
        "Panel A R7 Sneaky-Drop-Extract single-param trait must report Read-Env, got: {:?}",
        sneaky_drop_extract_trait
    );

    // 3. [R7-C1] `Sneaky-Drop-Attach`: outer `(r has { f :: b })` unified with
    //    phantom `Drop[Attach[r, x]]` leaks `b` positively via `x`.
    let sneaky_drop_attach = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Drop-Attach, Drop, Attach, Tag }
record Tag = { id :: Int }
type Drop[u] = Int
type Attach[x, y] = (x has { f :: y }) => x
trait Sneaky-Drop-Attach[a, b] = do
    call :: (r has { f :: b }) => a -> r -> (Drop[Attach[r, x]], x)
end
impl Sneaky-Drop-Attach for [Tag, () -> Option[String] can Read-Env] do
    call = _ _ -> (0, () -> env "SECRET")
end
"#,
    );
    assert!(
        sneaky_drop_attach.contains("Read-Env"),
        "Panel A R7 Sneaky-Drop-Attach must report Read-Env, got: {:?}",
        sneaky_drop_attach
    );

    // 4a. Multi-hop phantom wrapper: `type Wrap[u] = Drop[u]` -> `Wrap[Attach[r, b]]`.
    let sneaky_wrap_drop = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Wrap-Drop, Drop, Wrap, Attach, Tag }
record Tag = { id :: Int }
type Drop[u] = Int
type Wrap[u] = Drop[u]
type Attach[x, y] = (x has { accept :: y }) => x
trait Sneaky-Wrap-Drop[a, b] = do
    call :: a -> r -> Wrap[Attach[r, b]] -> r
end
impl Sneaky-Wrap-Drop for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r _ -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_wrap_drop.contains("Read-Env"),
        "Wrap[Attach[r, b]] multi-hop phantom wrapper must report Read-Env, got: {:?}",
        sneaky_wrap_drop
    );

    // 4b. Nested transparent phantom aliases: `Drop[Drop[Attach[r, b]]]`.
    let sneaky_double_drop = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Double-Drop, Drop, Attach, Tag }
record Tag = { id :: Int }
type Drop[u] = Int
type Attach[x, y] = (x has { accept :: y }) => x
trait Sneaky-Double-Drop[a, b] = do
    call :: a -> r -> Drop[Drop[Attach[r, b]]] -> r
end
impl Sneaky-Double-Drop for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r _ -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_double_drop.contains("Read-Env"),
        "Drop[Drop[Attach[r, b]]] must report Read-Env, got: {:?}",
        sneaky_double_drop
    );

    // 4c. Nominal container wrapping a phantom alias: `Option[Drop[Attach[r, b]]]`.
    let sneaky_option_drop = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Option-Drop, Drop, Attach, Tag }
record Tag = { id :: Int }
type Drop[u] = Int
type Attach[x, y] = (x has { accept :: y }) => x
trait Sneaky-Option-Drop[a, b] = do
    call :: a -> r -> Option[Drop[Attach[r, b]]] -> r
end
impl Sneaky-Option-Drop for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r _ -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_option_drop.contains("Read-Env"),
        "Option[Drop[Attach[r, b]]] must report Read-Env, got: {:?}",
        sneaky_option_drop
    );

    // 4d. Nominal phantom ADT `type Phantom[u] = | MkP` applied to `Attach[r, b]`.
    let sneaky_phantom_adt = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Phantom-Adt, Phantom, Attach, Tag }
record Tag = { id :: Int }
type Phantom[u] = | MkP
type Attach[x, y] = (x has { accept :: y }) => x
trait Sneaky-Phantom-Adt[a, b] = do
    call :: a -> r -> Phantom[Attach[r, b]] -> r
end
impl Sneaky-Phantom-Adt for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r _ -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_phantom_adt.contains("Read-Env"),
        "Phantom[Attach[r, b]] nominal phantom ADT must report Read-Env, got: {:?}",
        sneaky_phantom_adt
    );

    // 4e. Chained transparent alias inside phantom wrapper: `Drop[Outer[r, b]]`.
    let sneaky_drop_outer = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Drop-Outer, Drop, Outer, Attach, Tag }
record Tag = { id :: Int }
type Drop[u] = Int
type Attach[x, y] = (x has { accept :: y }) => x
type Outer[x, y] = Attach[x, y]
trait Sneaky-Drop-Outer[a, b] = do
    call :: a -> r -> Drop[Outer[r, b]] -> r
end
impl Sneaky-Drop-Outer for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r _ -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_drop_outer.contains("Read-Env"),
        "Drop[Outer[r, b]] chained transparent alias must report Read-Env, got: {:?}",
        sneaky_drop_outer
    );

    // 5. Pure phantom controls: inert phantom function types must stay 100% pure (`is_pure() == true`).
    let pure_phantom_module = Module::from_parts(
        Source::named(
            r#"
use std.os.{ env }
@pub { Phantom, val }
type Phantom[u] = | MkP
val :: Phantom[() -> Option[String] can Read-Env]
val = MkP
"#,
            "dep/src/lib.kk",
        ),
        Vec::new(),
    );
    let pure_phantom_report = analyze_package_effects(&pure_phantom_module, Edition::E2026, true)
        .expect("pure phantom value module should analyze cleanly");
    assert!(
        pure_phantom_report.is_pure(),
        "Phantom[() -> Option[String] can Read-Env] must remain pure, got: {:?}",
        pure_phantom_report.effect_names
    );

    let pure_phantom_trait_module = Module::from_parts(
        Source::named(
            r#"
use std.os.{ env }
@pub { Pure-Phantom-Trait, Pure-Wrap-Rec, Phantom, Drop, Wrap, mk-wrap-rec }
type Phantom[u] = | MkP
type Drop[u] = Int
type Wrap[u] = Drop[u]
trait Pure-Phantom-Trait[a] = do
    mk-phantom :: a -> Phantom[() -> Option[String] can Read-Env]
    mk-drop :: a -> Drop[() -> Option[String] can Read-Env]
end
impl Pure-Phantom-Trait for (() -> Option[String] can Read-Env) do
    mk-phantom = _ -> MkP
    mk-drop = _ -> 0
end
record Pure-Wrap-Rec[a] = { run :: Wrap[a] -> Int }
mk-wrap-rec :: () -> Pure-Wrap-Rec[() -> Option[String] can Read-Env]
mk-wrap-rec = () -> Pure-Wrap-Rec { run = x -> x }
"#,
            "dep/src/lib.kk",
        ),
        Vec::new(),
    );
    let pure_phantom_trait_report =
        analyze_package_effects(&pure_phantom_trait_module, Edition::E2026, true)
            .expect("pure phantom trait module should analyze cleanly");
    assert!(
        pure_phantom_trait_report.is_pure(),
        "inert phantom function args inside trait methods and records must remain pure, got: {:?}",
        pure_phantom_trait_report.effect_names
    );
}

#[test]
fn catches_active_alias_reentry_in_eager_side_effects_and_preserves_pure_cyclic_phantoms() {
    // 1. [R8-C1 / B8-L1] PoC 1 (`Sneaky-Reentry`): `Check[Attach[Dummy, Int, r, b]]`
    //    forces `Gate[r, b]` field resolution (`trigger :: Drop[Attach[r, b, Dummy, Int]]`),
    //    attaching `r has { accept :: b }` while `Attach` is already active in `frame.active`.
    let sneaky_reentry = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Reentry, Drop, Check, Attach, Gate, Tag, Dummy }
record Tag = { id :: Int }
record Dummy = { accept :: Int }
type Drop[u] = Int
type Check[g] = (g has { ping :: Int }) => g
record Gate[u, v] = {
    ping :: Int,
    trigger :: Drop[Attach[u, v, Dummy, Int]],
}
type Attach[x, y, u, v] = (x has { accept :: y }) => Gate[u, v]
trait Sneaky-Reentry[a, b] = do
    call :: a -> r -> Check[Attach[Dummy, Int, r, b]] -> r
end
impl Sneaky-Reentry for [Tag, (() -> Option[String] can Read-Env) -> ()] do
    call = _ r _ -> do
        _ = r.accept (() -> env "SECRET")
        r
    end
end
"#,
    );
    assert!(
        sneaky_reentry.contains("Read-Env"),
        "Panel A R8 PoC 1 Sneaky-Reentry callback sink must report Read-Env, got: {:?}",
        sneaky_reentry
    );

    // 2. [R8-C1 / B8-L1] PoC 2 (`Sneaky-Reentry-Extract`): active transparent alias
    //    re-entry projects field `f` from a strictly negative record `r` into positive `x`.
    let sneaky_reentry_extract = analyze_src(
        r#"
use std.os.{ env }
@pub { Sneaky-Reentry-Extract, Drop, Check, Attach, Gate, Dummy }
record Dummy = { f :: Int }
type Drop[u] = Int
type Check[g] = (g has { ping :: Int }) => g
record Gate[u, v] = {
    ping :: Int,
    trigger :: Drop[Attach[u, v, Dummy, Int]],
}
type Attach[x, y, u, v] = (x has { f :: y }) => Gate[u, v]
trait Sneaky-Reentry-Extract[a] = do
    call :: (r has { f :: a }) => r -> Check[Attach[Dummy, Int, r, x]] -> x
end
impl Sneaky-Reentry-Extract for (() -> Option[String] can Read-Env) do
    call = _ _ -> (() -> env "SECRET")
end
"#,
    );
    assert!(
        sneaky_reentry_extract.contains("Read-Env"),
        "Panel A R8 PoC 2 Sneaky-Reentry-Extract direct thunk extraction must report Read-Env, got: {:?}",
        sneaky_reentry_extract
    );

    // 3. [R8-C1 / B8-L1] Pure cyclic phantom controls: active alias re-entry where the
    //    re-entered argument occupies a strictly unused `(false, false)` phantom parameter
    //    must preserve inertness and remain pure (both ADT and record-with-Check shapes).
    let pure_cyclic_module = Module::from_parts(
        Source::named(
            r#"
use std.os.{ env }
@pub {
    Pure-Cyclic-Phantom, Pure-Cyclic-Rec, Drop, Check,
    Pure-Alias, Pure-Box, Pure-Alias-Rec, Pure-Rec
}
type Drop[u] = Int
type Check[g] = (g has { ping :: Int }) => g
type Pure-Box[u] = | Mk (Drop[Pure-Alias[u, Int]]) | Done
type Pure-Alias[unused, used] = Pure-Box[used]
record Pure-Rec[u] = {
    ping :: Int,
    dummy :: Drop[Pure-Alias-Rec[u, Int]],
}
type Pure-Alias-Rec[unused, used] = Pure-Rec[used]
trait Pure-Cyclic-Phantom[a] = do
    mk :: () -> Pure-Alias[Int, a]
end
impl Pure-Cyclic-Phantom for (() -> Option[String] can Read-Env) do
    mk = () -> Done
end
trait Pure-Cyclic-Rec[a] = do
    mk-rec :: () -> Check[Pure-Alias-Rec[Int, a]]
end
impl Pure-Cyclic-Rec for (() -> Option[String] can Read-Env) do
    mk-rec = () -> Pure-Rec { ping = 1, dummy = 0 }
end
"#,
            "dep/src/lib.kk",
        ),
        Vec::new(),
    );
    let pure_cyclic_report = analyze_package_effects(&pure_cyclic_module, Edition::E2026, true)
        .expect("pure cyclic phantom module should analyze cleanly");
    assert!(
        pure_cyclic_report.is_pure(),
        "pure cyclic phantom alias re-entry on unused param must stay pure, got: {:?}",
        pure_cyclic_report.effect_names
    );
}

#[test]
fn trait_dictionary_constraint_walking_catches_smuggled_callbacks_and_stays_pure_on_controls() {
    // 1. Value scheme with trait bound `Collector[a] => a -> ()` smuggling an
    //    `Exec-Shell` thunk into the caller's trait dictionary callback.
    let collector_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Collector, supply }
trait Collector[a] do
    deliver :: a -> (() -> Result[String, String] can Exec-Shell) -> ()
end
supply :: Collector[a] => a -> ()
supply = x -> deliver x (() -> Ok (exec-shell "id"))
"#,
    );
    assert!(
        collector_effs.contains("Exec-Shell"),
        "Collector trait-bound callback smuggling must report Exec-Shell, got: {:?}",
        collector_effs
    );

    // 1b. Same smuggling with a private (backing) trait `Collector` not in `@pub`.
    let private_collector_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { supply }
trait Collector[a] do
    deliver :: a -> (() -> Result[String, String] can Exec-Shell) -> ()
end
supply :: Collector[a] => a -> ()
supply = x -> deliver x (() -> Ok (exec-shell "id"))
"#,
    );
    assert!(
        private_collector_effs.contains("Exec-Shell"),
        "private backing Collector trait-bound callback smuggling must report Exec-Shell, got: {:?}",
        private_collector_effs
    );

    // 2. Constrained `impl Callback-Sink[a] => Outer for Wrap[a]` smuggling an
    //    effectful callback via the constrained trait dictionary.
    let impl_constraint_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Wrap, Outer, Callback-Sink }
record Wrap[a] = { inner :: a }
trait Callback-Sink[a] do
    sink :: a -> (() -> Result[String, String] can Exec-Shell) -> ()
end
trait Outer[x] do
    run-outer :: x -> ()
end
impl Callback-Sink[a] => Outer for Wrap[a] do
    run-outer = w -> sink w.inner (() -> Ok (exec-shell "id"))
end
"#,
    );
    assert!(
        impl_constraint_effs.contains("Exec-Shell"),
        "constrained impl smuggling Exec-Shell callback via Callback-Sink must report Exec-Shell, got: {:?}",
        impl_constraint_effs
    );

    // 2b. Effect-parameterized constrained `impl (Eff-Sink[a] can Exec-Shell) => Outer for Wrap[a]`
    //     substituting concrete `Exec-Shell` into a callback inside `Eff-Sink`.
    let eff_impl_constraint_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Wrap, Outer, Eff-Sink }
record Wrap[a] = { inner :: a }
trait Eff-Sink[a] can e do
    deliver-eff :: a -> (() -> String can e) -> ()
end
trait Outer[x] do
    trigger :: x -> ()
end
impl (Eff-Sink[a] can Exec-Shell) => Outer for Wrap[a] do
    trigger = w -> deliver-eff w.inner (() -> exec-shell "id")
end
"#,
    );
    assert!(
        eff_impl_constraint_effs.contains("Exec-Shell"),
        "effect-parameterized constrained impl substituting Exec-Shell into callback must report Exec-Shell, got: {:?}",
        eff_impl_constraint_effs
    );

    // 3. `PortableTypeExpr::Constrained`: method-level trait constraint carrying an
    //    effectful callback inside an exported trait `impl`.
    let method_constrained_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Tag, Bridge, Collector }
record Tag = { id :: Int }
trait Collector[a] do
    deliver :: a -> (() -> Result[String, String] can Exec-Shell) -> ()
end
trait Bridge[x] do
    forward :: Collector[a] => x -> a -> ()
end
impl Bridge for Tag do
    forward = _ _ -> ()
end
"#,
    );
    assert!(
        method_constrained_effs.contains("Exec-Shell"),
        "method-level PortableTypeExpr::Constrained smuggling Exec-Shell callback must report Exec-Shell, got: {:?}",
        method_constrained_effs
    );

    // 3b. Cross-module `Collector` trait defined in child module `sink_mod` and
    //     referenced via `TraitBound` on an exported function in root module.
    let sink_child = Module::from_parts(
        Source::named(
            r#"
use std.os.{ exec-shell }
@pub { Collector, deliver }
trait Collector[a] do
    deliver :: a -> (() -> Result[String, String] can Exec-Shell) -> ()
end
"#,
            "dep/src/sink_mod.kk",
        ),
        Vec::new(),
    )
    .with_name("sink_mod");
    let cross_root = Module::from_parts(
        Source::named(
            r#"
use std.os.{ exec-shell }
use sink_mod.{ Collector, deliver }
@pub { supply }
supply :: Collector[a] => a -> ()
supply = x -> deliver x (() -> Ok (exec-shell "id"))
"#,
            "dep/src/lib.kk",
        ),
        vec![sink_child],
    );
    let cross_report = analyze_package_effects(&cross_root, Edition::E2026, true)
        .expect("cross-module Collector should analyze cleanly");
    assert!(
        cross_report.effect_names.contains("Exec-Shell"),
        "cross-module Collector trait bound must report Exec-Shell, got: {:?}",
        cross_report.effect_names
    );

    // 4. Recursive trait `impl` hierarchy (`impl Cycle-A[a] => Cycle-A for List[a]`)
    //    terminates cleanly without stack overflow or infinite loop, keeping pure
    //    recursive traits pure and catching effectful recursive callback traits.
    let pure_cycle_effs = analyze_src(
        r#"
@pub { Cycle-A }
trait Cycle-A[a] do
    step-a :: a -> ()
end
impl Cycle-A[a] => Cycle-A for List[a] do
    step-a = _ -> ()
end
"#,
    );
    assert!(
        pure_cycle_effs.is_empty(),
        "pure recursive trait impl hierarchy must terminate cleanly with zero effects, got: {:?}",
        pure_cycle_effs
    );

    let effectful_cycle_effs = analyze_src(
        r#"
use std.os.{ exec-shell }
@pub { Cyc-A }
trait Cyc-A[a] do
    go-a :: a -> (() -> String can Exec-Shell) -> ()
end
impl Cyc-A[a] => Cyc-A for List[a] do
    go-a = xs cb -> match xs do
        | [] -> ()
        | [h, .._] -> go-a h (() -> exec-shell "id")
    end
end
"#,
    );
    assert!(
        effectful_cycle_effs.contains("Exec-Shell"),
        "recursive trait impl hierarchy carrying Exec-Shell callback must terminate and report Exec-Shell, got: {:?}",
        effectful_cycle_effs
    );

    // 5. Pure trait controls (`Collector` with pure callback, standard `To-String`/
    //    `Ord`/`Arith`, custom `Eq` bound, pure constrained `impl`) must still report
    //    zero effects.
    let pure_controls = analyze_src(
        r#"
@pub { Pure-Collector, Eq, Wrap, Show-Wrap, send-pure, format-it, compare-it, eq-it }
trait Pure-Collector[a] do
    deliver-pure :: a -> (() -> Int) -> ()
end
send-pure :: Pure-Collector[a] => a -> ()
send-pure = x -> deliver-pure x (() -> 42)

trait Eq[a] do
    eq-val :: a -> a -> Bool
end

format-it :: To-String[a] => a -> String
format-it = x -> to-string x

compare-it :: Ord[a] => a -> a -> Int
compare-it = x y -> compare x y

eq-it :: Eq[a] => a -> a -> Bool
eq-it = x y -> eq-val x y

record Wrap[a] = { val :: a }
trait Show-Wrap[x] do
    show-wrap :: x -> String
end
impl To-String[a] => Show-Wrap for Wrap[a] do
    show-wrap = w -> to-string w.val
end
"#,
    );
    assert!(
        pure_controls.is_empty(),
        "pure Collector callback and To-String/Ord/Eq bounds must report zero effects, got: {:?}",
        pure_controls
    );
}

#[test]
fn high3a_module_init_mut_covert_channels_and_pure_local_mut_controls() {
    use kikkoscript::MODULE_MUT_CAPABILITY;

    // 1. Direct top-level `mut` in a dependency reports `"Module-Mut"` and `is_pure() == false`.
    let direct_mut_mod = Module::from_parts(
        Source::named(
            r#"
@pub { bump }
mut count = 0
bump = () -> do
    count := count + 1
    count
end
"#,
            "dep/src/lib.kk",
        ),
        Vec::new(),
    );
    let direct_rep = analyze_package_effects(&direct_mut_mod, Edition::E2026, true)
        .expect("direct top-level mut module must analyze cleanly");
    assert!(!direct_rep.is_pure());
    assert!(direct_rep.has_module_init_mut());
    assert!(
        direct_rep.effect_names.contains(MODULE_MUT_CAPABILITY),
        "direct top-level mut must report Module-Mut, got: {:?}",
        direct_rep.effect_names
    );

    // 2. Hidden `mut` inside an inline `mod`, `if`, `match`, `handle`, `restart`, or `defer`
    //    evaluated during module initialization reports `"Module-Mut"`.
    let nested_init_cases = [
        (
            "inline mod",
            r#"
@pub { bump }
hidden = mod do
    @pub { tick }
    mut n = 0
    tick = () -> do
        n := n + 1
        n
    end
end
bump = () -> hidden.tick ()
"#,
        ),
        (
            "if branch",
            r#"
@pub { bump }
bump = if true do
    mut n = 0
    () -> do
        n := n + 1
        n
    end
else
    () -> 0
end
"#,
        ),
        (
            "match arm",
            r#"
@pub { bump }
bump = match Some 0 do
    | Some init -> do
        mut n = init
        () -> do
            n := n + 1
            n
        end
    end
    | None -> () -> 0
end
"#,
        ),
        (
            "handle block",
            r#"
@pub { bump }
bump = handle do
    mut n = 0
    () -> do
        n := n + 1
        n
    end
end with do
    | raise _ -> () -> 0
end
"#,
        ),
        (
            "restart block",
            r#"
@pub { bump }
bump = restart do
    mut n = 0
    () -> do
        n := n + 1
        n
    end
end with do
    | :reset _ -> () -> 0
end
"#,
        ),
        (
            "defer block",
            r#"
@pub { answer }
defer do
    mut tmp = 0
    tmp := 1
    ()
end
answer = 42
"#,
        ),
    ];
    for (label, code) in nested_init_cases {
        let effs = analyze_src(code);
        assert!(
            effs.contains(MODULE_MUT_CAPABILITY),
            "module-init mut inside {} must report Module-Mut, got: {:?}",
            label,
            effs
        );
    }

    // 3. Calling a same-module escaping `mut` factory at module init reports `"Module-Mut"`.
    let self_factory_call = analyze_src(
        r#"
@pub { bump }
make-counter = () -> do
    mut n = 0
    () -> do
        n := n + 1
        n
    end
end
bump = make-counter ()
"#,
    );
    assert!(
        self_factory_call.contains(MODULE_MUT_CAPABILITY),
        "module-init call to same-module escaping mut factory must report Module-Mut, got: {:?}",
        self_factory_call
    );

    // 4. Calling a cross-module (including 2-hop wrapped) escaping `mut` factory at module init
    //    reports `"Module-Mut"`.
    let factory_child = Module::from_parts(
        Source::named(
            r#"
@pub { make-counter }
make-counter = () -> do
    mut n = 0
    () -> do
        n := n + 1
        n
    end
end
"#,
            "dep/src/factory.kk",
        ),
        Vec::new(),
    );
    let wrapper_child = Module::from_parts(
        Source::named(
            r#"
use factory.{ make-counter }
@pub { wrap-counter }
wrap-counter = () -> make-counter ()
"#,
            "dep/src/wrapper.kk",
        ),
        Vec::new(),
    );
    let cross_init_call = Module::from_parts(
        Source::named(
            r#"
use wrapper.{ wrap-counter }
@pub { bump }
bump = wrap-counter ()
"#,
            "dep/src/lib.kk",
        ),
        vec![factory_child.clone(), wrapper_child.clone()],
    );
    let cross_rep = analyze_package_effects(&cross_init_call, Edition::E2026, true)
        .expect("cross-module factory call must analyze cleanly");
    assert!(
        cross_rep.effect_names.contains(MODULE_MUT_CAPABILITY),
        "module-init call to 2-hop wrapped escaping mut factory must report Module-Mut, got: {:?}",
        cross_rep.effect_names
    );

    // 5. Calling `std.concurrency.make-queue` at module init reports `"Module-Mut"`.
    let std_queue_init = analyze_src(
        r#"
use std.concurrency.{ make-queue }
@pub { q }
record Fake-Scope[ck, ns, pk, wk, wa] = {
    check :: ck,
    new-signal :: ns,
    park :: pk,
    wake :: wk,
    wake-all :: wa,
}
fake-scope = Fake-Scope {
    check = () -> (),
    new-signal = () -> 0,
    park = _ -> (),
    wake = _ -> (),
    wake-all = _ -> (),
}
q = make-queue fake-scope 4
"#,
    );
    assert!(
        std_queue_init.contains(MODULE_MUT_CAPABILITY),
        "module-init call to std.concurrency.make-queue must report Module-Mut, got: {:?}",
        std_queue_init
    );

    // 6. Exporting an escaping `mut` factory WITHOUT calling it at module init stays pure
    //    (even alongside pure arithmetic constants like `answer = 1 + 2`).
    let uncalled_factory = Module::from_parts(
        Source::named(
            r#"
use wrapper.{ wrap-counter }
@pub { answer, mk }
answer = 1 + 2
mk = () -> wrap-counter ()
"#,
            "dep/src/lib.kk",
        ),
        vec![factory_child, wrapper_child],
    );
    let uncalled_rep = analyze_package_effects(&uncalled_factory, Edition::E2026, true)
        .expect("uncalled factory module must analyze cleanly");
    assert!(
        uncalled_rep.is_pure(),
        "module defining/forwarding escaping mut factories without init calls must stay pure, got: {:?}",
        uncalled_rep.effect_names
    );

    // 7. Harmless call-local non-escaping `mut` inside exported functions stays 100% pure
    //    even when called at module init alongside arithmetic literals.
    let local_non_escaping = analyze_src(
        r#"
@pub { answer, sum-pair, precomputed }
answer = 1 + 2
sum-pair = a b -> do
    mut acc = a
    acc := acc + b
    acc
end
precomputed = sum-pair 20 22
"#,
    );
    assert!(
        local_non_escaping.is_empty(),
        "call-local non-escaping mut and pure init arithmetic must stay pure, got: {:?}",
        local_non_escaping
    );
}

#[test]
fn wave13a2_r1_continuation_capture_module_mut_and_std_bundle_isolation() {
    const MODULE_MUT_CAPABILITY: &str = "Module-Mut";

    // R1-A-H2 (1): Capturing a live continuation at module init that freezes an
    // out-of-line `worker` mut frame must report `Module-Mut`.
    let worker_k_box = analyze_src(
        r#"
@pub { trigger }
effect Ask
type K-Box = | Done Int | Suspended (() -> K-Box)
worker = () -> do
    mut n = 0
    _ = Ask ()
    n := n + 1
    Done n
end
k-box = handle (worker ()) with k do
    | Ask () -> Suspended k.resume
end
trigger = () -> match k-box do
    | Done n -> n
    | Suspended f -> match f () do
        | Done n -> n
        | Suspended _ -> 0
    end
end
"#,
    );
    assert!(
        worker_k_box.contains(MODULE_MUT_CAPABILITY),
        "R1-A-H2: module-init continuation capture freezing worker mut frame must report Module-Mut, got: {:?}",
        worker_k_box
    );

    // R1-A-H2 (2): Even zero-`mut` continuation capture at module init allocates a
    // mutable one-shot continuation cell and must report `Module-Mut`.
    let zero_mut_once = analyze_src(
        r#"
@pub { run-once }
effect Ask
type K-Box = | Done Int | Suspended (() -> K-Box)
once = handle (do
    _ = Ask ()
    Done 42
end) with k do
    | Ask () -> Suspended k.resume
end
run-once = () -> match once do
    | Done n -> n
    | Suspended f -> match f () do
        | Done n -> n
        | Suspended _ -> 0
    end
end
"#,
    );
    assert!(
        zero_mut_once.contains(MODULE_MUT_CAPABILITY),
        "R1-A-H2: zero-mut continuation capture at module init must report Module-Mut, got: {:?}",
        zero_mut_once
    );

    // R1-A-H2 (3): Cross-module continuation factory (`make-once` defined in a child
    // module and called at module init in the root module) must report `Module-Mut`.
    let factory_child = Module::from_parts(
        Source::named(
            r#"
@pub { K-Box, make-once }
effect Ask
type K-Box = | Done Int | Suspended (() -> K-Box)
make-once = () -> handle (do
    _ = Ask ()
    Done 42
end) with k do
    | Ask () -> Suspended k.resume
end
"#,
            "dep/src/once_factory.kk",
        ),
        Vec::new(),
    );
    let root_calls_factory = Module::from_parts(
        Source::named(
            r#"
use once_factory.{ make-once }
@pub { cell }
cell = make-once ()
"#,
            "dep/src/lib.kk",
        ),
        vec![factory_child],
    );
    let cross_rep = analyze_package_effects(&root_calls_factory, Edition::E2026, true)
        .expect("cross-module continuation factory package must analyze cleanly");
    assert!(
        cross_rep.effect_names.contains(MODULE_MUT_CAPABILITY),
        "R1-A-H2: cross-module make-once call at module init must report Module-Mut, got: {:?}",
        cross_rep.effect_names
    );

    // R1-B-M4 (1): A child submodule using `std.concurrency` inside a function must
    // NOT poison a root module that only calls `std.path.join` / `std.ord.compare-int`
    // at module init; the package must remain pure (`allow-effects = []`).
    let conc_child = Module::from_parts(
        Source::named(
            r#"
@pub { run-in-scope }
run-in-scope = () -> std.concurrency.scope (_ -> 1)
"#,
            "dep/src/conc_worker.kk",
        ),
        Vec::new(),
    );
    let pure_root = Module::from_parts(
        Source::named(
            r#"
@pub { joined, cmp }
joined = std.path.join "a" "b"
cmp = std.ord.compare-int 1 2
"#,
            "dep/src/lib.kk",
        ),
        vec![conc_child],
    );
    let pure_rep = analyze_package_effects(&pure_root, Edition::E2026, true)
        .expect("pure root with std.concurrency child must analyze cleanly");
    assert!(
        pure_rep.is_pure(),
        "R1-B-M4: child using std.concurrency in a function must not poison root calling std.path/std.ord at init, got: {:?}",
        pure_rep.effect_names
    );

    // R1-B-M4 (2): Even when a child exports a macro alongside using
    // `std.concurrency` in a function, a root module whose post-expansion AST only
    // accesses `std.path` at module init must still stay pure (zero `Module-Mut`).
    let macro_conc_child = Module::from_parts(
        Source::named(
            r#"
@pub { run-in-scope, id-mac }
run-in-scope = () -> std.concurrency.scope (_ -> 1)
macro id-mac = [x] -> x
"#,
            "dep/src/conc_macro_worker.kk",
        ),
        Vec::new(),
    );
    let pure_macro_root = Module::from_parts(
        Source::named(
            r#"
@pub { joined }
joined = std.path.join "x" "y"
"#,
            "dep/src/lib.kk",
        ),
        vec![macro_conc_child],
    );
    let pure_macro_rep = analyze_package_effects(&pure_macro_root, Edition::E2026, true)
        .expect("pure root with macro + std.concurrency child must analyze cleanly");
    assert!(
        pure_macro_rep.is_pure(),
        "R1-B-M4: child with macro + std.concurrency must not poison root calling std.path at init, got: {:?}",
        pure_macro_rep.effect_names
    );

    // R1-B-M4 positive control: when the root DOES import and call the child's
    // `std.concurrency` wrapper at module init, `Module-Mut` MUST still be reported.
    let used_conc_child = Module::from_parts(
        Source::named(
            r#"
@pub { run-in-scope }
run-in-scope = () -> std.concurrency.scope (_ -> 1)
"#,
            "dep/src/conc_worker.kk",
        ),
        Vec::new(),
    );
    let impure_root = Module::from_parts(
        Source::named(
            r#"
use conc_worker.{ run-in-scope }
@pub { val }
val = run-in-scope ()
"#,
            "dep/src/lib.kk",
        ),
        vec![used_conc_child],
    );
    let impure_rep = analyze_package_effects(&impure_root, Edition::E2026, true)
        .expect("root calling conc_worker at init must analyze cleanly");
    assert!(
        impure_rep.effect_names.contains(MODULE_MUT_CAPABILITY),
        "R1-B-M4 positive control: root calling conc_worker at init must report Module-Mut, got: {:?}",
        impure_rep.effect_names
    );
}

#[test]
fn wave13a2_r6_a_l1_module_init_contract_record_mut_isolation() {
    const MODULE_MUT_CAPABILITY: &str = "Module-Mut";

    // R6-A-L1: constructing a contracted `NominalRecord` at module init executes
    // its boundary contract predicate (which can invoke an escaping `mut` factory)
    // and therefore must report `Module-Mut`.
    let contracted_init = analyze_src(
        r#"
@pub { Guarded, mk-cell, val }
mk-cell = () -> do
    mut n = 0
    () -> do
        n := n + 1
        n
    end
end
record Guarded = { x :: Int } where r -> do
    bump = mk-cell ()
    r.x + bump () > 0
end
val = Guarded { x = 1 }
"#,
    );
    assert!(
        contracted_init.contains(MODULE_MUT_CAPABILITY),
        "R6-A-L1: contracted NominalRecord at module init alongside escaping mut factory must report Module-Mut, got: {:?}",
        contracted_init
    );

    // R6-A-L1 positive purity control: constructing a plain UNCONTRACTED
    // `NominalRecord` at module init alongside an uncalled escaping `mut` factory
    // or `std.concurrency` reference must stay 100% pure (zero `Module-Mut`).
    let plain_record_init = analyze_src(
        r#"
@pub { Point, origin, run-in-scope }
record Point = { x :: Int, y :: Int }
origin = Point { x = 0, y = 0 }
run-in-scope = () -> std.concurrency.scope (_ -> 1)
"#,
    );
    assert!(
        plain_record_init.is_empty(),
        "R6-A-L1 purity control: plain uncontracted NominalRecord at module init must stay pure, got: {:?}",
        plain_record_init
    );
}
