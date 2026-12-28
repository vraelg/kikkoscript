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
