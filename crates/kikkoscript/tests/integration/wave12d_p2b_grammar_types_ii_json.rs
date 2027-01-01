//! Wave 12D Pass 2B integration tests:
//! - `KK2-P0-06`: selective `use std.pred.{ in-range, accepts }` and `use std.pred.{ in-range, Accepts }`
//! - Private trait backing-export isolation (`@pub { m }` never leaks private trait `T` via `use mod.{ T }`)
//!   plus outer-trait backing re-export parity across inline `mod` and separate compilation
//! - Shadowed ADT stale `ctor_to_adt` rejection (`decls.rs`) and bidirectional unimported/shadowed
//!   ADT constructor gating (`hybrid/check.rs`)
//! - `inspect::lint` zero false-positive unused-variable warnings on top-level mixed `use m.{ T, v }`
//! - `KK2-P1-05` & `KK2-P2-04`: `.ii` control-byte rejection in `'...'`, `'''...'''`, `#_'''...'''`,
//!   and `;` comments across `ii::parse`, `ii::format`, and `std.ii.parse`
//! - `KK2-P2-03`: `std.json.as-int` `is-finite` guard and `JsonValue::Float(-0.0)` parity

use kikkoscript::{
    common::{Data, Module, Source},
    compile_module_with_prelude_cache, compile_module_with_prelude_checked,
    compile_with_prelude_checked, ii, inspect, json, typecheck_module_with_prelude,
    typecheck_with_prelude, Fiber, ModuleCache,
};

fn eval_script(code: &str) -> Data {
    let (closure, _ty) =
        compile_with_prelude_checked(Source::source(code)).expect("script must compile and typecheck");
    Fiber::init(closure).eval().expect("script must evaluate")
}

fn eval_module(module: &Module) -> Data {
    let (closure, _ty) = compile_module_with_prelude_checked(module)
        .expect("module tree must compile and typecheck");
    Fiber::init(closure)
        .eval()
        .expect("module tree must evaluate")
}

fn eval_module_cached(module: &Module, cache: &mut ModuleCache) -> Data {
    let (closure, _ty) = compile_module_with_prelude_cache(module, cache)
        .expect("cached module tree must compile and typecheck");
    Fiber::init(closure)
        .eval()
        .expect("cached module tree must evaluate")
}

fn mk_mod(name: &str, code: &str) -> Module {
    let fname = format!("{}.kk", name);
    Module::from_parts(Source::named(code, &fname), Vec::new()).with_name(name)
}

#[test]
fn kk2_p0_06_std_pred_selective_accepts_imports() {
    // 1. `in-range` listed before `accepts` must still import `TraitDef("Accepts")`.
    let code_method = r#"
use std.pred.{ in-range, accepts }

(
    accepts (in-range 1 10) 5,
    accepts (in-range 1 10) 11,
    accepts (in-range 1 10) 1,
)
"#;
    assert_eq!(
        eval_script(code_method),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );

    // 2. `in-range` listed before `Accepts` must still import `TraitDef("Accepts")`
    //    so custom `impl Accepts` and `~~` smartmatch both work cleanly.
    let code_trait = r#"
use std.pred.{ in-range, Accepts }

record Exact = {
    target :: Int,
}

impl Accepts for [Exact, Int] do
    accepts = p n -> n == p.target
end

(
    5 ~~ in-range 1 10,
    7 ~~ Exact { target = 7 },
    8 ~~ Exact { target = 7 },
)
"#;
    assert_eq!(
        eval_script(code_trait),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    // 3. Reversed and multi-item selective imports work identically.
    let code_multi = r#"
use std.pred.{ in-range, matches, accepts }

r = in-range 2 4
(
    matches r 3,
    accepts r 5,
)
"#;
    assert_eq!(
        eval_script(code_multi),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );
}

#[test]
fn private_trait_method_reexport_isolated_and_outer_trait_backing_works() {
    // 1. Inline `mod` exporting `@pub { reveal }` while keeping `trait Secret` private:
    //    `use m.{ reveal }` succeeds, while `use m.{ Secret }` is rejected.
    let inline_ok = r#"
m = module do
    @pub { reveal, wrapped }

    trait Secret[a] = do
        reveal :: a -> Int
    end

    impl Secret for Int do
        reveal = n -> n + 1
    end

    wrapped :: Secret[a] => a -> Int
    wrapped = x -> reveal x + 10
end

use m.{ reveal, wrapped }
(reveal 41, wrapped 31)
"#;
    assert_eq!(
        eval_script(inline_ok),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42)])
    );

    let inline_leak = r#"
m = module do
    @pub { reveal }

    trait Secret[a] = do
        reveal :: a -> Int
    end

    impl Secret for Int do
        reveal = n -> n + 1
    end
end

use m.{ Secret }
1
"#;
    assert!(
        typecheck_with_prelude(Source::source(inline_leak)).is_err(),
        "private trait Secret must not be importable via use m.{{ Secret }}"
    );

    // 2. Separately compiled 3-module chain (`base -> mid -> main`) with `ModuleCache`:
    //    `base` keeps `Secret` private and exports `reveal`; `mid` re-exports `reveal`;
    //    `main` can call `reveal`, while importing `Secret` from either fails.
    let base = mk_mod(
        "base",
        r#"
@pub { reveal, wrapped }

trait Secret[a] = do
    reveal :: a -> Int
end

impl Secret for Int do
    reveal = n -> n + 1
end

wrapped :: Secret[a] => a -> Int
wrapped = x -> reveal x * 2
"#,
    );
    let mid = mk_mod(
        "mid",
        r#"
@pub use base.{ reveal, wrapped }
"#,
    );
    let main_ok = Module::from_parts(
        Source::named(
            r#"
use mid.{ reveal, wrapped }
(reveal 41, wrapped 20)
"#,
            "main.kk",
        ),
        vec![base.clone(), mid.clone()],
    );
    let mut cache = ModuleCache::new();
    assert_eq!(
        eval_module_cached(&main_ok, &mut cache),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42)])
    );
    // Warm-cache run must produce identical results.
    assert_eq!(
        eval_module_cached(&main_ok, &mut cache),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42)])
    );

    let main_leak_mid = Module::from_parts(
        Source::named("use mid.{ Secret }\n1\n", "main.kk"),
        vec![base.clone(), mid.clone()],
    );
    assert!(
        typecheck_module_with_prelude(&main_leak_mid).is_err(),
        "re-exporting module must not leak private backing trait Secret"
    );

    let main_leak_base = Module::from_parts(
        Source::named("use base.{ Secret }\n1\n", "main.kk"),
        vec![base, mid],
    );
    assert!(
        typecheck_module_with_prelude(&main_leak_base).is_err(),
        "defining module must not leak private backing trait Secret"
    );

    // 3. Re-exporting a method whose trait was ALREADY in outer `trait_defs`
    //    (so `prev.is_some()` excluded it from `new_trait_names`):
    //    `outer_mod` exports `Outer` + `bump`; `wrapper` imports both into scope and
    //    exports a submodule `sub` with `@pub { bump }` only; `consumer` (without
    //    importing `outer_mod`) uses `wrapper.sub.{ bump }` cleanly while rejecting
    //    `wrapper.sub.{ Outer }`.
    let outer_mod = mk_mod(
        "outer_mod",
        r#"
@pub { Outer, bump }

trait Outer[a] = do
    bump :: a -> Int
end

impl Outer for Int do
    bump = n -> n + 5
end
"#,
    );
    let wrapper = mk_mod(
        "wrapper",
        r#"
@pub { sub }

use outer_mod.{ Outer, bump }

sub = module do
    @pub use outer_mod.{ bump }
end
"#,
    );
    let consumer_ok = Module::from_parts(
        Source::named(
            r#"
use wrapper.sub.{ bump }
bump 37
"#,
            "consumer.kk",
        ),
        vec![outer_mod.clone(), wrapper.clone()],
    );
    assert_eq!(eval_module(&consumer_ok), Data::Integer(42));

    let consumer_leak = Module::from_parts(
        Source::named(
            r#"
use wrapper.sub.{ Outer }
1
"#,
            "consumer.kk",
        ),
        vec![outer_mod, wrapper],
    );
    assert!(
        typecheck_module_with_prelude(&consumer_leak).is_err(),
        "submodule re-exporting only outer trait method must not leak trait name Outer"
    );

    // 4. Private local effect escaping through an exported method's private backing
    //    trait must remain rejected.
    let eff_escape = r#"
m = module do
    @pub { run-secret }

    effect Private-Eff

    trait Secret-Eff[a] = do
        run-secret :: a -> Int can Private-Eff
    end

    impl Secret-Eff for Int do
        run-secret = n -> Private-Eff n
    end
end
1
"#;
    let eff_escape_err = typecheck_with_prelude(Source::source(eff_escape))
        .expect_err("private effect escaping via backing trait method must be rejected");
    let eff_escape_msg = eff_escape_err.to_string();
    assert!(
        eff_escape_msg.contains("escapes its declaring scope")
            && eff_escape_msg.contains("Private-Eff"),
        "expected Private-Eff escape rejection, got: {eff_escape_msg}"
    );
}

#[test]
fn shadowed_adt_stale_ctor_and_bidirectional_unimported_ctor_rejected() {
    // 1. Shadowing `type T = | Old Int` with `type T = | New String` must NOT treat
    //    stale `Old` in `ctor_to_adt` as a nullary constructor of the new `T`.
    let stale_nullary = r#"
type T =
    | Old Int

type T =
    | New String

x :: T
x = Old
x
"#;
    assert!(
        typecheck_with_prelude(Source::source(stale_nullary)).is_err(),
        "stale Old constructor after shadowing T must not typecheck as T"
    );

    let stale_payload = r#"
type T =
    | Old Int

type T =
    | New String

x :: T
x = Old 1
x
"#;
    assert!(
        typecheck_with_prelude(Source::source(stale_payload)).is_err(),
        "stale Old 1 after shadowing T must not typecheck as T"
    );

    // 2. Shadowed struct-variant ADT constructor must not pass as new `T`.
    let stale_struct_variant = r#"
type S =
    | Old { x :: Int }

type S =
    | New String

s :: S
s = Old { x = 1 }
s
"#;
    assert!(
        typecheck_with_prelude(Source::source(stale_struct_variant)).is_err(),
        "stale struct-variant Old after shadowing S must be rejected"
    );

    // 3. Shadowing `type U = | Old Int` with an imported sealed `opaque type U = | New String`
    //    must reject `New "a"` as sealed while NOT falsely blaming sealed `U` for `Old 1`.
    let opaque_mod = mk_mod(
        "opaque_u",
        r#"
@pub { U, mk-u }

opaque type U =
    | New String

mk-u = s -> New s
"#,
    );
    let stale_vs_sealed = Module::from_parts(
        Source::named(
            r#"
type U =
    | Old Int

use opaque_u.{ U }

Old 1
"#,
            "main.kk",
        ),
        vec![opaque_mod.clone()],
    );
    let stale_err = typecheck_module_with_prelude(&stale_vs_sealed)
        .expect_err("stale constructor Old after shadowing U must be rejected as unknown");
    let stale_msg = stale_err.to_string();
    assert!(
        stale_msg.contains("Unknown constructor"),
        "expected Unknown constructor for stale Old, got: {stale_msg}"
    );
    assert!(
        !stale_msg.contains("opaque"),
        "stale Old must not falsely report opaque-type error for shadowing U: {stale_msg}"
    );

    let sealed_ctor_rejected = Module::from_parts(
        Source::named(
            r#"
type U =
    | Old Int

use opaque_u.{ U }

x :: U
x = New "nope"
x
"#,
            "main.kk",
        ),
        vec![opaque_mod],
    );
    let sealed_err = typecheck_module_with_prelude(&sealed_ctor_rejected)
        .expect_err("sealed opaque constructor New must still be rejected");
    let sealed_msg = sealed_err.to_string();
    assert!(
        sealed_msg.contains("opaque") || sealed_msg.contains("Unknown constructor"),
        "expected opaque or unknown-constructor rejection for New, got: {sealed_msg}"
    );

    // 4. Bidirectional checking must reject constructing an UNIMPORTED public ADT
    //    via expected type `Box[Int | String]`.
    let box_mod = mk_mod(
        "box_mod",
        r#"
@pub { Box, use-box }

type Box[a] =
    | Wrap a

use-box :: Box[Int | String] -> Int
use-box = b -> match b do
    | Wrap v -> if is-int v do v else str-len v end
end
"#,
    );
    let unimported_bidir_err = Module::from_parts(
        Source::named(
            r#"
use box_mod.{ use-box }

use-box (Wrap (if true do 1 else "x" end))
"#,
            "main.kk",
        ),
        vec![box_mod.clone()],
    );
    assert!(
        typecheck_module_with_prelude(&unimported_bidir_err).is_err(),
        "unimported public ADT constructor Wrap must be rejected in bidirectional checking"
    );

    let imported_bidir_ok = Module::from_parts(
        Source::named(
            r#"
use box_mod.{ Box, use-box }

(
    use-box (Wrap (if true do 42 else "x" end)),
    use-box (Wrap (if false do 42 else "abc" end)),
)
"#,
            "main.kk",
        ),
        vec![box_mod],
    );
    assert_eq!(
        eval_module(&imported_bidir_ok),
        Data::tuple(vec![Data::Integer(42), Data::Integer(3)])
    );

    // 5. Shadowed ADT constructor in bidirectional position must fail cleanly
    //    rather than silently constructing the shadowed ADT or dropping contracts.
    let contract_mod = mk_mod(
        "contract_a",
        r#"
@pub { A, take-a }

type Pos = Int where n -> n > 0

type A =
    | Wrap Pos

take-a :: A -> Int
take-a = a -> match a do
    | Wrap n -> n
end
"#,
    );
    let shadowed_bidir_err = Module::from_parts(
        Source::named(
            r#"
use contract_a.{ A, take-a }

type B =
    | Wrap Int

take-a (Wrap (if true do 0 else -1 end))
"#,
            "main.kk",
        ),
        vec![contract_mod.clone()],
    );
    assert!(
        typecheck_module_with_prelude(&shadowed_bidir_err).is_err(),
        "shadowed Wrap from B must not construct A in bidirectional checking"
    );

    // Unshadowed imported `A` preserves contract checking in bidirectional mode.
    let unshadowed_contract_ok = Module::from_parts(
        Source::named(
            r#"
use contract_a.{ A, take-a }

ok-val = take-a (Wrap (if true do 7 else 9 end))
bad-caught = handle (take-a (Wrap (if true do 0 else -1 end))) with do
    | raise _ -> -99
end
(ok-val, bad-caught)
"#,
            "main.kk",
        ),
        vec![contract_mod],
    );
    assert_eq!(
        eval_module(&unshadowed_contract_ok),
        Data::tuple(vec![Data::Integer(7), Data::Integer(-99)])
    );
}

#[test]
fn inspect_lint_mixed_top_level_use_emits_no_false_positive() {
    let dep = mk_mod(
        "shapes",
        r#"
@pub { My-Type, helper, unused-local }

type My-Type =
    | Tag Int

helper = x -> x + 1
unused-local = 99
"#,
    );

    // 1. Top-level script with mixed `use shapes.{ My-Type, helper }`:
    //    `helper` is at top-level script scope, so no false-positive unused warning.
    let script_mod = Module::from_parts(
        Source::named(
            r#"
use shapes.{ My-Type, helper }

v :: My-Type
v = Tag 1
v
"#,
            "script.kk",
        ),
        vec![dep.clone()],
    );
    let script_warnings = inspect::lint_module_with_prelude(&script_mod);
    let helper_warns: Vec<_> = script_warnings
        .iter()
        .filter(|(f, d)| f == "script.kk" && d.message.contains("helper"))
        .collect();
    assert!(
        helper_warns.is_empty(),
        "top-level script mixed `use` must not emit false-positive unused warning: {:?}",
        helper_warns
    );

    // 2. `@pub` module re-exporting `helper` imported via mixed `use shapes.{ My-Type, helper }`:
    //    must recognize `helper` as `@pub`-exported at module level with zero warning.
    let pub_mod = Module::from_parts(
        Source::named(
            r#"
@pub { My-Type, helper }

use shapes.{ My-Type, helper }
"#,
            "reexport.kk",
        ),
        vec![dep.clone()],
    );
    let pub_warnings = inspect::lint_module_with_prelude(&pub_mod);
    let reexport_warns: Vec<_> = pub_warnings
        .iter()
        .filter(|(f, _)| f == "reexport.kk")
        .collect();
    assert!(
        reexport_warns.is_empty(),
        "re-exported binding from mixed `use` must not trigger unused warning: {:?}",
        reexport_warns
    );

    // 3. Contrast: `@pub` module importing private unused value in mixed `use`
    //    still catches genuinely unused private imports.
    let private_unused_mod = Module::from_parts(
        Source::named(
            r#"
@pub { My-Type }

use shapes.{ My-Type, helper }
"#,
            "priv_unused.kk",
        ),
        vec![dep],
    );
    let priv_warnings = inspect::lint_module_with_prelude(&private_unused_mod);
    assert!(
        priv_warnings
            .iter()
            .any(|(f, d)| f == "priv_unused.kk" && d.message.contains("helper")),
        "genuinely unused private binding in `@pub` module must still warn: {:?}",
        priv_warnings
    );
}

#[test]
fn kk2_p1_05_and_kk2_p2_04_ii_control_byte_parity() {
    let assert_ii_rejected = |input: &str, label: &str| {
        assert!(
            ii::parse(input).is_err(),
            "ii::parse must reject {label}: {:?}",
            input
        );
        assert!(
            ii::format(input).is_err(),
            "ii::format must reject {label}: {:?}",
            input
        );
    };

    // 1. Single-quoted raw strings `'...'` (both live and `#_` discarded)
    //    reject all raw control bytes `< 0x20`.
    for (src, label) in [
        ("'hello\0world'", "NUL in single-quoted raw string"),
        ("'hello\x1bworld'", "ESC in single-quoted raw string"),
        ("'hello\rworld'", "bare CR in single-quoted raw string"),
        ("'hello\nworld'", "raw LF in single-quoted raw string"),
        ("'hello\tworld'", "raw TAB in single-quoted raw string"),
        ("'hello\\\nworld'", "backslash-LF in single-quoted raw string"),
        ("#_'hello\0world' 1", "NUL in discarded single-quoted raw string"),
        ("#_'hello\x1bworld' 1", "ESC in discarded single-quoted raw string"),
        ("#_'hello\rworld' 1", "bare CR in discarded single-quoted raw string"),
        ("#_'hello\nworld' 1", "raw LF in discarded single-quoted raw string"),
        ("#_'hello\tworld' 1", "raw TAB in discarded single-quoted raw string"),
    ] {
        assert_ii_rejected(src, label);
    }

    // 2. Triple-quoted raw strings `'''...'''` (both live and `#_` discarded)
    //    reject NUL, ESC, and bare CR (including final line `'''hello\r'''`),
    //    while allowing `\t`, `\n`, and `\r\n`.
    for (src, label) in [
        ("'''hello\0world'''", "NUL in triple raw string"),
        ("'''hello\x1bworld'''", "ESC in triple raw string"),
        ("'''hello\rworld'''", "mid-line bare CR in triple raw string"),
        ("'''hello\r'''", "final-line bare CR in triple raw string"),
        ("'''\rhello'''", "opener bare CR in triple raw string"),
        ("'''\nhello\r\r\n'''", "double CR before LF in triple raw string"),
        ("#_'''hello\0world''' 1", "NUL in discarded triple raw string"),
        ("#_'''hello\x1bworld''' 1", "ESC in discarded triple raw string"),
        ("#_'''hello\rworld''' 1", "mid-line bare CR in discarded triple raw string"),
        ("#_'''hello\r''' 1", "final-line bare CR in discarded triple raw string"),
    ] {
        assert_ii_rejected(src, label);
    }

    // Valid triple raw strings with TAB and CRLF parse and normalize cleanly.
    let valid_crlf = "'''\r\n    a\tb\r\n    c\r\n    '''";
    let parsed_crlf = ii::parse(valid_crlf).expect("CRLF + TAB triple raw string must parse");
    assert_eq!(parsed_crlf, ii::IIValue::Str("a\tb\nc".to_string()));
    assert!(
        ii::format(valid_crlf).is_ok(),
        "CRLF + TAB triple raw string must format cleanly"
    );

    let valid_discard_triple = "#_'''\r\n    ok\tline\r\n    ''' 7";
    assert_eq!(
        ii::parse(valid_discard_triple).expect("valid discarded triple raw string must parse"),
        ii::IIValue::Int(7)
    );

    // 3. `;` comments (leading, inline, trailing at EOF, and inside discarded
    //    record field entries) reject NUL, ESC, DEL (`0x7F`), and bare CR,
    //    while allowing TAB and CRLF.
    for (src, label) in [
        ("; bad\0comment\n1", "NUL in leading comment"),
        ("; bad\x1bcomment\n1", "ESC in leading comment"),
        ("; bad\x7fcomment\n1", "DEL in leading comment"),
        ("; bad\rcomment\n1", "bare CR mid-comment"),
        ("1 ; bad\r", "bare CR at EOF in trailing comment"),
        ("1 ; bad\0", "NUL at EOF in trailing comment"),
        ("1 ; bad\x7f", "DEL at EOF in trailing comment"),
        ("1 ; bad\r\r\n", "double CR before LF in comment"),
        (
            "Rec { #_ a ; bad\0comment\n = 1, b = 2 }",
            "NUL in comment inside discarded record field entry",
        ),
        (
            "Rec { #_ a ; bad\x7fcomment\n = 1, b = 2 }",
            "DEL in comment inside discarded record field entry",
        ),
        (
            "Rec { #_ a ; bad\rcomment\n = 1, b = 2 }",
            "bare CR in comment inside discarded record field entry",
        ),
    ] {
        assert_ii_rejected(src, label);
    }

    // Valid comments with TAB, CRLF, and UTF-8 parse and format cleanly.
    let valid_comment_doc =
        ";; header\twith tab\r\nRec { #_ old ;; note\twith tab\r\n = 1, x = 2 } ;; trailing\r\n";
    assert!(
        ii::parse(valid_comment_doc).is_ok(),
        "valid comment with TAB and CRLF must parse"
    );
    assert!(
        ii::format(valid_comment_doc).is_ok(),
        "valid comment with TAB and CRLF must format"
    );

    // 4. Runtime `std.ii.parse` enforces identical control-byte rejection.
    let runtime_check = r##"
use std.ii.{ parse }

is-err = r -> match r do
    | Ok _ -> false
    | Err _ -> true
end

(
    is-err (parse "'a\u{0000}b'"),
    is-err (parse "'a\nb'"),
    is-err (parse "'''hello\r'''"),
    is-err (parse "#_'''hello\u{001B}''' 1"),
    is-err (parse ";; bad\u{007F}\n1"),
    is-err (parse ";; bad\rcomment\n1"),
    match parse ";; ok\tcomment\r\n'''\r\n    hi\tthere\r\n    '''" do
        | Ok (II-Str s) -> s == "hi\tthere"
        | _ -> false
    end,
)
"##;
    assert_eq!(
        eval_script(runtime_check),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );
}

#[test]
fn kk2_p2_03_std_json_as_int_is_finite_and_neg_zero_parity() {
    // 1. `std.json.as-int` rejects NaN, +inf, -inf cleanly via `is-finite`,
    //    accepts exact integral floats (including `-0.0`), and rejects fractional floats.
    let kk_code = r#"
use std.json.{ as-int, stringify }

nan = sqrt (-1.0e0)
pos-inf = exp 1000.0e0
neg-inf = -(exp 1000.0e0)
neg-zero = -0.0e0

(
    as-int (Json-Num nan),
    as-int (Json-Num pos-inf),
    as-int (Json-Num neg-inf),
    as-int (Json-Num 42.0e0),
    as-int (Json-Num neg-zero),
    as-int (Json-Num 42.5e0),
    stringify (Json-Num neg-zero),
    stringify (Json-Num nan),
    stringify (Json-Num pos-inf),
)
"#;
    assert_eq!(
        eval_script(kk_code),
        Data::tuple(vec![
            Data::label("None", Data::Unit),
            Data::label("None", Data::Unit),
            Data::label("None", Data::Unit),
            Data::label("Some", Data::Integer(42)),
            Data::label("Some", Data::Integer(0)),
            Data::label("None", Data::Unit),
            Data::string("0"),
            Data::string("null"),
            Data::string("null"),
        ])
    );

    // 2. Rust `JsonValue::Float(-0.0)` matches `std.json.stringify (Json-Num (-0.0))` == `"0"`.
    assert_eq!(json::stringify(&json::JsonValue::Float(-0.0)), "0");
    assert_eq!(json::stringify_pretty(&json::JsonValue::Float(-0.0)), "0");
    assert_eq!(json::stringify(&json::JsonValue::Float(0.0)), "0");
    assert_eq!(json::stringify(&json::JsonValue::Float(f64::NAN)), "null");
    assert_eq!(
        json::stringify(&json::JsonValue::Float(f64::INFINITY)),
        "null"
    );
    assert_eq!(
        json::stringify(&json::JsonValue::Float(f64::NEG_INFINITY)),
        "null"
    );
}

#[test]
fn backing_traits_strict_privacy_impl_propagation_and_value_collision() {
    // 1. `use m.{ reveal }` and `use m.{..}` where `Secret` is a private trait:
    //    calling `reveal` works, while writing `impl Secret for String` or
    //    `f :: Secret[a] => a -> Int` is statically rejected.
    let inline_base = r#"
m = module do
    @pub { reveal, wrapped }

    trait Secret[a] = do
        reveal :: a -> Int
    end

    impl Secret for Int do
        reveal = n -> n + 1
    end

    wrapped :: Secret[a] => a -> Int
    wrapped = x -> reveal x + 10
end
"#;
    let inline_wildcard_ok = format!(
        "{}\nuse m.{{..}}\n(reveal 41, wrapped 31)\n",
        inline_base
    );
    assert_eq!(
        eval_script(&inline_wildcard_ok),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42)])
    );

    for (label, suffix) in [
        (
            "selective impl Secret",
            "use m.{ reveal }\nimpl Secret for String do\n    reveal = s -> str-len s\nend\nreveal \"hi\"\n",
        ),
        (
            "selective constraint Secret",
            "use m.{ reveal }\nf :: Secret[a] => a -> Int\nf = x -> reveal x\nf 41\n",
        ),
        (
            "wildcard impl Secret",
            "use m.{..}\nimpl Secret for String do\n    reveal = s -> str-len s\nend\nreveal \"hi\"\n",
        ),
        (
            "wildcard constraint Secret",
            "use m.{..}\nf :: Secret[a] => a -> Int\nf = x -> reveal x\nf 41\n",
        ),
    ] {
        let src = format!("{}\n{}", inline_base, suffix);
        let err = typecheck_with_prelude(Source::source(&src))
            .expect_err(&format!("inline {label} must be rejected"));
        let msg = err.to_string();
        assert!(
            msg.contains("Unknown trait `Secret`"),
            "inline {label}: expected Unknown trait `Secret`, got: {msg}"
        );
    }

    // Same isolation across separately compiled modules with `ModuleCache`.
    let priv_mod = mk_mod(
        "priv_secret",
        r#"
@pub { reveal, wrapped }

trait Secret[a] = do
    reveal :: a -> Int
end

impl Secret for Int do
    reveal = n -> n + 1
end

wrapped :: Secret[a] => a -> Int
wrapped = x -> reveal x * 2
"#,
    );
    let main_wild_ok = Module::from_parts(
        Source::named("use priv_secret.{..}\n(reveal 41, wrapped 20)\n", "main.kk"),
        vec![priv_mod.clone()],
    );
    assert_eq!(
        eval_module(&main_wild_ok),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42)])
    );

    for (label, main_src) in [
        (
            "sep selective impl Secret",
            "use priv_secret.{ reveal }\nimpl Secret for String do\n    reveal = s -> str-len s\nend\n1\n",
        ),
        (
            "sep selective constraint Secret",
            "use priv_secret.{ reveal }\nf :: Secret[a] => a -> Int\nf = x -> reveal x\nf 41\n",
        ),
        (
            "sep wildcard impl Secret",
            "use priv_secret.{..}\nimpl Secret for String do\n    reveal = s -> str-len s\nend\n1\n",
        ),
        (
            "sep wildcard constraint Secret",
            "use priv_secret.{..}\nf :: Secret[a] => a -> Int\nf = x -> reveal x\nf 41\n",
        ),
    ] {
        let m = Module::from_parts(Source::named(main_src, "main.kk"), vec![priv_mod.clone()]);
        let err = typecheck_module_with_prelude(&m)
            .expect_err(&format!("{label} must be rejected"));
        let msg = err.to_string();
        assert!(
            msg.contains("Unknown trait `Secret`"),
            "{label}: expected Unknown trait `Secret`, got: {msg}"
        );
    }

    // 2. Module exporting `impl Priv-Multi[a, b] => Pub-Pair for (a, b)` where
    //    `Priv-Multi` is a private multi-parameter trait propagates `Priv-Multi`
    //    via `backing_traits` cleanly across separate modules without exposing
    //    `Priv-Multi` to surface `impl` or constraint annotations.
    let multi_base = mk_mod(
        "multi_base",
        r#"
@pub { Pub-Pair, combine }

trait Priv-Multi[a, b] = do
    pair-score :: a -> b -> Int
end

impl Priv-Multi for [Int, String] do
    pair-score = n s -> n + str-len s
end

trait Pub-Pair[x] = do
    combine :: x -> Int
end

impl Priv-Multi[a, b] => Pub-Pair for (a, b) do
    combine = p -> match p do
        | (x, y) -> pair-score x y
    end
end
"#,
    );
    let multi_mid = mk_mod(
        "multi_mid",
        r#"
@pub use multi_base.{ Pub-Pair, combine }
"#,
    );
    let multi_main_ok = Module::from_parts(
        Source::named(
            r#"
use multi_mid.{ Pub-Pair, combine }

use-pair = p -> combine p
use-pair (39, "abc")
"#,
            "main.kk",
        ),
        vec![multi_base.clone(), multi_mid.clone()],
    );
    let mut cache = ModuleCache::new();
    assert_eq!(eval_module_cached(&multi_main_ok, &mut cache), Data::Integer(42));
    assert_eq!(eval_module_cached(&multi_main_ok, &mut cache), Data::Integer(42));

    let multi_leak_impl = Module::from_parts(
        Source::named(
            r#"
use multi_mid.{..}
impl Priv-Multi for [String, Int] do
    pair-score = s n -> n + str-len s
end
1
"#,
            "main.kk",
        ),
        vec![multi_base.clone(), multi_mid.clone()],
    );
    let err_multi_impl = typecheck_module_with_prelude(&multi_leak_impl)
        .expect_err("private multi-param backing trait must not allow external impl");
    assert!(
        err_multi_impl.to_string().contains("Unknown trait `Priv-Multi`"),
        "unexpected error: {err_multi_impl}"
    );

    let multi_leak_ann = Module::from_parts(
        Source::named(
            r#"
use multi_mid.{..}
f :: Priv-Multi[a, b] => (a, b) -> Int
f = p -> combine p
f (1, "a")
"#,
            "main.kk",
        ),
        vec![multi_base, multi_mid],
    );
    let err_multi_ann = typecheck_module_with_prelude(&multi_leak_ann)
        .expect_err("private multi-param backing trait must not allow surface constraint");
    assert!(
        err_multi_ann.to_string().contains("Unknown trait `Priv-Multi`"),
        "unexpected error: {err_multi_ann}"
    );

    // 3. Module with private `trait Secret` AND `@pub` unrelated runtime value
    //    exported as `Secret` (`secret = 1`, `@pub { secret as Secret, reveal }`)
    //    does NOT leak `trait Secret` (both inline and separately compiled).
    let val_collision_inline_ok = r#"
m = module do
    @pub { secret as Secret, reveal }

    trait Secret[a] = do
        reveal :: a -> Int
    end

    impl Secret for Int do
        reveal = n -> n + 1
    end

    secret = 1
end

use m.{ Secret, reveal }
(Secret, reveal 41)
"#;
    assert_eq!(
        eval_script(val_collision_inline_ok),
        Data::tuple(vec![Data::Integer(1), Data::Integer(42)])
    );

    let val_collision_inline_leak = r#"
m = module do
    @pub { secret as Secret, reveal }

    trait Secret[a] = do
        reveal :: a -> Int
    end

    impl Secret for Int do
        reveal = n -> n + 1
    end

    secret = 1
end

use m.{ Secret, reveal }
impl Secret for String do
    reveal = s -> str-len s
end
1
"#;
    let err_val_col = typecheck_with_prelude(Source::source(val_collision_inline_leak))
        .expect_err("exporting unrelated runtime value Secret must not leak private trait Secret");
    assert!(
        err_val_col.to_string().contains("Unknown trait `Secret`"),
        "unexpected error: {err_val_col}"
    );

    let val_col_mod = mk_mod(
        "val_col",
        r#"
@pub { secret as Secret, reveal }

trait Secret[a] = do
    reveal :: a -> Int
end

impl Secret for Int do
    reveal = n -> n + 1
end

secret = 1
"#,
    );
    let val_col_sep_ok = Module::from_parts(
        Source::named("use val_col.{ Secret, reveal }\n(Secret, reveal 41)\n", "main.kk"),
        vec![val_col_mod.clone()],
    );
    assert_eq!(
        eval_module(&val_col_sep_ok),
        Data::tuple(vec![Data::Integer(1), Data::Integer(42)])
    );
    let val_col_sep_leak = Module::from_parts(
        Source::named(
            "use val_col.{..}\nf :: Secret[a] => a -> Int\nf = x -> reveal x\nf 1\n",
            "main.kk",
        ),
        vec![val_col_mod],
    );
    let err_val_col_sep = typecheck_module_with_prelude(&val_col_sep_leak)
        .expect_err("separately compiled runtime value Secret must not leak private trait Secret");
    assert!(
        err_val_col_sep.to_string().contains("Unknown trait `Secret`"),
        "unexpected error: {err_val_col_sep}"
    );

    // 4. Stale `ctor_to_adt` entry after shadowing `type S = | Old { x :: Int }`
    //    must not emit a stale ADT-variant record-update hint or falsely match
    //    the shadowing ADT during union narrowing.
    let stale_rec_update = r#"
type S =
    | Old { x :: Int }

type S =
    | New String

f = base -> Old { ..base, x = 2 }
f
"#;
    let err_stale_upd = typecheck_with_prelude(Source::source(stale_rec_update))
        .expect_err("stale shadowed ADT constructor record update must fail");
    let upd_msg = err_stale_upd.to_string();
    assert!(
        upd_msg.contains("Unknown record type `Old`"),
        "expected Unknown record type `Old` without stale ADT variant hint, got: {upd_msg}"
    );
}

#[test]
fn ii_comment_metered_fail_fast_and_del_rejected_in_strings() {
    // 1. Long comments in leading position and inside `#_ a ; <comment>\n = 1`
    //    fail fast at `max_steps` instead of scanning the full comment first
    //    (verified by placing a NUL byte deep past `max_steps` and asserting
    //    `StepLimit` fires before the NUL syntax error is ever reached).
    let long_tail = format!("{}a\0b", "x".repeat(200_000));
    let leading_comment = format!(";; {}\n1", long_tail);
    let record_discard_comment = format!("Rec {{ #_ a ;; {}\n = 1, b = 2 }}", long_tail);

    let tight_opts = ii::ParseOptions {
        max_steps: 1_000,
        ..ii::ParseOptions::default()
    };
    for (label, doc) in [
        ("leading comment", &leading_comment),
        ("discarded record field comment", &record_discard_comment),
    ] {
        let err = ii::parse_with_options(doc, &tight_opts)
            .expect_err(&format!("{label} must fail fast under max_steps = 1_000"));
        assert!(
            matches!(err, ii::IIError::StepBudget),
            "{label}: expected StepBudget fail-fast before deep NUL, got: {:?}",
            err
        );
    }

    // 2. Raw DEL (`0x7F`) is rejected consistently across all 4 `.ii` string
    //    literal forms (both live and `#_` discarded), while escaped `\u{7f}`
    //    round-trips cleanly through `ii::parse` and `ii::emit`.
    for (label, bad) in [
        ("single raw string DEL", "'hello\x7fworld'"),
        ("triple raw string DEL", "'''hello\x7fworld'''"),
        ("double string DEL", "\"hello\x7fworld\""),
        ("triple double string DEL", "\"\"\"hello\x7fworld\"\"\""),
        ("discarded single raw DEL", "#_'hello\x7fworld' 1"),
        ("discarded triple raw DEL", "#_'''hello\x7fworld''' 1"),
        ("discarded double string DEL", "#_\"hello\x7fworld\" 1"),
        ("discarded triple double DEL", "#_\"\"\"hello\x7fworld\"\"\" 1"),
    ] {
        let err = ii::parse(bad).expect_err(&format!("{label} must be rejected"));
        assert!(
            err.to_string().contains("Unescaped control character 0x7f"),
            "{label}: unexpected error: {err}"
        );
        assert!(
            ii::format(bad).is_err(),
            "ii::format must also reject {label}"
        );
    }

    let escaped = ii::parse("\"hello\\u{7f}world\"").expect("escaped DEL must parse");
    assert_eq!(escaped, ii::IIValue::Str("hello\x7fworld".to_string()));
    let emitted = escaped.to_string_compact();
    assert_eq!(emitted, "\"hello\\u{7f}world\"");
    assert_eq!(ii::parse(&emitted).expect("round-trip escaped DEL"), escaped);
}

#[test]
fn wave12d_p2b_backing_trait_alias_collision_preserves_canonical_effect_and_arity() {
    // 1. Separate module `m` defines private effectful `trait Secret[a] can e`,
    //    impure `impl Secret for Int can Log`, pure-constrained `run-pure`, and
    //    exports an unrelated pure `trait Other[a]` aliased as `Secret`
    //    (`@pub { Log, Other as Secret, run-pure }`). Calling `run-pure 1` downstream
    //    must be statically rejected because canonical `Secret` is effectful
    //    and `impl Secret for Int can Log` violates the pure constraint.
    let alias_eff_mod = mk_mod(
        "alias_eff",
        r#"
@pub { Log, Other as Secret, run-pure }

effect Log

trait Secret[a] can e = do
    secret-op :: a -> Int can e
end

impl Secret for Int can Log do
    secret-op = x -> do
        Log x
        x
    end
end

impl Secret for Bool do
    secret-op = _ -> 42
end

trait Other[a] = do
    other-op :: a -> Int
end

run-pure :: Secret[a] => a -> Int
run-pure = x -> secret-op x
"#,
    );

    // Positive control: pure `Bool` impl works cleanly under every import form.
    for (label, main_src) in [
        ("sep selective pure ok", "use alias_eff.{ run-pure }\nrun-pure true\n"),
        (
            "sep selective Secret + run-pure pure ok",
            "use alias_eff.{ Secret, run-pure }\nrun-pure true\n",
        ),
        ("sep wildcard pure ok", "use alias_eff.{..}\nrun-pure true\n"),
    ] {
        let m = Module::from_parts(
            Source::named(main_src, "main.kk"),
            vec![alias_eff_mod.clone()],
        );
        assert_eq!(eval_module(&m), Data::Integer(42), "{label}");
    }

    for (label, main_src) in [
        ("sep selective run-pure", "use alias_eff.{ run-pure }\nrun-pure 1\n"),
        (
            "sep selective Secret + run-pure",
            "use alias_eff.{ Secret, run-pure }\nrun-pure 1\n",
        ),
        ("sep wildcard run-pure", "use alias_eff.{..}\nrun-pure 1\n"),
    ] {
        let m = Module::from_parts(
            Source::named(main_src, "main.kk"),
            vec![alias_eff_mod.clone()],
        );
        let err = typecheck_module_with_prelude(&m)
            .expect_err(&format!("{label}: impure Secret impl must be rejected for run-pure"));
        let msg = err.to_string();
        assert!(
            !msg.contains("does not export")
                && !msg.contains("Unknown trait")
                && (msg.contains("Log") || msg.contains("effect") || msg.contains("Effect")),
            "{label}: expected effect rejection for Log, got: {msg}"
        );
    }

    // 2. Inline `mod` variants: `@pub { Log, Other as Secret, run-pure }` and
    //    nested wrapper module re-exporting `Other as Secret` alongside `go`
    //    must preserve canonical `Secret` and reject `run-pure 1` / `go 1`.
    let inline_pub_alias_base = r#"
m = module do
    @pub { Log, Other as Secret, run-pure }

    effect Log

    trait Secret[a] can e = do
        secret-op :: a -> Int can e
    end

    impl Secret for Int can Log do
        secret-op = x -> do
            Log x
            x
        end
    end

    impl Secret for Bool do
        secret-op = _ -> 42
    end

    trait Other[a] = do
        other-op :: a -> Int
    end

    run-pure :: Secret[a] => a -> Int
    run-pure = x -> secret-op x
end
"#;
    let inline_wrapper_alias_base = r#"
base = module do
    @pub { Log, Other, run-pure }

    effect Log

    trait Secret[a] can e = do
        secret-op :: a -> Int can e
    end

    impl Secret for Int can Log do
        secret-op = x -> do
            Log x
            x
        end
    end

    impl Secret for Bool do
        secret-op = _ -> 42
    end

    trait Other[a] = do
        other-op :: a -> Int
    end

    run-pure :: Secret[a] => a -> Int
    run-pure = x -> secret-op x
end

wrapper = module do
    @pub { go }
    @pub use base.{ Other as Secret, run-pure }
    go = x -> run-pure x
end
"#;
    assert_eq!(
        eval_script(&format!("{inline_pub_alias_base}\nuse m.{{ run-pure }}\nrun-pure true\n")),
        Data::Integer(42)
    );
    assert_eq!(
        eval_script(&format!("{inline_pub_alias_base}\nuse m.{{ Secret, run-pure }}\nrun-pure true\n")),
        Data::Integer(42)
    );
    assert_eq!(
        eval_script(&format!("{inline_wrapper_alias_base}\nuse wrapper.{{ Secret, go }}\ngo true\n")),
        Data::Integer(42)
    );

    for (label, src) in [
        (
            "inline @pub selective",
            format!("{inline_pub_alias_base}\nuse m.{{ run-pure }}\nrun-pure 1\n"),
        ),
        (
            "inline @pub with alias",
            format!("{inline_pub_alias_base}\nuse m.{{ Secret, run-pure }}\nrun-pure 1\n"),
        ),
        (
            "inline wrapper re-exporting alias",
            format!("{inline_wrapper_alias_base}\nuse wrapper.{{ Secret, go }}\ngo 1\n"),
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(&src))
            .expect_err(&format!("{label}: impure Secret impl must be rejected"));
        let msg = err.to_string();
        assert!(
            !msg.contains("does not export")
                && !msg.contains("Unknown trait")
                && (msg.contains("Log") || msg.contains("effect") || msg.contains("Effect")),
            "{label}: expected effect rejection for Log, got: {msg}"
        );
    }

    // 3. Multi-parameter private `trait Secret[a, b]` under surface alias
    //    collision with 1-parameter `@pub { Other as Secret, secret-pair, Pub-Wrap, run-wrap }`:
    //    canonical 2-param `Secret` must remain visible to multi-param
    //    generalization and unique-impl improvement even when `Secret` (= `Other`)
    //    is imported into surface scope.
    let alias_multi_mod = mk_mod(
        "alias_multi",
        r#"
@pub { Other as Secret, secret-pair, Pub-Wrap, run-wrap }

trait Secret[a, b] = do
    secret-pair :: a -> b -> Int
end

impl Secret for [Int, String] do
    secret-pair = n s -> n + str-len s
end

trait Other[a] = do
    other-op :: a -> Int
end

trait Pub-Wrap[x] = do
    run-wrap :: x -> Int
end

impl Secret[a, b] => Pub-Wrap for (a, b) do
    run-wrap = p -> match p do
        | (x, y) -> secret-pair x y
    end
end
"#,
    );
    let alias_multi_main = Module::from_parts(
        Source::named(
            r#"
use alias_multi.{ Secret, secret-pair, Pub-Wrap, run-wrap }

use-gen-wrap = a b -> run-wrap (a, b)
use-gen-direct = a b -> secret-pair a b
use-improve = x -> secret-pair x "abc"
(use-gen-wrap 39 "abc", use-gen-direct 39 "abc", use-improve 39)
"#,
            "main.kk",
        ),
        vec![alias_multi_mod.clone()],
    );
    let mut cache = ModuleCache::new();
    assert_eq!(
        eval_module_cached(&alias_multi_main, &mut cache),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42), Data::Integer(42)])
    );
    assert_eq!(
        eval_module_cached(&alias_multi_main, &mut cache),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42), Data::Integer(42)])
    );

    // Surface `Secret` remains 1-parameter `Other` (never exposes private 2-param `Secret`).
    let alias_multi_surface_err = Module::from_parts(
        Source::named(
            r#"
use alias_multi.{ Secret, secret-pair }
f :: Secret[a, b] => a -> b -> Int
f = a b -> secret-pair a b
f 1 "a"
"#,
            "main.kk",
        ),
        vec![alias_multi_mod],
    );
    let err_arity = typecheck_module_with_prelude(&alias_multi_surface_err)
        .expect_err("surface alias Secret is 1-param Other, not private 2-param Secret");
    assert!(
        err_arity
            .to_string()
            .contains("Trait `Secret` takes 1 type parameter(s), found 2"),
        "unexpected error: {err_arity}"
    );

    let alias_multi_inline = r#"
m = module do
    @pub { Other as Secret, secret-pair, Pub-Wrap, run-wrap }

    trait Secret[a, b] = do
        secret-pair :: a -> b -> Int
    end

    impl Secret for [Int, String] do
        secret-pair = n s -> n + str-len s
    end

    trait Other[a] = do
        other-op :: a -> Int
    end

    trait Pub-Wrap[x] = do
        run-wrap :: x -> Int
    end

    impl Secret[a, b] => Pub-Wrap for (a, b) do
        run-wrap = p -> match p do
            | (x, y) -> secret-pair x y
        end
    end
end

use m.{ Secret, secret-pair, Pub-Wrap, run-wrap }

use-gen-wrap = a b -> run-wrap (a, b)
use-gen-direct = a b -> secret-pair a b
use-improve = x -> secret-pair x "abc"
(use-gen-wrap 39 "abc", use-gen-direct 39 "abc", use-improve 39)
"#;
    assert_eq!(
        eval_script(alias_multi_inline),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42), Data::Integer(42)])
    );
}

#[test]
fn wave12d_p2b_r2_public_impl_backing_shadowing_and_mixed_use_alias_preservation() {
    let assert_effect_rejected = |err: &dyn std::fmt::Display, label: &str| {
        let msg = err.to_string();
        assert!(
            !msg.contains("does not export")
                && !msg.contains("Unknown trait")
                && (msg.contains("Log") || msg.contains("effect") || msg.contains("Effect")),
            "{label}: expected effect rejection for Log, got: {msg}"
        );
    };

    // High-1a (effect escape via unimported public constraint trait of exported impl):
    // Module `m` exports `@pub { Log, Secret, Wrap, wrap-op }`. Consumer imports
    // only `wrap-op`, generalizes `f = a -> wrap-op [a]`, and applies `f 1`.
    // `Secret`'s canonical effect-param metadata must be imported into private
    // `backing_trait_defs` so `f 1` is statically rejected for impure `Log`,
    // while `f true` evaluates cleanly to `42` and `Secret` remains absent from
    // surface `trait_defs`.
    let pub_eff_wrap_mod = mk_mod(
        "pub_eff_wrap",
        r#"
@pub { Log, Secret, Wrap, wrap-op }

effect Log

trait Secret[a] can e = do
    secret-op :: a -> Int can e
end

impl Secret for Int can Log do
    secret-op = x -> do
        Log x
        x
    end
end

impl Secret for Bool do
    secret-op = _ -> 42
end

trait Wrap[x] = do
    wrap-op :: x -> Int
end

impl Secret[a] => Wrap for List[a] do
    wrap-op = xs -> match xs do
        | [x, .._] -> secret-op x
        | [] -> 0
    end
end
"#,
    );
    let high1a_sep_pure = Module::from_parts(
        Source::named("use pub_eff_wrap.{ wrap-op }\nf = a -> wrap-op [a]\nf true\n", "main.kk"),
        vec![pub_eff_wrap_mod.clone()],
    );
    assert_eq!(eval_module(&high1a_sep_pure), Data::Integer(42));

    let high1a_sep_eff = Module::from_parts(
        Source::named(
            r#"
use pub_eff_wrap.{ wrap-op }

f = a -> wrap-op [a]
f 1
"#,
            "main.kk",
        ),
        vec![pub_eff_wrap_mod.clone()],
    );
    let err_h1a_sep = typecheck_module_with_prelude(&high1a_sep_eff)
        .expect_err("High-1a sep: impure Log impl for unimported public Secret must be rejected");
    assert_effect_rejected(&err_h1a_sep, "High-1a sep");

    let high1a_sep_no_leak = Module::from_parts(
        Source::named(
            r#"
use pub_eff_wrap.{ wrap-op }

impl Secret for String do
    secret-op = s -> str-len s
end
1
"#,
            "main.kk",
        ),
        vec![pub_eff_wrap_mod],
    );
    let err_h1a_leak = typecheck_module_with_prelude(&high1a_sep_no_leak)
        .expect_err("High-1a sep: use m.{ wrap-op } must not leak unimported Secret onto surface");
    assert!(
        err_h1a_leak.to_string().contains("Unknown trait `Secret`"),
        "High-1a sep leak: expected Unknown trait `Secret`, got: {err_h1a_leak}"
    );

    let high1a_inline_base = r#"
m = module do
    @pub { Log, Secret, Wrap, wrap-op }

    effect Log

    trait Secret[a] can e = do
        secret-op :: a -> Int can e
    end

    impl Secret for Int can Log do
        secret-op = x -> do
            Log x
            x
        end
    end

    impl Secret for Bool do
        secret-op = _ -> 42
    end

    trait Wrap[x] = do
        wrap-op :: x -> Int
    end

    impl Secret[a] => Wrap for List[a] do
        wrap-op = xs -> match xs do
            | [x, .._] -> secret-op x
            | [] -> 0
        end
    end
end
"#;
    assert_eq!(
        eval_script(&format!("{high1a_inline_base}\nuse m.{{ wrap-op }}\nf = a -> wrap-op [a]\nf true\n")),
        Data::Integer(42)
    );
    let err_h1a_inline = typecheck_with_prelude(Source::source(&format!(
        "{high1a_inline_base}\nuse m.{{ wrap-op }}\nf = a -> wrap-op [a]\nf 1\n"
    )))
    .expect_err("High-1a inline: impure Log impl for unimported public Secret must be rejected");
    assert_effect_rejected(&err_h1a_inline, "High-1a inline");

    let err_h1a_in_leak = typecheck_with_prelude(Source::source(&format!(
        "{high1a_inline_base}\nuse m.{{ wrap-op }}\nimpl Secret for String do\n    secret-op = s -> str-len s\nend\n1\n"
    )))
    .expect_err("High-1a inline: use m.{ wrap-op } must not leak unimported Secret");
    assert!(
        err_h1a_in_leak
            .to_string()
            .contains("Unknown trait `Secret`"),
        "High-1a inline leak: expected Unknown trait `Secret`, got: {err_h1a_in_leak}"
    );

    // High-1b (multi-param generalization via unimported public constraint trait):
    // Module `m` exports `@pub { Secret, Wrap, wrap-op }` with 2-param `Secret[a, b]`.
    // Consumer imports only `wrap-op` and generalizes `f = a b -> wrap-op (a, b)`.
    let pub_multi_wrap_mod = mk_mod(
        "pub_multi_wrap",
        r#"
@pub { Secret, Wrap, wrap-op }

trait Secret[a, b] = do
    secret-pair :: a -> b -> Int
end

impl Secret for [Int, String] do
    secret-pair = n s -> n + str-len s
end

trait Wrap[x] = do
    wrap-op :: x -> Int
end

impl Secret[a, b] => Wrap for (a, b) do
    wrap-op = p -> match p do
        | (x, y) -> secret-pair x y
    end
end
"#,
    );
    let high1b_sep = Module::from_parts(
        Source::named(
            r#"
use pub_multi_wrap.{ wrap-op }

f = a b -> wrap-op (a, b)
f 39 "abc"
"#,
            "main.kk",
        ),
        vec![pub_multi_wrap_mod.clone()],
    );
    let mut cache = ModuleCache::new();
    assert_eq!(eval_module_cached(&high1b_sep, &mut cache), Data::Integer(42));
    assert_eq!(eval_module_cached(&high1b_sep, &mut cache), Data::Integer(42));

    let high1b_sep_no_leak = Module::from_parts(
        Source::named(
            r#"
use pub_multi_wrap.{ wrap-op }

impl Secret for [String, Int] do
    secret-pair = s n -> n + str-len s
end
1
"#,
            "main.kk",
        ),
        vec![pub_multi_wrap_mod],
    );
    let err_h1b_leak = typecheck_module_with_prelude(&high1b_sep_no_leak)
        .expect_err("High-1b sep: use m.{ wrap-op } must not leak multi-param Secret onto surface");
    assert!(
        err_h1b_leak.to_string().contains("Unknown trait `Secret`"),
        "High-1b sep leak: expected Unknown trait `Secret`, got: {err_h1b_leak}"
    );

    let high1b_inline = r#"
m = module do
    @pub { Secret, Wrap, wrap-op }

    trait Secret[a, b] = do
        secret-pair :: a -> b -> Int
    end

    impl Secret for [Int, String] do
        secret-pair = n s -> n + str-len s
    end

    trait Wrap[x] = do
        wrap-op :: x -> Int
    end

    impl Secret[a, b] => Wrap for (a, b) do
        wrap-op = p -> match p do
            | (x, y) -> secret-pair x y
        end
    end
end

use m.{ wrap-op }
f = a b -> wrap-op (a, b)
f 39 "abc"
"#;
    assert_eq!(eval_script(high1b_inline), Data::Integer(42));

    // High-2a (in-module alias shadowing of a locally declared effectful trait):
    // Module `m` defines `trait Secret[a] can e`, `impl Secret for Int can Log`,
    // `run-pure :: Secret[a] => a -> Int`, followed by `use dep.{ Other as Secret }`
    // across separate `@pub` (both hiding and exporting shadowed `Secret`) and
    // inline `mod`.
    let dep_other = mk_mod(
        "dep_other",
        r#"
@pub { Other, other-op }

trait Other[a] = do
    other-op :: a -> Int
end
"#,
    );
    let inmod_shadow_pub = mk_mod(
        "inmod_shadow_pub",
        r#"
@pub { Log, run-pure }

effect Log

trait Secret[a] can e = do
    secret-op :: a -> Int can e
end

impl Secret for Int can Log do
    secret-op = x -> do
        Log x
        x
    end
end

impl Secret for Bool do
    secret-op = _ -> 42
end

run-pure :: Secret[a] => a -> Int
run-pure = x -> secret-op x

use dep_other.{ Other as Secret }
"#,
    );
    let inmod_shadow_pub_with_alias = mk_mod(
        "inmod_shadow_pub_alias",
        r#"
@pub { Log, Secret, run-pure }

effect Log

trait Secret[a] can e = do
    secret-op :: a -> Int can e
end

impl Secret for Int can Log do
    secret-op = x -> do
        Log x
        x
    end
end

impl Secret for Bool do
    secret-op = _ -> 42
end

run-pure :: Secret[a] => a -> Int
run-pure = x -> secret-op x

use dep_other.{ Other as Secret }
"#,
    );
    let high2a_sep_pure = Module::from_parts(
        Source::named("use inmod_shadow_pub.{ run-pure }\nrun-pure true\n", "main.kk"),
        vec![dep_other.clone(), inmod_shadow_pub.clone()],
    );
    assert_eq!(eval_module(&high2a_sep_pure), Data::Integer(42));

    let high2a_sep_pub = Module::from_parts(
        Source::named("use inmod_shadow_pub.{ run-pure }\nrun-pure 1\n", "main.kk"),
        vec![dep_other.clone(), inmod_shadow_pub],
    );
    let err_h2a_sep = typecheck_module_with_prelude(&high2a_sep_pub)
        .expect_err("High-2a sep @pub: in-module alias shadow must preserve canonical Secret");
    assert_effect_rejected(&err_h2a_sep, "High-2a sep @pub");

    let high2a_sep_alias_pure = Module::from_parts(
        Source::named(
            "use inmod_shadow_pub_alias.{ Secret, run-pure }\nrun-pure true\n",
            "main.kk",
        ),
        vec![dep_other.clone(), inmod_shadow_pub_with_alias.clone()],
    );
    assert_eq!(eval_module(&high2a_sep_alias_pure), Data::Integer(42));

    let high2a_sep_alias_eff = Module::from_parts(
        Source::named(
            "use inmod_shadow_pub_alias.{ Secret, run-pure }\nrun-pure 1\n",
            "main.kk",
        ),
        vec![dep_other, inmod_shadow_pub_with_alias],
    );
    let err_h2a_sep_alias = typecheck_module_with_prelude(&high2a_sep_alias_eff)
        .expect_err("High-2a sep @pub with exported alias Secret must reject impure run-pure 1");
    assert_effect_rejected(&err_h2a_sep_alias, "High-2a sep @pub with alias");

    let high2a_inline_pub_base = r#"
dep = module do
    @pub { Other, other-op }

    trait Other[a] = do
        other-op :: a -> Int
    end
end

m = module do
    @pub { Log, run-pure }

    effect Log

    trait Secret[a] can e = do
        secret-op :: a -> Int can e
    end

    impl Secret for Int can Log do
        secret-op = x -> do
            Log x
            x
        end
    end

    impl Secret for Bool do
        secret-op = _ -> 42
    end

    run-pure :: Secret[a] => a -> Int
    run-pure = x -> secret-op x

    use dep.{ Other as Secret }
end
"#;
    let high2a_inline_pub_alias_base = r#"
dep = module do
    @pub { Other, other-op }

    trait Other[a] = do
        other-op :: a -> Int
    end
end

m = module do
    @pub { Log, Secret, run-pure }

    effect Log

    trait Secret[a] can e = do
        secret-op :: a -> Int can e
    end

    impl Secret for Int can Log do
        secret-op = x -> do
            Log x
            x
        end
    end

    impl Secret for Bool do
        secret-op = _ -> 42
    end

    run-pure :: Secret[a] => a -> Int
    run-pure = x -> secret-op x

    use dep.{ Other as Secret }
end
"#;
    assert_eq!(
        eval_script(&format!("{high2a_inline_pub_base}\nuse m.{{ run-pure }}\nrun-pure true\n")),
        Data::Integer(42)
    );
    assert_eq!(
        eval_script(&format!(
            "{high2a_inline_pub_alias_base}\nuse m.{{ Secret, run-pure }}\nrun-pure true\n"
        )),
        Data::Integer(42)
    );

    for (label, src) in [
        (
            "High-2a inline @pub selective",
            format!("{high2a_inline_pub_base}\nuse m.{{ run-pure }}\nrun-pure 1\n"),
        ),
        (
            "High-2a inline @pub alias selective",
            format!("{high2a_inline_pub_alias_base}\nuse m.{{ run-pure }}\nrun-pure 1\n"),
        ),
        (
            "High-2a inline @pub alias both",
            format!("{high2a_inline_pub_alias_base}\nuse m.{{ Secret, run-pure }}\nrun-pure 1\n"),
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(&src))
            .expect_err(&format!("{label}: impure Secret impl must be rejected"));
        assert_effect_rejected(&err, label);
    }

    // High-2b (sequential consumer `use` shadowing) & Medium-1 (mixed `use` surface alias):
    // Module `m` exports `@pub { Log, Secret, Other, other-op, run-pure }`.
    let mixed_mod = mk_mod(
        "mixed_alias_mod",
        r#"
@pub { Log, Secret, Other, other-op, run-pure }

effect Log

trait Secret[a] can e = do
    secret-op :: a -> Int can e
end

impl Secret for Int can Log do
    secret-op = x -> do
        Log x
        x
    end
end

impl Secret for Bool do
    secret-op = _ -> 42
end

trait Other[a, b] = do
    other-op :: a -> b -> Int
end

run-pure :: Secret[a] => a -> Int
run-pure = x -> secret-op x
"#,
    );

    // High-2b: sequential `use m.{ run-pure }` then `use m.{ Other as Secret }`.
    let high2b_sep_pure = Module::from_parts(
        Source::named(
            "use mixed_alias_mod.{ run-pure }\nuse mixed_alias_mod.{ Other as Secret }\nrun-pure true\n",
            "main.kk",
        ),
        vec![mixed_mod.clone()],
    );
    assert_eq!(eval_module(&high2b_sep_pure), Data::Integer(42));

    let high2b_sep = Module::from_parts(
        Source::named(
            r#"
use mixed_alias_mod.{ run-pure }
use mixed_alias_mod.{ Other as Secret }

run-pure 1
"#,
            "main.kk",
        ),
        vec![mixed_mod.clone()],
    );
    let err_h2b_sep = typecheck_module_with_prelude(&high2b_sep)
        .expect_err("High-2b sep: sequential alias shadow must still reject impure run-pure 1");
    assert_effect_rejected(&err_h2b_sep, "High-2b sep");

    let high2b_inline_base = r#"
m = module do
    @pub { Log, Secret, Other, other-op, run-pure }

    effect Log

    trait Secret[a] can e = do
        secret-op :: a -> Int can e
    end

    impl Secret for Int can Log do
        secret-op = x -> do
            Log x
            x
        end
    end

    impl Secret for Bool do
        secret-op = _ -> 42
    end

    trait Other[a, b] = do
        other-op :: a -> b -> Int
    end

    run-pure :: Secret[a] => a -> Int
    run-pure = x -> secret-op x
end
"#;
    assert_eq!(
        eval_script(&format!(
            "{high2b_inline_base}\nuse m.{{ run-pure }}\nuse m.{{ Other as Secret }}\nrun-pure true\n"
        )),
        Data::Integer(42)
    );
    let err_h2b_inline = typecheck_with_prelude(Source::source(&format!(
        "{high2b_inline_base}\nuse m.{{ run-pure }}\nuse m.{{ Other as Secret }}\nrun-pure 1\n"
    )))
    .expect_err("High-2b inline: sequential alias shadow must still reject impure run-pure 1");
    assert_effect_rejected(&err_h2b_inline, "High-2b inline");

    // Bonus High-2 alias-mirror check: `use dep.{ Other as Alias }` where `Other`
    // is effectful preserves canonical `Other` in `backing_trait_defs` (so pure
    // `f :: Alias[a] => a -> Int` still rejects impure `Log` impl while accepting
    // pure `Bool`) without leaking unimported surface name `Other`.
    let eff_other_mod = mk_mod(
        "eff_other",
        r#"
@pub { Log, Other, other-op }

effect Log

trait Other[a] can e = do
    other-op :: a -> Int can e
end

impl Other for Int can Log do
    other-op = x -> do
        Log x
        x
    end
end

impl Other for Bool do
    other-op = _ -> 42
end
"#,
    );
    let alias_mirror_pure = Module::from_parts(
        Source::named(
            r#"
use eff_other.{ Other as Alias, other-op }

f :: Alias[a] => a -> Int
f = x -> other-op x
f true
"#,
            "main.kk",
        ),
        vec![eff_other_mod.clone()],
    );
    assert_eq!(eval_module(&alias_mirror_pure), Data::Integer(42));

    let alias_mirror_eff = Module::from_parts(
        Source::named(
            r#"
use eff_other.{ Other as Alias, other-op }

f :: Alias[a] => a -> Int
f = x -> other-op x
f 1
"#,
            "main.kk",
        ),
        vec![eff_other_mod.clone()],
    );
    let err_alias_mirror = typecheck_module_with_prelude(&alias_mirror_eff)
        .expect_err("aliased effectful trait bound Alias[a] must reject impure Log impl");
    assert_effect_rejected(&err_alias_mirror, "alias mirror");

    let alias_no_surface_leak = Module::from_parts(
        Source::named(
            r#"
use eff_other.{ Other as Alias }

impl Other for String do
    other-op = s -> str-len s
end
1
"#,
            "main.kk",
        ),
        vec![eff_other_mod],
    );
    let err_alias_leak = typecheck_module_with_prelude(&alias_no_surface_leak)
        .expect_err("use dep.{ Other as Alias } must not leak Other onto surface");
    assert!(
        err_alias_leak.to_string().contains("Unknown trait `Other`"),
        "alias leak: expected Unknown trait `Other`, got: {err_alias_leak}"
    );

    // Medium-1: mixed `use m.{ Other as Secret, run-pure }` (and reversed order)
    // must keep surface `Secret` bound to 2-parameter `Other` (never clobbered by
    // `m`'s 1-parameter `Secret`), while STILL rejecting `run-pure 1` for `Log`.
    for (label, main_src) in [
        (
            "Medium-1 sep Other as Secret then run-pure (surface check)",
            r#"
use mixed_alias_mod.{ Other as Secret, other-op, run-pure }

impl Secret for [Int, String] do
    other-op = n s -> n + str-len s
end

(other-op 39 "abc", run-pure true)
"#,
        ),
        (
            "Medium-1 sep run-pure then Other as Secret (surface check)",
            r#"
use mixed_alias_mod.{ run-pure, Other as Secret, other-op }

impl Secret for [Int, String] do
    other-op = n s -> n + str-len s
end

(other-op 39 "abc", run-pure true)
"#,
        ),
    ] {
        let m = Module::from_parts(
            Source::named(main_src, "main.kk"),
            vec![mixed_mod.clone()],
        );
        assert_eq!(
            eval_module(&m),
            Data::tuple(vec![Data::Integer(42), Data::Integer(42)]),
            "{label}"
        );
    }

    for (label, main_src) in [
        (
            "Medium-1 sep Other as Secret then run-pure (effect check)",
            "use mixed_alias_mod.{ Other as Secret, run-pure }\nrun-pure 1\n",
        ),
        (
            "Medium-1 sep run-pure then Other as Secret (effect check)",
            "use mixed_alias_mod.{ run-pure, Other as Secret }\nrun-pure 1\n",
        ),
    ] {
        let m = Module::from_parts(
            Source::named(main_src, "main.kk"),
            vec![mixed_mod.clone()],
        );
        let err = typecheck_module_with_prelude(&m)
            .expect_err(&format!("{label}: impure run-pure 1 must be rejected"));
        assert_effect_rejected(&err, label);
    }

    // Inline `mod` mirror of Medium-1: surface `Secret` remains 2-param `Other`
    // and `run-pure 1` remains rejected.
    let med1_inline_surface_ok = format!(
        "{high2b_inline_base}\nuse m.{{ Other as Secret, other-op, run-pure }}\nimpl Secret for [Int, String] do\n    other-op = n s -> n + str-len s\nend\n(other-op 39 \"abc\", run-pure true)\n"
    );
    assert_eq!(
        eval_script(&med1_inline_surface_ok),
        Data::tuple(vec![Data::Integer(42), Data::Integer(42)])
    );

    let med1_inline_eff_err = format!(
        "{high2b_inline_base}\nuse m.{{ Other as Secret, run-pure }}\nrun-pure 1\n"
    );
    let err_med1_inline = typecheck_with_prelude(Source::source(&med1_inline_eff_err))
        .expect_err("Medium-1 inline: impure run-pure 1 must be rejected");
    assert_effect_rejected(&err_med1_inline, "Medium-1 inline");
}
