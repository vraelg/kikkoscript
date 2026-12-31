//! Wave 12C Stage 2B-1 integration tests covering:
//! - Soundness Item A (`TODO.md:113`): canonical export and sealing of
//!   transitively referenced private nominal types across separate compilation
//!   (`internal_nominal_defs`) and bare-vs-qualified guard for built-in nominal
//!   types in `named_types_match`.
//! - Soundness Item B (`TODO.md:114`): auto-loading `std.json` / `std.ii` on
//!   raw `json-*` / `ii-*` builtins and rigid `__kikko_unloaded::*` sentinel
//!   rejection in prelude-less mode.
//! - Flattened prelude macro parity (`if-let`, `when-match`, `when-pipe`,
//!   `some-pipe`) and `prelude.kk` formatting idempotence.

use kikkoscript::{
    compile_module_with_prelude, compile_module_with_prelude_cache, compile_with_prelude,
    compile_with_prelude_checked, format_source, std_json_source, typecheck_source,
    typecheck_with_prelude, Data, Effect, Fiber, Host, Inject, Module, ModuleCache, ResumeSignal,
    Session, Source, PRELUDE_SOURCE,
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
            "kk_wave12c_2b1_{}_{}_{}_{}",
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

fn eval_checked(src: &str) -> Data {
    let (closure, _ty) =
        compile_with_prelude_checked(Source::source(src)).expect("compile with prelude checked");
    Fiber::init(closure)
        .with_step_budget(500_000)
        .eval()
        .expect("eval checked source")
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

// ---------------------------------------------------------------------------
// Soundness Item A: private nominal types (`internal_nominal_defs`) & guards
// ---------------------------------------------------------------------------

#[test]
fn std_concurrency_private_opaque_tokens_are_canonical_and_unforgeable() {
    // Valid std.concurrency program using scope/fork/yield/await works cleanly.
    let ok = eval_checked(
        r#"
use std.concurrency.{ scope, fork, await, yield }

scope (s -> do
    t1 = fork s (-> do
        yield s
        20
    end)
    t2 = fork s (-> 22)
    await s t1 + await s t2
end)
"#,
    );
    assert_eq!(ok, Data::Integer(42));

    // External code cannot construct private opaque `Scope-Token` or `Coop-Continue`.
    let ctor_err = typecheck_with_prelude(Source::source(
        r#"
use std.concurrency.protocol.{ Coop-Yield }
Coop-Yield (Scope-Token (_ -> ()))
"#,
    ));
    assert!(
        ctor_err.is_err(),
        "external code must not construct private opaque Scope-Token"
    );

    // A user-defined `type Scope-Token = | Fake` must never unify with
    // `std.concurrency`'s canonical private `Scope-Token` on `Coop-Yield`.
    let forge_token_err = typecheck_with_prelude(Source::source(
        r#"
use std.concurrency.protocol.{ Coop-Yield }
type Scope-Token = | Fake
Coop-Yield Fake
"#,
    ));
    assert!(
        forge_token_err.is_err(),
        "user shadow `type Scope-Token = | Fake` must not unify with std.concurrency Scope-Token"
    );

    // Same for `Coop-Check` and `Coop-Sig`: a user shadow `type Coop-Sig` must
    // not forge the resume value of a `Coop-Check` handler.
    let forge_sig_err = typecheck_with_prelude(Source::source(
        r#"
use std.concurrency.protocol.{ Coop-Check }
type Coop-Sig = | Fake-Sig
do
    on-effect k do
        | Coop-Check _ -> k.resume Fake-Sig
    end
    0
end
"#,
    ));
    assert!(
        forge_sig_err.is_err(),
        "user shadow `type Coop-Sig = | Fake-Sig` must not unify with std.concurrency Coop-Sig"
    );
}

#[test]
fn separate_compilation_exports_and_seals_private_nominal_defs_transitively() {
    let dir = TempDir::new("internal_nominal_defs");
    dir.write(
        "vault.kk",
        r#"
@pub { Vault-Op, make-cap, make-box, open-box, wrap-tag, unwrap-tag }

opaque type Secret-Cap = | Secret-Cap Int
opaque record Secret-Box = { raw :: Int }
type Hidden-Tag[a] = | Hidden-Tag a

effect Vault-Op

make-cap = n -> Secret-Cap n
make-box = cap -> match cap do
    | Secret-Cap n -> Secret-Box { raw = n * 2 }
end
open-box :: Secret-Box -> Int
open-box = b -> b.raw
wrap-tag = x -> Hidden-Tag x
unwrap-tag = t -> match t do
    | Hidden-Tag x -> x
end

_witness = -> do
    on-effect k do
        | Vault-Op cap -> k.resume (make-box cap)
    end
    open-box (Vault-Op (make-cap 1))
end
"#,
    );
    dir.write(
        "mid.kk",
        r#"
@pub { relay-cap, relay-make-box, relay-open, relay-tag, relay-untag, Vault-Op }
use vault.{ Vault-Op, make-cap, make-box, open-box, wrap-tag, unwrap-tag }

relay-cap = n -> make-cap n
relay-make-box = c -> make-box c
relay-open = b -> open-box b
relay-tag = x -> wrap-tag x
relay-untag = t -> unwrap-tag t
"#,
    );
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-cap, relay-make-box, relay-open, relay-tag, relay-untag, Vault-Op }

val1 = do
    on-effect k do
        | Vault-Op c -> k.resume (relay-make-box c)
    end
    relay-open (Vault-Op (relay-cap 21))
end

val2 = relay-untag (relay-tag 7)
(val1, val2)
"#,
    );

    let mut cache = ModuleCache::new();
    let out1 = eval_module(&dir, &mut cache);
    assert_eq!(out1, Data::tuple(vec![Data::Integer(42), Data::Integer(7)]));
    assert_eq!(cache.misses(), 2);

    // Second compile hits cache for both `vault` and `mid` while preserving
    // `internal_nominal_defs`.
    let out2 = eval_module(&dir, &mut cache);
    assert_eq!(out2, out1);
    assert_eq!(cache.hits(), 2);

    // Attack 1: external code cannot project `.raw` from private `opaque record Secret-Box`.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-cap, relay-make-box }
b = relay-make-box (relay-cap 5)
b.raw
"#,
    );
    let m1 = dir.load_module();
    assert!(
        compile_module_with_prelude_cache(&m1, &mut cache).is_err(),
        "external code must not project fields of private opaque Secret-Box"
    );

    // Attack 1b: external structural record projection `x -> x.raw` must also fail on sealed Secret-Box.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-cap, relay-make-box }
peek = x -> x.raw
peek (relay-make-box (relay-cap 5))
"#,
    );
    let m1b = dir.load_module();
    assert!(
        compile_module_with_prelude_cache(&m1b, &mut cache).is_err(),
        "external structural field projection must not bypass sealing on private opaque Secret-Box"
    );

    // Attack 2: external shadow `type Secret-Cap = | Forged` must not unify with
    // `vault`'s private `Secret-Cap` through transitive re-export `mid`.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-make-box }
type Secret-Cap = | Forged
relay-make-box Forged
"#,
    );
    let m2 = dir.load_module();
    assert!(
        compile_module_with_prelude_cache(&m2, &mut cache).is_err(),
        "user shadow `type Secret-Cap = | Forged` must not unify with vault Secret-Cap"
    );

    // Attack 3: external shadow `type Secret-Cap` must not forge `Vault-Op` payload.
    dir.write(
        "main.kk",
        r#"
use mid.{ Vault-Op }
type Secret-Cap = | Forged
Vault-Op Forged
"#,
    );
    let m3 = dir.load_module();
    assert!(
        compile_module_with_prelude_cache(&m3, &mut cache).is_err(),
        "user shadow `type Secret-Cap = | Forged` must not forge Vault-Op effect argument"
    );

    // Attack 4: external code cannot construct `Hidden-Tag` directly.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-untag }
relay-untag (Hidden-Tag 1)
"#,
    );
    let m4 = dir.load_module();
    assert!(
        compile_module_with_prelude_cache(&m4, &mut cache).is_err(),
        "external code must not access unexported Hidden-Tag constructor"
    );
}

#[test]
fn builtin_nominal_types_never_match_user_qualified_shadows() {
    let dir = TempDir::new("builtin_shadow_guard");
    dir.write(
        "shadow.kk",
        r#"
@pub { Option, My-Some, My-None, Json, My-Json, II, My-II }
type Option[a] =
    | My-Some a
    | My-None
type Json = | My-Json
type II = | My-II
"#,
    );

    // Shadow `shadow::Option` must not unify with prelude `Option`.
    dir.write(
        "main.kk",
        r#"
use shadow.{ My-Some }
option-or 0 (My-Some 5)
"#,
    );
    let mut cache = ModuleCache::new();
    let m_opt = dir.load_module();
    assert!(
        compile_module_with_prelude_cache(&m_opt, &mut cache).is_err(),
        "user-qualified shadow::Option must never match built-in Option"
    );

    // Shadow `shadow::Json` must not unify with built-in `Json`.
    dir.write(
        "main.kk",
        r#"
use shadow.{ My-Json }
json-stringify My-Json
"#,
    );
    let m_json = dir.load_module();
    assert!(
        compile_module_with_prelude_cache(&m_json, &mut cache).is_err(),
        "user-qualified shadow::Json must never match built-in Json"
    );

    // Shadow `shadow::II` must not unify with built-in `II`.
    dir.write(
        "main.kk",
        r#"
use shadow.{ My-II }
ii-stringify My-II
"#,
    );
    let m_ii = dir.load_module();
    assert!(
        compile_module_with_prelude_cache(&m_ii, &mut cache).is_err(),
        "user-qualified shadow::II must never match built-in II"
    );
}

// ---------------------------------------------------------------------------
// Soundness Item B: raw `json-*` / `ii-*` triggers & rigid unloaded sentinels
// ---------------------------------------------------------------------------

#[test]
fn raw_json_and_ii_builtins_trigger_std_needs_and_enforce_nominal_types() {
    // Raw `json-parse` without `use std.json` auto-loads `std.json` and yields `Result[Json, String]`.
    let parsed_json = eval_checked(
        r#"
match json-parse "{\"a\": 42}" do
    | Ok v -> json-stringify v
    | Err _ -> "err"
end
"#,
    );
    assert_eq!(parsed_json, Data::string("{\"a\":42}"));

    // Raw `Json-Int` / `Json-Num` constructor labels trigger `std.json` without `use std.json`.
    let ctor_json = eval_checked("json-stringify (Json-Int 42)");
    assert_eq!(ctor_json, Data::string("42"));
    assert!(typecheck_with_prelude(Source::source("json-stringify (Json-Num 1.5e0)")).is_ok());

    // Raw `ii-parse` without `use std.ii` auto-loads `std.ii` and yields `Result[II, String]`.
    let parsed_ii = eval_checked(
        r#"
match ii-parse "42" do
    | Ok v -> ii-stringify v
    | Err _ -> "err"
end
"#,
    );
    assert_eq!(parsed_ii, Data::string("42"));

    // Raw `json-stringify` and `ii-stringify` reject non-Json / non-II values.
    assert!(
        typecheck_with_prelude(Source::source("json-stringify 123")).is_err(),
        "json-stringify must reject Int"
    );
    assert!(
        typecheck_with_prelude(Source::source("ii-stringify \"nope\"")).is_err(),
        "ii-stringify must reject String"
    );
}

#[test]
fn preludeless_json_and_ii_builtins_use_rigid_unloaded_sentinel() {
    // Without prelude, `Json` / `II` are absent from `type_defs`; `named_or_fresh`
    // must emit rigid `__kikko_unloaded::Json` / `__kikko_unloaded::II` rather than
    // a permissive `Ty::Var`.
    assert!(
        typecheck_source(Source::source("json-stringify 1")).is_err(),
        "prelude-less json-stringify must reject Int"
    );
    assert!(
        typecheck_source(Source::source("json-stringify \"hi\"")).is_err(),
        "prelude-less json-stringify must reject String"
    );
    assert!(
        typecheck_source(Source::source("ii-stringify 1")).is_err(),
        "prelude-less ii-stringify must reject Int"
    );
    assert!(
        typecheck_source(Source::source("f = x -> (json-stringify x, x + 1)")).is_err(),
        "prelude-less json-stringify argument must not unify with Int"
    );
    assert!(
        typecheck_source(Source::source("f = x -> (ii-stringify x, x + 1)")).is_err(),
        "prelude-less ii-stringify argument must not unify with Int"
    );

    // User shadow `type Json = | Fake` / `type II = | Fake` must never unify
    // with the rigid `__kikko_unloaded::*` sentinel.
    assert!(
        typecheck_source(Source::source("type Json = | Fake\njson-stringify Fake")).is_err(),
        "user `type Json` must not forge rigid __kikko_unloaded::Json"
    );
    assert!(
        typecheck_source(Source::source("type II = | Fake\nii-stringify Fake")).is_err(),
        "user `type II` must not forge rigid __kikko_unloaded::II"
    );

    // Consistent polymorphic forwarding of the rigid sentinel still typechecks cleanly.
    assert!(
        typecheck_source(Source::source("f = j -> json-stringify j")).is_ok(),
        "forwarding rigid __kikko_unloaded::Json parameter must typecheck"
    );
    assert!(
        typecheck_source(Source::source("f = v -> ii-stringify v")).is_ok(),
        "forwarding rigid __kikko_unloaded::II parameter must typecheck"
    );

    // Same enforcement via `Host::new().with_prelude(false).with_typecheck(true)`.
    let host = Host::new().with_prelude(false).with_typecheck(true);
    assert!(
        host.check_str("json-stringify 42").is_err(),
        "Host without prelude must reject json-stringify 42"
    );
    assert!(
        host.check_str("type II = | Fake\nii-stringify Fake").is_err(),
        "Host without prelude must reject shadowed II passed to ii-stringify"
    );
}

// ---------------------------------------------------------------------------
// Task 4: flattened prelude macro parity & prelude.kk formatting check
// ---------------------------------------------------------------------------

#[test]
fn flattened_prelude_macros_preserve_semantics_and_errors() {
    let out = eval_checked(
        r#"
a = if-let x = Some 10 do x + 5 else 0 end
b = if-let x = None do x + 5 else 99 end
c = if-let (x, y) = Some (3, 4) do x * y else 0 end
d = if-let _ = None do () end

e = when-match Ok n if n > 5 = Ok 12 do n * 2 else -1 end
f = when-match Ok n if n > 5 = Ok 2 do n * 2 else -1 end
g = when-match [h, .._] = [] do () end

h = when-pipe [1, 2, 3, 4, 5, 6] do
    | true -> filter is-even
    | false -> map (x -> x * 100)
    | true -> take 2
end

i = some-pipe (Some { :a { :b 7 } }) do
    | map-get :a
    | map-get :b
end
j = some-pipe (Some { :a {} }) do
    | map-get :a
    | map-get :b
end

(a, b, c, d, e, f, g, h, option-or -1 i, option-or -1 j)
"#,
    );
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::Integer(15),
            Data::Integer(99),
            Data::Integer(12),
            Data::Unit,
            Data::Integer(24),
            Data::Integer(-1),
            Data::Unit,
            Data::list(vec![Data::Integer(2), Data::Integer(4)]),
            Data::Integer(7),
            Data::Integer(-1),
        ])
    );

    // Diagnostic parity for malformed macro invocations.
    let dup_if_let = typecheck_with_prelude(Source::source(
        "if-let x = Some 1 do x else 2 else 3 end",
    ))
    .unwrap_err();
    assert!(
        dup_if_let.to_string().contains("Duplicate `else` branch in `if-let`"),
        "unexpected if-let error: {}",
        dup_if_let
    );

    let dup_when_match = typecheck_with_prelude(Source::source(
        "when-match Ok x = Ok 1 do x else 2 else 3 end",
    ))
    .unwrap_err();
    assert!(
        dup_when_match
            .to_string()
            .contains("Duplicate `else` branch in `when-match`"),
        "unexpected when-match error: {}",
        dup_when_match
    );

    let trailing_wp = typecheck_with_prelude(Source::source(
        "when-pipe [1] do | true -> list-reverse | end",
    ))
    .unwrap_err();
    assert!(
        trailing_wp
            .to_string()
            .contains("Unexpected trailing `|` in `when-pipe`"),
        "unexpected when-pipe error: {}",
        trailing_wp
    );

    let trailing_sp = typecheck_with_prelude(Source::source(
        "some-pipe (Some 1) do | Some | end",
    ))
    .unwrap_err();
    assert!(
        trailing_sp
            .to_string()
            .contains("Unexpected trailing `|` in `some-pipe`"),
        "unexpected some-pipe error: {}",
        trailing_sp
    );
}

#[test]
fn prelude_source_matches_formatter_idempotently() {
    let formatted = format_source(PRELUDE_SOURCE).expect("format prelude.kk");
    assert_eq!(
        formatted, PRELUDE_SOURCE,
        "prelude.kk must already be canonically formatted for `kk fmt --check`"
    );
}

// ---------------------------------------------------------------------------
// Stage 2B remediation regressions: open-dep elision, unchecked ADT contracts,
// and private non-opaque contracted records across Host boundaries
// ---------------------------------------------------------------------------

#[test]
fn unchecked_compile_preserves_open_prelude_for_std_and_multifile_constrained_calls() {
    // 1. Direct `std.stream.to-sum` requires prelude's `Arith` dict without
    //    referencing any prelude symbol directly in the user script.
    let stream_src = "std.stream.collect-raw std.stream.to-sum [1, 2, 3]";
    let closure =
        compile_with_prelude(Source::source(stream_src)).expect("unchecked compile std.stream");
    let out = Fiber::init(closure)
        .with_step_budget(500_000)
        .eval()
        .expect("eval unchecked std.stream");
    assert_eq!(out, Data::Integer(6));

    let mut host = Host::new().with_typecheck(false);
    let host_out = host
        .eval_str(stream_src)
        .expect("Host unchecked eval std.stream");
    assert_eq!(host_out, Data::Integer(6));

    // Single-dep scripts that do not touch traits still compile and run cleanly.
    let fast_src = "f = x -> x * 2\nf 21";
    let fast_closure =
        compile_with_prelude(Source::source(fast_src)).expect("unchecked compile fast script");
    let fast_out = Fiber::init(fast_closure)
        .with_step_budget(500_000)
        .eval()
        .expect("eval fast script");
    assert_eq!(fast_out, Data::Integer(42));
    assert_eq!(
        host.eval_str(fast_src).expect("Host unchecked eval fast script"),
        Data::Integer(42)
    );

    // 2. Multi-file package calling a constrained helper without referencing
    //    any prelude symbols directly in `main.kk`.
    let dir = TempDir::new("unchecked_multifile_constrained");
    dir.write(
        "helper.kk",
        r#"
@pub { render-pair, add-pair }

render-pair :: To-String[a] => (a, a) -> String
render-pair = (a, b) -> to-string a ~ ":" ~ to-string b

add-pair :: Arith[a] => (a, a) -> a
add-pair = (a, b) -> add a b
"#,
    );
    dir.write(
        "main.kk",
        r#"
use helper.{ render-pair, add-pair }

(render-pair (10, 32), add-pair (20, 22))
"#,
    );
    let module = dir.load_module();
    let mod_closure = compile_module_with_prelude(&module)
        .expect("unchecked compile multi-file constrained helper");
    let mod_out = Fiber::init(mod_closure)
        .with_step_budget(500_000)
        .eval()
        .expect("eval multi-file constrained helper");
    assert_eq!(
        mod_out,
        Data::tuple(vec![Data::string("10:32"), Data::Integer(42)])
    );

    let host_mod_out = host
        .eval_module(&module)
        .expect("Host unchecked eval multi-file constrained helper");
    assert_eq!(host_mod_out, mod_out);
}

#[test]
fn unchecked_compile_enforces_contracted_adt_constructor_payloads() {
    // Multi-file package exporting an ADT constructor with a contracted payload.
    let dir = TempDir::new("unchecked_contracted_adt");
    dir.write(
        "boxlib.kk",
        r#"
@pub { Pos, Boxed }

type Pos = Int where x -> x > 0
type Boxed = | Mk-Box Pos
"#,
    );

    // Invalid direct constructor application must fail the runtime contract under
    // `run_typecheck == false`.
    dir.write(
        "main.kk",
        r#"
use boxlib.{ Boxed }
Mk-Box -1
"#,
    );
    let bad_mod = dir.load_module();
    let bad_closure = compile_module_with_prelude(&bad_mod)
        .expect("compile unchecked invalid contracted ADT ctor");
    assert!(
        Fiber::init(bad_closure)
            .with_step_budget(500_000)
            .eval()
            .is_err(),
        "Mk-Box -1 must trigger runtime contract check under unchecked compile"
    );

    let mut host = Host::new().with_typecheck(false);
    assert!(
        host.eval_module(&bad_mod).is_err(),
        "Host unchecked eval must trigger runtime contract check for Mk-Box -1"
    );

    // Invalid first-class constructor invocation must also trigger the contract.
    dir.write(
        "main.kk",
        r#"
use boxlib.{ Boxed }
f = Mk-Box
f -1
"#,
    );
    let bad_fc_mod = dir.load_module();
    let bad_fc_closure = compile_module_with_prelude(&bad_fc_mod)
        .expect("compile unchecked first-class contracted ADT ctor");
    assert!(
        Fiber::init(bad_fc_closure)
            .with_step_budget(500_000)
            .eval()
            .is_err(),
        "first-class Mk-Box -1 must trigger runtime contract check under unchecked compile"
    );

    // Valid payload succeeds cleanly.
    dir.write(
        "main.kk",
        r#"
use boxlib.{ Boxed }
Mk-Box 5
"#,
    );
    let ok_mod = dir.load_module();
    let ok_closure =
        compile_module_with_prelude(&ok_mod).expect("compile unchecked valid contracted ADT ctor");
    let ok_val = Fiber::init(ok_closure)
        .with_step_budget(500_000)
        .eval()
        .expect("eval valid contracted ADT ctor");
    assert_eq!(ok_val, Data::label("Mk-Box", Data::Integer(5)));

    // Single-file local contracted ADT constructor under `run_typecheck == false`.
    let local_bad = compile_with_prelude(Source::source(
        "type Pos = Int where x -> x > 0\ntype Boxed = | Mk-Box Pos\nMk-Box -1",
    ))
    .expect("compile unchecked local contracted ADT");
    assert!(
        Fiber::init(local_bad)
            .with_step_budget(500_000)
            .eval()
            .is_err(),
        "local contracted ADT constructor must trigger runtime contract under unchecked compile"
    );
}

#[test]
fn private_non_opaque_contracted_record_cannot_be_forged_at_host_boundary() {
    #[derive(Debug, Clone, PartialEq, Inject)]
    #[inject(nominal = "Private-Pos")]
    struct PrivatePos {
        x: i64,
    }

    #[derive(Effect)]
    #[effect(name = "Accept-Private-Pos")]
    struct AcceptPrivatePos(PrivatePos);

    let dir = TempDir::new("private_contracted_record_host_boundary");
    dir.write(
        "vault.kk",
        r#"
@pub { make-pos }

record Private-Pos = { x :: Int } where p -> p.x > 0
make-pos = n -> Private-Pos { x = n }
"#,
    );
    dir.write(
        "mid.kk",
        r#"
@pub { relay-pos }
use vault.{ make-pos }

relay-pos = n -> make-pos n
"#,
    );

    let mut host = Host::sandbox(200_000)
        .on_effect::<AcceptPrivatePos, i64, _>(|AcceptPrivatePos(p)| Ok(p.x))
        .with_fn("accept-pos-fn", |p: PrivatePos| Ok(p.x));

    // Legitimate value constructed by `vault` still supports field projection
    // (`p.x`) and crosses both `on_effect` and `with_fn` Host boundaries.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-pos }
effect Accept-Private-Pos

p = relay-pos 7
(p.x, Accept-Private-Pos p, accept-pos-fn p)
"#,
    );
    let ok_mod = dir.load_module();
    let ok_val = host
        .eval_module(&ok_mod)
        .expect("legitimate private contracted record must project fields and pass Host boundary");
    assert_eq!(
        ok_val,
        Data::tuple(vec![Data::Integer(7), Data::Integer(7), Data::Integer(7)])
    );

    // Attack 1 (1-hop via `vault`): structural `{ x = -5 }` must not forge
    // private non-opaque contracted `Private-Pos` at an `on_effect` Host boundary.
    dir.write(
        "main.kk",
        r#"
use vault.{ make-pos }
effect Accept-Private-Pos

_ = make-pos
Accept-Private-Pos { x = -5 }
"#,
    );
    let attack_1hop = dir.load_module();
    assert!(
        host.compile_module(&attack_1hop).is_err(),
        "structural record must not forge private contracted record at Host on_effect boundary (1-hop)"
    );

    // Attack 2 (2-hop via `mid`): transitive `internal_nominal_defs` entry must
    // remain sealed against structural-to-nominal fabrication at `on_effect`.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-pos }
effect Accept-Private-Pos

_ = relay-pos
Accept-Private-Pos { x = -5 }
"#,
    );
    let attack_2hop = dir.load_module();
    assert!(
        host.compile_module(&attack_2hop).is_err(),
        "structural record must not forge transitively exported private contracted record at Host on_effect boundary"
    );

    // Attack 3 (Host `with_fn` boundary via `mid`): structural `{ x = -5 }` must
    // also be rejected by `with_fn` expecting `#[inject(nominal = "Private-Pos")]`.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-pos }

_ = relay-pos
accept-pos-fn { x = -5 }
"#,
    );
    let attack_fn = dir.load_module();
    assert!(
        host.compile_module(&attack_fn).is_err(),
        "structural record must not forge private contracted record at Host with_fn boundary"
    );
}

// ---------------------------------------------------------------------------
// Stage 2B Audit R1 remediations: B-H1, B-H2/A-M1, A-L1
// ---------------------------------------------------------------------------

#[test]
fn host_effect_structural_return_cannot_forge_sealed_private_record_or_adt() {
    #[derive(Debug, Clone, PartialEq, Inject)]
    struct RawPos {
        x: i64,
    }

    #[derive(Debug, Clone, PartialEq, Inject)]
    enum RawPrivateBox {
        #[inject(name = "Mk-Box")]
        MkBox(i64),
    }

    #[derive(Debug, Clone, PartialEq, Inject)]
    enum RawPublicChoice {
        #[inject(name = "Pick-Num")]
        PickNum(i64),
    }

    #[derive(Effect)]
    #[effect(name = "Forge-Raw-Pos")]
    struct ForgeRawPos(());

    #[derive(Effect)]
    #[effect(name = "Forge-Raw-Box")]
    struct ForgeRawBox(());

    #[derive(Effect)]
    #[effect(name = "Fetch-Public-Point")]
    struct FetchPublicPoint(());

    #[derive(Effect)]
    #[effect(name = "Fetch-Public-Choice")]
    struct FetchPublicChoice(());

    let dir = TempDir::new("sealed_private_record_adt_host_return");
    dir.write(
        "vault.kk",
        r#"
@pub { make-pos, consume-pos, make-box, open-box, Public-Point, Public-Choice, read-point, read-choice }

type Pos = Int where x -> x > 0
record Private-Pos = { x :: Int } where p -> p.x > 0
type Private-Box = | Mk-Box Pos
record Public-Point = { x :: Int }
type Public-Choice = | Pick-Num Int

make-pos = n -> Private-Pos { x = n }
consume-pos :: Private-Pos -> Int can Condition
consume-pos = p -> p.x

make-box = n -> Mk-Box n
open-box :: Private-Box -> Int can Condition
open-box = b -> match b do
    | Mk-Box n -> n
end

read-point :: Public-Point -> Int
read-point = p -> p.x

read-choice :: Public-Choice -> Int
read-choice = c -> match c do
    | Pick-Num n -> n
end
"#,
    );
    dir.write(
        "mid.kk",
        r#"
@pub { relay-pos, relay-consume-pos, relay-make-box, relay-open-box }
use vault.{ make-pos, consume-pos, make-box, open-box }

relay-pos = n -> make-pos n
relay-consume-pos = p -> consume-pos p
relay-make-box = n -> make-box n
relay-open-box = b -> open-box b
"#,
    );

    let mut host = Host::sandbox(200_000)
        .on_effect::<ForgeRawPos, RawPos, _>(|_| Ok(RawPos { x: -5 }))
        .on_effect::<ForgeRawBox, RawPrivateBox, _>(|_| Ok(RawPrivateBox::MkBox(-5)))
        .on_effect::<FetchPublicPoint, RawPos, _>(|_| Ok(RawPos { x: 11 }))
        .on_effect::<FetchPublicChoice, RawPublicChoice, _>(|_| Ok(RawPublicChoice::PickNum(31)));

    // Positive check: legitimate values from `vault`/`mid` and public non-opaque
    // contract-free record & ADT structural Host::on_effect returns work cleanly.
    dir.write(
        "main.kk",
        r#"
use vault.{ Public-Point, Public-Choice, read-point, read-choice }
use mid.{ relay-pos, relay-consume-pos, relay-make-box, relay-open-box }
effect Fetch-Public-Point
effect Fetch-Public-Choice

a = relay-consume-pos (relay-pos 7)
b = relay-open-box (relay-make-box 9)
c = read-point (Fetch-Public-Point ())
d = read-choice (Fetch-Public-Choice ())
(a, b, c, d)
"#,
    );
    let ok_mod = dir.load_module();
    let ok_val = host
        .eval_module(&ok_mod)
        .expect("legitimate private relay and public structural Host returns must succeed");
    assert_eq!(
        ok_val,
        Data::tuple(vec![
            Data::Integer(7),
            Data::Integer(9),
            Data::Integer(11),
            Data::Integer(31),
        ])
    );

    // B-H1 Attack 1 (1-hop record return): Host::on_effect returning structural
    // `{ x = -5 }` must not forge 1-hop private contracted `Private-Pos`.
    dir.write(
        "main.kk",
        r#"
use vault.{ consume-pos }
effect Forge-Raw-Pos

consume-pos (Forge-Raw-Pos ())
"#,
    );
    let rec_1hop = dir.load_module();
    assert!(
        host.compile_module(&rec_1hop).is_err(),
        "Host::on_effect structural record return must not forge 1-hop private contracted record"
    );

    // B-H1 Attack 2 (2-hop record return): Host::on_effect returning structural
    // `{ x = -5 }` must not forge 2-hop private contracted `Private-Pos`.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-consume-pos }
effect Forge-Raw-Pos

relay-consume-pos (Forge-Raw-Pos ())
"#,
    );
    let rec_2hop = dir.load_module();
    assert!(
        host.compile_module(&rec_2hop).is_err(),
        "Host::on_effect structural record return must not forge 2-hop private contracted record"
    );

    // B-H1 Attack 3 (1-hop ADT return): Host::on_effect returning structural
    // `RawPrivateBox::MkBox(-5)` must not forge 1-hop private `Private-Box`.
    dir.write(
        "main.kk",
        r#"
use vault.{ open-box }
effect Forge-Raw-Box

open-box (Forge-Raw-Box ())
"#,
    );
    let adt_1hop = dir.load_module();
    assert!(
        host.compile_module(&adt_1hop).is_err(),
        "Host::on_effect structural enum return must not forge 1-hop private non-opaque ADT"
    );

    // B-H1 Attack 4 (2-hop ADT return): Host::on_effect returning structural
    // `RawPrivateBox::MkBox(-5)` must not forge 2-hop private `Private-Box`.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-open-box }
effect Forge-Raw-Box

relay-open-box (Forge-Raw-Box ())
"#,
    );
    let adt_2hop = dir.load_module();
    assert!(
        host.compile_module(&adt_2hop).is_err(),
        "Host::on_effect structural enum return must not forge 2-hop private non-opaque ADT"
    );
}

#[test]
fn unchecked_compile_walks_mut_assign_patterns_for_contracts_and_traits() {
    // 1. Multi-file contracted typed pattern on LHS of `:=` (`(x :: Pos) := -1`)
    //    must enforce the runtime contract under `run_typecheck == false`.
    let dir = TempDir::new("unchecked_mut_assign_contract");
    dir.write(
        "poslib.kk",
        r#"
@pub { Pos }

type Pos = Int where x -> x > 0
"#,
    );
    dir.write(
        "main.kk",
        r#"
use poslib.{ Pos }

mut x = 1
(x :: Pos) := -1
x
"#,
    );
    let bad_mod = dir.load_module();
    let bad_closure = compile_module_with_prelude(&bad_mod)
        .expect("compile unchecked MutAssign typed contract");
    assert!(
        Fiber::init(bad_closure)
            .with_step_budget(500_000)
            .eval()
            .is_err(),
        "(x :: Pos) := -1 must fail runtime contract under unchecked compile"
    );

    let mut host = Host::new().with_typecheck(false);
    assert!(
        host.eval_module(&bad_mod).is_err(),
        "Host unchecked eval must enforce runtime contract for (x :: Pos) := -1"
    );

    // Valid value assigned via `(x :: Pos) := 5` succeeds.
    dir.write(
        "main.kk",
        r#"
use poslib.{ Pos }

mut x = 1
(x :: Pos) := 5
x
"#,
    );
    let ok_mod = dir.load_module();
    let ok_val = host
        .eval_module(&ok_mod)
        .expect("valid (x :: Pos) := 5 must succeed under unchecked compile");
    assert_eq!(ok_val, Data::Integer(5));

    // Single-file local contracted typed pattern on LHS of `:=`.
    let local_bad_src = "type Pos = Int where x -> x > 0\nmut x = 1\n(x :: Pos) := -1\nx";
    let local_bad =
        compile_with_prelude(Source::source(local_bad_src)).expect("compile local MutAssign");
    assert!(
        Fiber::init(local_bad)
            .with_step_budget(500_000)
            .eval()
            .is_err(),
        "local (x :: Pos) := -1 must fail runtime contract under unchecked compile"
    );

    // Nested typed pattern inside a tuple on LHS of `:=` also enforces the contract.
    let nested_bad_src =
        "type Pos = Int where x -> x > 0\nmut a = 1\nmut b = 1\n(a, b :: Pos) := (2, -1)\n(a, b)";
    let nested_bad = compile_with_prelude(Source::source(nested_bad_src))
        .expect("compile nested MutAssign contract");
    assert!(
        Fiber::init(nested_bad)
            .with_step_budget(500_000)
            .eval()
            .is_err(),
        "nested (a, b :: Pos) := (2, -1) must fail runtime contract under unchecked compile"
    );

    // 2. Record pattern on LHS of `:=` referencing constrained `std.stream` field
    //    `to-sum` (`do to-sum end := std.stream`) must NOT elide prelude or skip
    //    elaboration under `run_typecheck == false`; it must invoke the same
    //    unifier/elaboration path as checked mode (rejecting `mut to-sum = 1`).
    let stream_mut_bad = "mut to-sum = 1\ndo to-sum end := std.stream\nto-sum";
    assert!(
        compile_with_prelude(Source::source(stream_mut_bad)).is_err(),
        "MutAssign record pattern referencing constrained field to-sum must enter elaboration under unchecked compile"
    );
    assert!(
        host.eval_str(stream_mut_bad).is_err(),
        "Host unchecked eval must enter elaboration for MutAssign record pattern referencing to-sum"
    );

    // 3. Decimal literal on LHS of `:=` (`(x, 1.5) := (7, 1.5)`) must retain
    //    open prelude under `run_typecheck == false`.
    let dec_mut_src = "mut x = 0\n(x, 1.5) := (7, 1.5)\nx";
    let dec_closure = compile_with_prelude(Source::source(dec_mut_src))
        .expect("compile unchecked MutAssign decimal pattern");
    let dec_out = Fiber::init(dec_closure)
        .with_step_budget(500_000)
        .eval()
        .expect("eval unchecked MutAssign decimal pattern");
    assert_eq!(dec_out, Data::Integer(7));
    assert_eq!(
        host.eval_str(dec_mut_src)
            .expect("Host unchecked eval MutAssign decimal pattern"),
        Data::Integer(7)
    );
}

#[test]
fn repl_session_does_not_persist_unloaded_json_sentinel_across_turns() {
    let mut sess = Session::with_prelude().expect("prelude session");
    // Shadow `std` so `std.json` does not auto-load on Turn 2.
    sess.eval_str("std = 1").expect("shadow std");
    sess.eval_str("p = json-parse")
        .expect("bind unloaded json-parse fn");
    sess.eval_str("r = json-parse \"42\"")
        .expect("bind unloaded json-parse result");
    sess.eval_str("s = json-stringify")
        .expect("bind unloaded json-stringify fn");
    sess.eval_str("m = module do\n  @pub { parse }\n  parse = json-parse\nend")
        .expect("bind module exporting unloaded json-parse");

    // Because `scheme_is_session_closed_safe` rejects `__kikko_unloaded::*`,
    // `p` and `m.parse` must degrade to opaque rather than persisting a callable
    // `String -> Result[__kikko_unloaded::Json, String]` scheme across turns.
    for expr in ["p \"42\"", "m.parse \"42\""] {
        let err = sess
            .eval_str(expr)
            .expect_err("unloaded json-parse binding must not persist callable unloaded scheme");
        assert!(
            !err.to_string().contains("__kikko_unloaded::"),
            "error for `{}` must not mention __kikko_unloaded sentinel: {}",
            expr,
            err
        );
    }

    // Load canonical `std.json` on the next turn.
    sess.eval_source(std_json_source(), |eff, _| {
        if eff.is_warning() {
            Ok(ResumeSignal::Value(Data::Unit))
        } else {
            Err(eff.format_unhandled())
        }
    })
    .expect("load canonical std.json");

    // Canonical `Json` operations succeed cleanly on the next turn.
    let canonical = sess
        .eval_str(
            "match json-parse \"42\" do\n\
               | Ok j -> json-stringify j\n\
               | Err _ -> \"err\"\n\
             end",
        )
        .expect("canonical json-parse and json-stringify must succeed");
    assert_eq!(canonical, Data::string("42"));

    // Prior-turn unloaded bindings cannot reject canonical `Json` via a
    // persisted `__kikko_unloaded::Json` sentinel.
    for expr in [
        "s Json-Null",
        "match p \"42\" do | Ok j -> json-stringify j | Err _ -> \"\" end",
        "match r do | Ok j -> json-stringify j | Err _ -> \"\" end",
    ] {
        let err = sess
            .eval_str(expr)
            .expect_err("degraded prior-turn unloaded binding must remain opaque");
        assert!(
            !err.to_string().contains("__kikko_unloaded::"),
            "error for `{}` must not leak persisted __kikko_unloaded::Json sentinel: {}",
            expr,
            err
        );
    }
}

// ---------------------------------------------------------------------------
// Stage 2B Audit R2 remediations: B2-H1, B2-M1, B2-L1
// ---------------------------------------------------------------------------

#[test]
fn bidirectional_adt_ctor_check_rejects_sealed_private_adts() {
    // Reproducer 1: private non-opaque generic ADT `Hidden-Tag[a]` accessed via
    // bidirectional checking on `mut t = relay-tag v; t := Hidden-Tag 99`.
    let dir1 = TempDir::new("b2_h1_hidden_tag");
    dir1.write(
        "vault.kk",
        r#"
@pub { wrap-tag, unwrap-tag }

type Hidden-Tag[a] = | Hidden-Tag a

wrap-tag = x -> Hidden-Tag x
unwrap-tag = t -> match t do
    | Hidden-Tag x -> x
end
"#,
    );
    dir1.write(
        "mid.kk",
        r#"
@pub { relay-tag, relay-untag }
use vault.{ wrap-tag, unwrap-tag }

relay-tag = x -> wrap-tag x
relay-untag = t -> unwrap-tag t
"#,
    );

    // Positive check: legitimate relay roundtrip with union-typed value succeeds.
    dir1.write(
        "main.kk",
        r#"
use mid.{ relay-tag, relay-untag }

v :: Int | String
v = 1
mut t = relay-tag v
relay-untag t
"#,
    );
    let mut cache1 = ModuleCache::new();
    assert_eq!(eval_module(&dir1, &mut cache1), Data::Integer(1));

    // Attack 1a (2-hop via `mid`): bidirectional check on `t := Hidden-Tag 99`
    // must reject construction of sealed private ADT `Hidden-Tag`.
    dir1.write(
        "main.kk",
        r#"
use mid.{ relay-tag, relay-untag }

v :: Int | String
v = 1
mut t = relay-tag v
t := Hidden-Tag 99
relay-untag t
"#,
    );
    let m1_2hop = dir1.load_module();
    let err1_2hop = compile_module_with_prelude_cache(&m1_2hop, &mut cache1)
        .expect_err("2-hop bidirectional check must reject private ADT Hidden-Tag constructor");
    assert!(
        err1_2hop.to_string().contains("Hidden-Tag"),
        "expected error mentioning Hidden-Tag, got: {}",
        err1_2hop
    );

    // Attack 1b (1-hop via `vault`): same rejection directly against defining module.
    dir1.write(
        "main.kk",
        r#"
use vault.{ wrap-tag, unwrap-tag }

v :: Int | String
v = 1
mut t = wrap-tag v
t := Hidden-Tag 99
unwrap-tag t
"#,
    );
    let m1_1hop = dir1.load_module();
    assert!(
        compile_module_with_prelude_cache(&m1_1hop, &mut cache1).is_err(),
        "1-hop bidirectional check must reject private ADT Hidden-Tag constructor"
    );

    // Reproducer 2: contracted private ADT `Private-Box[a] = | Mk-Box Pos | Other a`
    // must reject forging `Mk-Box -5` (which would also bypass `Pos` contract).
    let dir2 = TempDir::new("b2_h1_contracted_private_box");
    dir2.write(
        "vault.kk",
        r#"
@pub { make-other, open-box, make-flag-other }

type Pos = Int where x -> x > 0
type Private-Box[a] =
    | Mk-Box Pos
    | Other a
type Private-Flag[a] =
    | Secret-Flag
    | Flag-Other a

make-other = x -> Other x
open-box = b -> match b do
    | Mk-Box p -> p
    | Other _ -> 0
end
make-flag-other = x -> Flag-Other x
"#,
    );
    dir2.write(
        "mid.kk",
        r#"
@pub { relay-other, relay-open, relay-flag-other }
use vault.{ make-other, open-box, make-flag-other }

relay-other = x -> make-other x
relay-open = b -> open-box b
relay-flag-other = x -> make-flag-other x
"#,
    );

    // Positive check: legitimate `make-other` and `open-box` succeed.
    dir2.write(
        "main.kk",
        r#"
use vault.{ make-other, open-box }
use mid.{ relay-other, relay-open }

v :: Int | String
v = 1
mut b1 = make-other v
mut b2 = relay-other v
(open-box b1, relay-open b2)
"#,
    );
    let mut cache2 = ModuleCache::new();
    assert_eq!(
        eval_module(&dir2, &mut cache2),
        Data::tuple(vec![Data::Integer(0), Data::Integer(0)])
    );

    // Attack 2a (1-hop via `vault`): `b := Mk-Box -5` must fail typechecking.
    dir2.write(
        "main.kk",
        r#"
use vault.{ make-other, open-box }

v :: Int | String
v = 1
mut b = make-other v
b := Mk-Box -5
open-box b
"#,
    );
    let m2_1hop = dir2.load_module();
    let err2_1hop = compile_module_with_prelude_cache(&m2_1hop, &mut cache2)
        .expect_err("1-hop bidirectional check must reject private contracted ADT Mk-Box");
    assert!(
        err2_1hop.to_string().contains("Private-Box"),
        "expected error mentioning Private-Box, got: {}",
        err2_1hop
    );

    // Attack 2b (2-hop via `mid`): `b := Mk-Box -5` must also fail typechecking.
    dir2.write(
        "main.kk",
        r#"
use mid.{ relay-other, relay-open }

v :: Int | String
v = 1
mut b = relay-other v
b := Mk-Box -5
relay-open b
"#,
    );
    let m2_2hop = dir2.load_module();
    assert!(
        compile_module_with_prelude_cache(&m2_2hop, &mut cache2).is_err(),
        "2-hop bidirectional check must reject private contracted ADT Mk-Box"
    );

    // Attack 2c (nullary private constructor): `f := Secret-Flag` must fail typechecking.
    dir2.write(
        "main.kk",
        r#"
use mid.{ relay-flag-other }

v :: Int | String
v = 1
mut f = relay-flag-other v
f := Secret-Flag
0
"#,
    );
    let m2_nullary = dir2.load_module();
    assert!(
        compile_module_with_prelude_cache(&m2_nullary, &mut cache2).is_err(),
        "2-hop bidirectional check must reject nullary private ADT constructor Secret-Flag"
    );
}

#[test]
fn non_exported_contract_in_private_record_field_lowers_across_two_hops() {
    let dir = TempDir::new("b2_m1_contract_field_two_hop");
    dir.write(
        "vault.kk",
        r#"
@pub { make-pair, make-checked-pair, make-box }

type Pos = Int where x -> x > 0
record Private-Pair = { a :: Pos, b :: Int }

record Inner = { v :: Int }
type Pos-Inner = Inner where i -> i.v > 0
record Private-Box = { inner :: Pos-Inner, tag :: Int }

make-pair = n -> Private-Pair { a = n, b = n }
make-checked-pair :: Pos -> Private-Pair can Condition
make-checked-pair = n -> Private-Pair { a = n, b = n }
make-box = n -> Private-Box { inner = (Inner { v = n } :: Pos-Inner), tag = n }
"#,
    );
    dir.write(
        "mid.kk",
        r#"
@pub { relay-pair, relay-checked-pair, relay-box }
use vault.{ make-pair, make-checked-pair, make-box }

relay-pair = n -> make-pair n
relay-checked-pair = n -> make-checked-pair n
relay-box = n -> make-box n
"#,
    );
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-pair, relay-checked-pair, relay-box }

p = relay-pair 5
p2 = relay-checked-pair 6
b = relay-box 9
((p.a, p.b), p.a + p.b, (p2.a, p2.b), (b.inner.v, b.tag))
"#,
    );

    let mut cache = ModuleCache::new();
    let out1 = eval_module(&dir, &mut cache);
    assert_eq!(
        out1,
        Data::tuple(vec![
            Data::tuple(vec![Data::Integer(5), Data::Integer(5)]),
            Data::Integer(10),
            Data::tuple(vec![Data::Integer(6), Data::Integer(6)]),
            Data::tuple(vec![Data::Integer(9), Data::Integer(9)]),
        ])
    );
    assert_eq!(cache.misses(), 2);

    // Warm cache compile preserves lowered contract alias and transitive `Inner`.
    let out2 = eval_module(&dir, &mut cache);
    assert_eq!(out2, out1);
    assert_eq!(cache.hits(), 2);

    // Runtime contracts inside `vault` remain enforced on invalid inputs via 2-hop relay.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-checked-pair }
p = relay-checked-pair -5
p.a
"#,
    );
    let bad_pair_mod = dir.load_module();
    let (bad_pair_closure, _) =
        compile_module_with_prelude_cache(&bad_pair_mod, &mut cache).expect("compile bad pair");
    assert!(
        Fiber::init(bad_pair_closure)
            .with_step_budget(500_000)
            .eval()
            .is_err(),
        "relay-checked-pair -5 must still fail vault Pos contract at runtime"
    );

    dir.write(
        "main.kk",
        r#"
use mid.{ relay-box }
b = relay-box -1
b.inner.v
"#,
    );
    let bad_box_mod = dir.load_module();
    let (bad_box_closure, _) =
        compile_module_with_prelude_cache(&bad_box_mod, &mut cache).expect("compile bad box");
    assert!(
        Fiber::init(bad_box_closure)
            .with_step_budget(500_000)
            .eval()
            .is_err(),
        "relay-box -1 must still fail vault Pos-Inner contract at runtime"
    );

    // Privacy preserved: `Pos`, `Pos-Inner`, and `Inner` are never exposed in
    // `main.kk`'s lexical scope when importing only `mid`.
    for bad_main in [
        "use mid.{ relay-pair }\n_ = relay-pair\nx :: Pos\nx = 1\nx",
        "use mid.{ relay-box }\n_ = relay-box\nx :: Pos-Inner\nx = (relay-box 1).inner\nx",
        "use mid.{ relay-box }\n_ = relay-box\nInner { v = 1 }",
    ] {
        dir.write("main.kk", bad_main);
        let priv_mod = dir.load_module();
        assert!(
            compile_module_with_prelude_cache(&priv_mod, &mut cache).is_err(),
            "private contract or transitive nominal must not enter lexical scope: {}",
            bad_main
        );
    }

    // Non-clobbering check: when `vault_pub` exports `Pos` and `mid_pub` only
    // exports `relay-pair`, importing BOTH in either order must keep the real
    // `TypeDef::Contract` active so `x :: Pos; x = -1` fails at runtime.
    let dir_both = TempDir::new("b2_m1_no_clobber_real_contract");
    dir_both.write(
        "vault_pub.kk",
        r#"
@pub { Pos, make-pair }

type Pos = Int where x -> x > 0
record Private-Pair = { a :: Pos, b :: Int }

make-pair = n -> Private-Pair { a = n, b = n }
"#,
    );
    dir_both.write(
        "mid_pub.kk",
        r#"
@pub { relay-pair }
use vault_pub.{ make-pair }

relay-pair = n -> make-pair n
"#,
    );
    let mut cache_both = ModuleCache::new();
    for main_src in [
        "use mid_pub.{ relay-pair }\nuse vault_pub.{ Pos }\np = relay-pair 5\nx :: Pos\nx = -1\n(p.a, x)",
        "use vault_pub.{ Pos }\nuse mid_pub.{ relay-pair }\np = relay-pair 5\nx :: Pos\nx = -1\n(p.a, x)",
    ] {
        dir_both.write("main.kk", main_src);
        let m = dir_both.load_module();
        let (closure, _) = compile_module_with_prelude_cache(&m, &mut cache_both)
            .expect("compile both vault_pub and mid_pub");
        assert!(
            Fiber::init(closure)
                .with_step_budget(500_000)
                .eval()
                .is_err(),
            "lowered internal alias from mid_pub must never clobber real Pos contract from vault_pub"
        );
    }
}

#[test]
fn exhaustiveness_on_sealed_private_adt_reports_wildcard_without_leaking_ctors() {
    let dir = TempDir::new("b2_l1_private_adt_exhaust");
    dir.write(
        "vault.kk",
        r#"
@pub { make-hidden }

type Hidden-Choice =
    | Secret-Alpha Int
    | Secret-Beta String

make-hidden = n -> Secret-Alpha n
"#,
    );
    dir.write(
        "mid.kk",
        r#"
@pub { relay-hidden }
use vault.{ make-hidden }

relay-hidden = n -> make-hidden n
"#,
    );

    // Positive check: wildcard match on private ADT is exhaustive and succeeds.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-hidden }
x = relay-hidden 7
match x do
    | _ -> 42
end
"#,
    );
    let mut cache = ModuleCache::new();
    assert_eq!(eval_module(&dir, &mut cache), Data::Integer(42));

    // Incomplete direct match (both 1-hop via `vault` and 2-hop via `mid`) must
    // report `_` and must not leak `Secret-Alpha` or `Secret-Beta`.
    for main_src in [
        "use vault.{ make-hidden }\nx = make-hidden 7\nmatch x do\n    | _ if false -> 1\nend",
        "use mid.{ relay-hidden }\nx = relay-hidden 7\nmatch x do\n    | _ if false -> 1\nend",
    ] {
        dir.write("main.kk", main_src);
        let m = dir.load_module();
        let err = compile_module_with_prelude_cache(&m, &mut cache)
            .expect_err("incomplete match on private ADT must fail exhaustiveness")
            .to_string();
        assert!(
            err.contains("`_`"),
            "expected wildcard `_` witness in exhaustiveness error, got: {}",
            err
        );
        assert!(
            !err.contains("Secret-Alpha") && !err.contains("Secret-Beta"),
            "exhaustiveness diagnostic must not leak private constructor names, got: {}",
            err
        );
    }

    // Incomplete nested match (`Some (relay-hidden 7)`) must report `Some _`
    // and must not leak `Secret-Alpha` or `Secret-Beta`.
    dir.write(
        "main.kk",
        r#"
use mid.{ relay-hidden }
match Some (relay-hidden 7) do
    | None -> 0
end
"#,
    );
    let nested_mod = dir.load_module();
    let nested_err = compile_module_with_prelude_cache(&nested_mod, &mut cache)
        .expect_err("incomplete match on Option[Hidden-Choice] must fail exhaustiveness")
        .to_string();
    assert!(
        nested_err.contains("Some _"),
        "expected `Some _` witness in nested exhaustiveness error, got: {}",
        nested_err
    );
    assert!(
        !nested_err.contains("Secret-Alpha") && !nested_err.contains("Secret-Beta"),
        "nested exhaustiveness diagnostic must not leak private constructor names, got: {}",
        nested_err
    );
}
