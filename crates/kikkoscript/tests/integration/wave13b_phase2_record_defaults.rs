use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use kikkoscript::{
    common::{Data, Source},
    compile_module_with_prelude_cache,
    docgen::{extract_module_doc, render_module_markdown},
    format_source,
    inspect::analyze_document,
    Fiber, Host, Module, ModuleCache, Session,
};

fn eval_ok(src: &str) -> Data {
    let mut host = Host::new();
    host.eval_str(src)
        .unwrap_or_else(|e| panic!("expected success for:\n{}\ngot error: {:?}", src, e))
}

fn eval_err_msg(src: &str) -> String {
    let mut host = Host::new();
    match host.eval_str(src) {
        Ok(v) => panic!("expected error for:\n{}\ngot Ok({:?})", src, v),
        Err(e) => format!("{:?}", e),
    }
}

fn check_err_msg(src: &str) -> String {
    let host = Host::new();
    match host.check_str(src) {
        Ok(_) => panic!("expected check error for:\n{}", src),
        Err(e) => format!("{:?}", e),
    }
}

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
            "kk_w13b_p2_{}_{}_{}_{}",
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

fn eval_separate(dir: &TempDir, cache: &mut ModuleCache) -> Result<Data, String> {
    let module = dir.load_module();
    let (closure, _ty) =
        compile_module_with_prelude_cache(&module, cache).map_err(|e| format!("{:?}", e))?;
    Fiber::init(closure)
        .with_step_budget(500_000)
        .eval()
        .map_err(|e| format!("{:?}", e))
}

#[test]
fn record_defaults_primitives_unary_decimals_and_containers() {
    let out = eval_ok(
        r#"
record Kitchen = {
    u :: () = (),
    b :: Bool = true,
    n :: Int = -42,
    p :: Int = +7,
    fl :: Float = 1.5,
    nfl :: Float = -2.25,
    rt :: Rat = 1.5,
    nrt :: Rat = -2.25,
    s :: String = "hello",
    kw :: Keyword = :db/host,
    tup :: (Int, String) = (1, "x"),
    xs :: List[Int] = [1, -2, +3],
    em :: Map[String, Int] = {},
    em2 :: Map[String, Int] = map-empty (),
    mp :: Map[Keyword, Int] = { :a 1, :b 2 },
    es :: Set[Int] = #{},
    es2 :: Set[Int] = set-empty (),
    st :: Set[Keyword] = #{:dev, :prod},
    by :: Bytes = bytes-empty (),
}

k = Kitchen { .. }
k2 = Kitchen { n = 100, s = "override", .. }
kw = :custom/key
k3 = Kitchen { kw, .. }

(
    k.u == (),
    k.b,
    k.n,
    k.p,
    is-float k.fl and k.fl == 1.5,
    is-float k.nfl and k.nfl == -2.25,
    is-rat k.rt and k.rt == rat 3 2,
    is-rat k.nrt and k.nrt == rat -9 4,
    k.s,
    k.kw == :db/host,
    k.tup,
    k.xs,
    map-count k.em == 0 and map-count k.em2 == 0,
    map-get :b k.mp == Some 2,
    set-count k.es == 0 and set-count k.es2 == 0,
    set-has :prod k.st and not (set-has :qa k.st),
    bytes-len k.by == 0,
    k2.n == 100 and k2.s == "override" and k2.p == 7,
    k3.kw == :custom/key and k3.n == -42,
)
"#,
    );
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Integer(-42),
            Data::Integer(7),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::string("hello"),
            Data::Boolean(true),
            Data::tuple(vec![Data::Integer(1), Data::string("x")]),
            Data::list(vec![Data::Integer(1), Data::Integer(-2), Data::Integer(3)]),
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
fn record_defaults_adts_struct_variants_nested_records_and_generics() {
    let out = eval_ok(
        r#"
type Shape =
    | Point
    | Circle { radius :: Float }
    | Named (String, Int)

;; Forward reference in same block: Outer references Inner { .. } before Inner is declared.
record Outer = {
    label :: String,
    inner :: Inner = Inner { .. },
    shape :: Shape = Circle { radius = 2.5 },
    opt :: Option[Shape] = Some (Named ("box", 3)),
    empty-opt :: Option[Int] = None,
}

record Inner = {
    a :: Int = 10,
    b :: String = "ok",
}

record Box[a] = {
    val :: a,
    opt :: Option[a] = None,
    items :: List[a] = [],
    tags :: Set[Keyword] = #{:boxed},
}

o = Outer { label = "main", .. }
bi = Box { val = 42, .. }
bs = Box { val = "hi", items = ["x"], .. }

r-val = match o.shape do
    | Circle { radius } -> radius
    | _ -> 0.0
end

n-val = match o.opt do
    | Some (Named (nm, ct)) -> (nm, ct)
    | _ -> ("", 0)
end

(
    o.label,
    o.inner.a,
    o.inner.b,
    r-val == 2.5,
    n-val,
    o.empty-opt == None,
    bi.val,
    bi.opt == None,
    bi.items == [],
    set-has :boxed bi.tags,
    bs.val,
    bs.items,
)
"#,
    );
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::string("main"),
            Data::Integer(10),
            Data::string("ok"),
            Data::Boolean(true),
            Data::tuple(vec![Data::string("box"), Data::Integer(3)]),
            Data::Boolean(true),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::string("hi"),
            Data::list(vec![Data::string("x")]),
        ])
    );

    // Generic parameter cannot be defaulted with a concrete value.
    let err = check_err_msg("record Bad[a] = { x :: a = 1 }\n");
    assert!(
        err.contains("mismatch") || err.contains("Type") || err.contains("cannot"),
        "expected type mismatch for generic default `x :: a = 1`, got: {}",
        err
    );
}

#[test]
fn record_defaults_strict_closed_hints_and_eval_order() {
    // 1. Missing only defaulted fields without `, ..` fails AND emits the `, ..` hint.
    let err_hint = check_err_msg(
        r#"
record Cfg = {
    host :: String,
    port :: Int = 8080,
    tls :: Bool = false,
}
c = Cfg { host = "localhost" }
"#,
    );
    assert!(
        err_hint.contains("add trailing `, ..` to use default field values"),
        "expected `, ..` hint when all missing fields have defaults, got: {}",
        err_hint
    );

    // 2. Missing a required field (without default) fails WITHOUT the `, ..` hint.
    let err_no_hint = check_err_msg(
        r#"
record Cfg = {
    host :: String,
    port :: Int = 8080,
}
c = Cfg { port = 443 }
"#,
    );
    assert!(
        !err_no_hint.contains("add trailing `, ..`"),
        "must not emit `, ..` hint when a required field is missing, got: {}",
        err_no_hint
    );

    // 3. `Cfg { .. }` fails when a required field lacks a default.
    let err_req = check_err_msg(
        r#"
record Cfg = {
    host :: String,
    port :: Int = 8080,
}
c = Cfg { .. }
"#,
    );
    assert!(
        err_req.contains("host") && err_req.to_lowercase().contains("missing"),
        "expected missing required field `host` error, got: {}",
        err_req
    );

    // 4. Explicit user fields evaluate strictly left-to-right before pure defaults.
    let order = eval_ok(
        r#"
record Order = {
    a :: Int = 0,
    b :: Int = 0,
    c :: Int = 99,
}

mut log = []
push = n -> do
    log := log ++ [n]
    n
end

r = Order { b = push 2, a = push 1, .. }
(log, r.a, r.b, r.c)
"#,
    );
    assert_eq!(
        order,
        Data::tuple(vec![
            Data::list(vec![Data::Integer(2), Data::Integer(1)]),
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(99),
        ])
    );
}

#[test]
fn record_defaults_rejected_syntax_and_non_constant_forms() {
    // Rejected surface syntax.
    for (label, src) in [
        (
            "combine update spread and default fill",
            "record R = { a :: Int = 1, b :: Int = 2 }\nr = R { ..R { .. }, a = 3, .. }\n",
        ),
        (
            "leading bare .. before field",
            "record R = { a :: Int = 1, b :: Int = 2 }\nr = R { .., a = 3 }\n",
        ),
        (
            "mid bare .. between fields",
            "record R = { a :: Int = 1, b :: Int = 2 }\nr = R { a = 3, .., b = 4 }\n",
        ),
        (
            "duplicate bare ..",
            "record R = { a :: Int = 1 }\nr = R { .., .. }\n",
        ),
        (
            "default fill on ADT struct variant",
            "type S = | Circle { radius :: Float }\ns = Circle { .. }\n",
        ),
        (
            "empty type before =",
            "record Bad = { a :: = 1 }\n",
        ),
        (
            "empty default after =",
            "record Bad = { a :: Int = }\n",
        ),
    ] {
        let msg = check_err_msg(src);
        assert!(
            !msg.is_empty(),
            "syntax case `{}` must be rejected",
            label
        );
    }

    // Rejected non-constant defaults.
    for (label, src) in [
        (
            "free variable",
            "x = 10\nrecord Bad = { a :: Int = x }\n",
        ),
        (
            "shadowed builtin bytes-empty",
            "bytes-empty = () -> 1\nrecord Bad = { b :: Bytes = bytes-empty () }\n",
        ),
        (
            "closure default",
            "record Bad = { f :: Int -> Int = x -> x }\n",
        ),
        (
            "block default",
            "record Bad = { a :: Int = do 1 end }\n",
        ),
        (
            "if expression default",
            "record Bad = { a :: Int = if true do 1 else 2 end }\n",
        ),
        (
            "match expression default",
            "record Bad = { a :: Int = match 1 do | _ -> 2 end }\n",
        ),
        (
            "binary arithmetic default",
            "record Bad = { a :: Int = 1 + 2 }\n",
        ),
        (
            "arbitrary function call default",
            "record Bad = { a :: Int = int-add 1 2 }\n",
        ),
        (
            "regex literal default",
            "record Bad = { r :: Regex = r/abc/ }\n",
        ),
        (
            "raise inside default",
            "record Bad = { a :: Int = raise :boom () }\n",
        ),
        (
            "unapplied unary constructor",
            "record Bad = { f :: Int -> Option[Int] = Some }\n",
        ),
        (
            "unary minus wrapping non-literal",
            "record Bad = { a :: Int = -(-1) }\n",
        ),
        (
            "integer overflow -i64::MIN",
            "record Bad = { a :: Int = -9223372036854775808 }\n",
        ),
        (
            "type mismatch on default",
            "record Bad = { a :: Int = \"nope\" }\n",
        ),
        (
            "map spread in default",
            "base = { :a 1 }\nrecord Bad = { m :: Map[Keyword, Int] = { ..base, :b 2 } }\n",
        ),
    ] {
        let msg = check_err_msg(src);
        assert!(
            !msg.is_empty(),
            "non-constant case `{}` must be rejected",
            label
        );
    }
}

#[test]
fn record_defaults_contracts_and_opacity_boundaries() {
    // 1. Default on contracted field type is rejected.
    let err_direct = check_err_msg(
        r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Bad = { port :: Port = 80 }
"#,
    );
    assert!(
        err_direct.contains("contract") || err_direct.contains("where"),
        "expected contract rejection for direct Port default, got: {}",
        err_direct
    );

    // 2. Default constructing a value inside Option[Port], List[Port], Map[String, Port] is rejected.
    for (label, field_decl) in [
        ("Option[Port] = Some 0", "p :: Option[Port] = Some 0"),
        ("List[Port] = [0]", "ps :: List[Port] = [0]"),
        ("Map[String, Port] = { \"a\" 0 }", "pm :: Map[String, Port] = { \"a\" 0 }"),
        ("Port | String = \"hi\"", "u :: Port | String = \"hi\""),
    ] {
        let src = format!(
            "type Port = Int where p -> p >= 1 and p <= 65535\nrecord Bad = {{ {} }}\n",
            field_decl
        );
        let msg = check_err_msg(&src);
        assert!(
            msg.contains("contract") || msg.contains("where"),
            "case `{}` must be rejected due to contract, got: {}",
            label,
            msg
        );
    }

    // 3. Empty containers / None for Option[Port], List[Port], Map[String, Port] ARE allowed.
    let ok_empty = eval_ok(
        r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Safe = {
    opt :: Option[Port] = None,
    xs :: List[Port] = [],
    mp :: Map[String, Port] = {},
}
s = Safe { .. }
(s.opt == None, s.xs == [], map-count s.mp == 0)
"#,
    );
    assert_eq!(
        ok_empty,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // 4. Constructing a `where`-contracted record inside a default is rejected.
    let err_contracted_rec = check_err_msg(
        r#"
record Pos-Pair = { a :: Int, b :: Int } where p -> p.a > 0 and p.b > 0
record Bad = { pair :: Pos-Pair = Pos-Pair { a = 1, b = 2 } }
"#,
    );
    assert!(
        err_contracted_rec.contains("contract") || err_contracted_rec.contains("where"),
        "expected contract rejection for contracted nested record, got: {}",
        err_contracted_rec
    );

    // 5. A record WITH its own `where` contract CAN have constant defaults, and
    //    `Name { ..., .. }` MUST still enforce the record's `where` contract at runtime.
    let ok_rec_contract = eval_ok(
        r#"
record Port-Cfg = {
    host :: String,
    port :: Int = 80,
} where c -> c.port >= 1 and c.port <= 65535

ok = Port-Cfg { host = "a", .. }
(ok.host, ok.port)
"#,
    );
    assert_eq!(
        ok_rec_contract,
        Data::tuple(vec![Data::string("a"), Data::Integer(80)])
    );

    let err_rec_contract = eval_err_msg(
        r#"
record Port-Cfg = {
    host :: String,
    port :: Int = 80,
} where c -> c.port >= 1 and c.port <= 65535

bad = Port-Cfg { host = "a", port = 0, .. }
"#,
    );
    assert!(
        err_rec_contract.contains("contract") || err_rec_contract.contains("Port-Cfg"),
        "expected runtime contract failure on `Port-Cfg {{ host = \"a\", port = 0, .. }}`, got: {}",
        err_rec_contract
    );

    // 6. Constructing opaque record or opaque ADT inside a default is rejected.
    let err_opaque_rec = check_err_msg(
        r#"
opaque record Token = { v :: Int }
record Bad = { tok :: Token = Token { v = 1 } }
"#,
    );
    assert!(
        err_opaque_rec.contains("opaque"),
        "expected opaque record rejection inside default, got: {}",
        err_opaque_rec
    );

    let err_opaque_adt = check_err_msg(
        r#"
opaque type Secret = | Secret Int
record Bad = { s :: Secret = Secret 1 }
"#,
    );
    assert!(
        err_opaque_adt.contains("opaque"),
        "expected opaque ADT rejection inside default, got: {}",
        err_opaque_adt
    );

    // 7. `opaque record` defaults work inside defining module, and are blocked/cleared outside.
    let ok_inside_opaque = eval_ok(
        r#"
m = module do
    @pub { Secret-Cfg, make-cfg, get-retries }
    opaque record Secret-Cfg = {
        name :: String,
        retries :: Int = 3,
    }
    make-cfg = name -> Secret-Cfg { name, .. }
    get-retries :: Secret-Cfg -> Int
    get-retries = c -> c.retries
end
use m.{ make-cfg, get-retries }
get-retries (make-cfg "svc")
"#,
    );
    assert_eq!(ok_inside_opaque, Data::Integer(3));

    let err_outside_opaque = check_err_msg(
        r#"
m = module do
    @pub { Secret-Cfg }
    opaque record Secret-Cfg = {
        name :: String,
        retries :: Int = 3,
    }
end
use m.{ Secret-Cfg }
bad = Secret-Cfg { name = "forged", .. }
"#,
    );
    assert!(
        err_outside_opaque.contains("opaque") || err_outside_opaque.contains("sealed"),
        "expected sealed opaque record rejection outside module, got: {}",
        err_outside_opaque
    );
}

#[test]
fn record_defaults_cycles_depth_and_node_budgets() {
    // 1. Direct self-cycle.
    let err_self = check_err_msg(
        r#"
record Loop = {
    next :: Option[Loop] = Some (Loop { .. }),
}
"#,
    );
    assert!(
        err_self.contains("Cyclic") || err_self.contains("cycle"),
        "expected cyclic default error, got: {}",
        err_self
    );

    // 2. Mutual cycle across two records in the same block.
    let err_mutual = check_err_msg(
        r#"
record A = { b :: Option[B] = Some (B { .. }) }
record B = { a :: Option[A] = Some (A { .. }) }
"#,
    );
    assert!(
        err_mutual.contains("Cyclic") || err_mutual.contains("cycle"),
        "expected mutual cyclic default error, got: {}",
        err_mutual
    );

    // 3. Exceeding MAX_RECORD_DEFAULT_DEPTH (32) with nested lists.
    let mut deep_ty = String::from("Int");
    let mut deep_val = String::from("1");
    for _ in 0..35 {
        deep_ty = format!("List[{}]", deep_ty);
        deep_val = format!("[{}]", deep_val);
    }
    let deep_src = format!("record Deep = {{ x :: {} = {} }}\n", deep_ty, deep_val);
    let err_deep = check_err_msg(&deep_src);
    assert!(
        err_deep.contains("depth"),
        "expected max depth rejection, got: {}",
        err_deep
    );

    // 4. Exceeding MAX_RECORD_DEFAULT_NODES (512) with a large constant list.
    let items: Vec<&str> = (0..520).map(|_| "1").collect();
    let big_src = format!(
        "record Big = {{ xs :: List[Int] = [{}] }}\n",
        items.join(", ")
    );
    let err_big = check_err_msg(&big_src);
    assert!(
        err_big.contains("size") || err_big.contains("512"),
        "expected max constant size rejection, got: {}",
        err_big
    );
}

#[test]
fn record_defaults_separate_compilation_and_unimported_ctors() {
    let dir = TempDir::new("sep_defaults");
    dir.write(
        "cfg.kk",
        r#"
@pub { Job, Vault, make-vault, vault-val }

type Mode =
    | Fast
    | Slow Bytes

record Job = {
    name :: String,
    mode :: Mode = Slow (bytes-empty ()),
    tags :: Set[Keyword] = #{:default},
}

opaque record Vault = {
    tag :: String,
    level :: Int = 7,
}

make-vault = tag -> Vault { tag, .. }
vault-val :: Vault -> (String, Int)
vault-val = v -> (v.tag, v.level)
"#,
    );
    // Note: `main.kk` imports `Job` ONLY — neither `Mode` nor `Slow` is imported.
    dir.write(
        "main.kk",
        r#"
use cfg.{ Job, make-vault, vault-val }

j = Job { name = "build", .. }
v = make-vault "prod"
(j.name, set-has :default j.tags, vault-val v)
"#,
    );

    let mut cache = ModuleCache::new();
    let out1 = eval_separate(&dir, &mut cache).expect("cold separate compile with defaults");
    assert_eq!(
        out1,
        Data::tuple(vec![
            Data::string("build"),
            Data::Boolean(true),
            Data::tuple(vec![Data::string("prod"), Data::Integer(7)]),
        ])
    );
    assert_eq!(cache.misses(), 1);
    assert_eq!(cache.hits(), 0);

    // Recompile with warm ModuleCache -> cache hit preserves PortableRecordDef defaults.
    let out2 = eval_separate(&dir, &mut cache).expect("warm separate compile with defaults");
    assert_eq!(out2, out1);
    assert_eq!(cache.hits(), 1);

    // Sealed opaque record across separate modules must fail outside defining module.
    let dir_bad = TempDir::new("sep_opaque_fail");
    dir_bad.write(
        "vault.kk",
        r#"
@pub { Vault }
opaque record Vault = {
    tag :: String,
    level :: Int = 7,
}
"#,
    );
    dir_bad.write(
        "main.kk",
        r#"
use vault.{ Vault }
Vault { tag = "forged", .. }
"#,
    );
    let mut cache_bad = ModuleCache::new();
    let err = eval_separate(&dir_bad, &mut cache_bad)
        .expect_err("sealed opaque record default fill outside defining module must fail");
    assert!(
        err.contains("opaque") || err.contains("sealed"),
        "expected sealed opaque error across modules, got: {}",
        err
    );
}

#[test]
fn record_defaults_std_os_ergonomics() {
    // Construct std.os request/option records with `, ..` WITHOUT writing `Stdin-Bytes`
    // or referencing `default-*` helper records.
    let out = eval_ok(
        r#"
use std.os.{ exec-proc }

_ = exec-proc
req = Proc-Req { argv = ["id"], .. }
ireq = Interactive-Proc-Req { argv = ["sh"], .. }
w0 = Write-Opts { .. }
w1 = Write-Opts { mode = Some 0o644, .. }
b0 = Batch-Opts { .. }
b1 = Batch-Opts { fail-fast = true, .. }

(
    req.argv,
    is-none req.cwd,
    req.env == None,
    req.timeout-ms == None,
    ireq.argv,
    is-none ireq.cwd,
    ireq.env == None,
    w0.mode == None and not w0.sync,
    w1.mode == Some 0o644 and not w1.sync,
    b0.max-concurrency == 4 and not b0.fail-fast,
    b1.max-concurrency == 4 and b1.fail-fast,
)
"#,
    );
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::list(vec![Data::string("id")]),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::list(vec![Data::string("sh")]),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // Closed construction without `, ..` still requires all fields and prints the hint.
    let err = check_err_msg(
        r#"
use std.os.{ exec-proc }
_ = exec-proc
req = Proc-Req { argv = ["id"] }
"#,
    );
    assert!(
        err.contains("add trailing `, ..` to use default field values"),
        "expected `, ..` hint for `Proc-Req {{ argv = [\"id\"] }}`, got: {}",
        err
    );
}

#[test]
fn record_defaults_repl_session_persistence() {
    let mut session = Session::new();
    session
        .eval_str(
            r#"
record Cfg = {
    host :: String,
    port :: Int = 8080,
    tls :: Bool = false,
}
"#,
        )
        .expect("turn 1: declare record with defaults");

    let out = session
        .eval_str("c = Cfg { host = \"localhost\", .. }\n(c.host, c.port, c.tls)")
        .expect("turn 2: construct with `, ..`");
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::string("localhost"),
            Data::Integer(8080),
            Data::Boolean(false),
        ])
    );

    // Failed closed construction emits hint and leaves session intact.
    let err = session
        .eval_str(r#"Cfg { host = "bad" }"#)
        .expect_err("turn 3: closed construction missing defaults must fail");
    let err_msg = format!("{:?}", err);
    assert!(
        err_msg.contains("add trailing `, ..` to use default field values"),
        "expected hint in REPL error, got: {}",
        err_msg
    );

    let out2 = session
        .eval_str("c2 = Cfg { host = \"prod\", port = 443, .. }\n(c2.host, c2.port, c2.tls)")
        .expect("turn 4: override defaulted field");
    assert_eq!(
        out2,
        Data::tuple(vec![
            Data::string("prod"),
            Data::Integer(443),
            Data::Boolean(false),
        ])
    );

    // Sealed opaque record persisted in REPL cannot be constructed outside its module.
    session
        .eval_str(
            r#"
vault-mod = module do
    @pub { Vault-Cfg, make-vault, read-retries }
    opaque record Vault-Cfg = {
        name :: String,
        retries :: Int = 5,
    }
    make-vault = name -> Vault-Cfg { name, .. }
    read-retries :: Vault-Cfg -> Int
    read-retries = v -> v.retries
end
use vault-mod.{ Vault-Cfg, make-vault, read-retries }
"#,
        )
        .expect("turn 5: define opaque record module");

    let ok_v = session
        .eval_str(r#"read-retries (make-vault "ok")"#)
        .expect("turn 6: construct via module helper");
    assert_eq!(ok_v, Data::Integer(5));

    let err_v = session
        .eval_str(r#"Vault-Cfg { name = "forged", .. }"#)
        .expect_err("turn 7: direct sealed opaque default fill must fail");
    let err_v_msg = format!("{:?}", err_v);
    assert!(
        err_v_msg.contains("opaque") || err_v_msg.contains("sealed"),
        "expected sealed opaque error in REPL, got: {}",
        err_v_msg
    );
}

#[test]
fn record_defaults_formatter_inspector_and_docgen() {
    // 1. Formatter preserves tight generic types and normal value spacing in defaults,
    //    and is strictly idempotent.
    let src = r#"record Server-Cfg = {
    host :: String,
    ports :: Option[List[Int]] = Some [80, 443],
    tags :: Set[Keyword] = #{:dev, :prod},
    tls :: Bool = false,
}

mk = host -> Server-Cfg { host, .. }
all-def = () -> Server-Cfg { host = "a", .. }
"#;
    let fmt1 = format_source(src).expect("format_source first pass");
    let fmt2 = format_source(&fmt1).expect("format_source second pass");
    assert_eq!(fmt1, fmt2, "formatter must be idempotent on record defaults");
    assert!(
        fmt1.contains("ports :: Option[List[Int]] = Some [80, 443],"),
        "expected tight type args + spaced value default, got:\n{}",
        fmt1
    );
    assert!(
        fmt1.contains("Server-Cfg { host, .. }"),
        "expected `, ..` preserved cleanly, got:\n{}",
        fmt1
    );

    // 2. Formatter is idempotent on `std-os.kk` (which now contains record defaults).
    let std_os_src = include_str!("../../src/std-os.kk");
    let os_fmt1 = format_source(std_os_src).expect("format std-os.kk pass 1");
    let os_fmt2 = format_source(&os_fmt1).expect("format std-os.kk pass 2");
    assert_eq!(os_fmt1, os_fmt2, "std-os.kk must format idempotently");

    // 3. Inspector analysis: zero errors, no false unused-binding lint on punned `Cfg { host, .. }`,
    //    and symbol extraction recognizes `record Server-Cfg`.
    let analysis = analyze_document(Source::source(src));
    assert!(
        analysis.diagnostics.is_empty(),
        "expected zero inspector errors on record defaults, got: {:?}",
        analysis.diagnostics
    );
    let unused_host: Vec<_> = analysis
        .warnings
        .iter()
        .filter(|w| w.message.contains("host") && w.message.to_lowercase().contains("unused"))
        .collect();
    assert!(
        unused_host.is_empty(),
        "punned field in `Server-Cfg {{ host, .. }}` must not trigger unused lint: {:?}",
        unused_host
    );
    assert!(
        analysis.symbols.iter().any(|s| s.name == "Server-Cfg"),
        "expected Server-Cfg symbol in outline: {:?}",
        analysis.symbols
    );

    // 4. Docgen extracts and renders records with defaults cleanly.
    let doc_src = r#"@pub { Server-Cfg }
;;; HTTP server configuration with constant defaults.
record Server-Cfg = {
    host :: String,
    port :: Int = 8080,
}
"#;
    let mdoc = extract_module_doc(Source::source(doc_src));
    let md = render_module_markdown(&mdoc);
    assert!(
        md.contains("Server-Cfg") && md.contains("port :: Int = 8080"),
        "expected docgen markdown to include record default signature, got:\n{}",
        md
    );
}

#[test]
fn record_defaults_bidirectional_check_isolation_and_std_os_mock() {
    // 1. Bidirectional check against nominal type, union type, and lexical isolation
    //    with outer shadowed variables (making sure outer scopes remain intact).
    let out = eval_ok(
        r#"
record Endpoint = {
    host :: String,
    port :: Int = 443,
    weight :: Float = 1.25,
}

mk-endpoint :: String -> Endpoint
mk-endpoint = host -> Endpoint { host, .. }

mk-union :: Bool -> Endpoint | Int
mk-union = flag -> if flag do Endpoint { host = "u", .. } else 7 end

;; Outer local with same name as a field must not corrupt record default hoisting or outer scope.
port = 9999
record Isolated = {
    label :: String,
    port :: Int = 80,
}
iso = Isolated { label = "ok", .. }

e1 = mk-endpoint "api.local"
u1 = match mk-union true do
    | Endpoint { host, port, .. } -> (host, port)
    | _ -> ("", 0)
end

(e1.host, e1.port, is-float e1.weight and e1.weight == 1.25, u1, iso.port, port)
"#,
    );
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::string("api.local"),
            Data::Integer(443),
            Data::Boolean(true),
            Data::tuple(vec![Data::string("u"), Data::Integer(443)]),
            Data::Integer(80),
            Data::Integer(9999),
        ])
    );

    // 2. Shadowed `map-empty` / `set-empty` by name must fail in defaults, while `{}` / `#{}`
    //    syntax literals remain unaffected.
    let err_shadow_map = check_err_msg(
        r#"
map-empty = () -> 1
record Bad = { m :: Map[String, Int] = map-empty () }
"#,
    );
    assert!(
        !err_shadow_map.is_empty(),
        "shadowed `map-empty ()` in default must fail"
    );

    let ok_lit_map = eval_ok(
        r#"
map-empty = () -> 1
record Ok-Lit = { m :: Map[String, Int] = {}, s :: Set[Int] = #{} }
r = Ok-Lit { .. }
(map-count r.m, set-count r.s, map-empty ())
"#,
    );
    assert_eq!(
        ok_lit_map,
        Data::tuple(vec![Data::Integer(0), Data::Integer(0), Data::Integer(1)])
    );

    // 3. Expanded nested record default hitting MAX_RECORD_DEFAULT_NODES (512) fails cleanly.
    let chunk_items: Vec<&str> = (0..180).map(|_| "1").collect();
    let expanded_big_src = format!(
        r#"
record Chunk = {{ xs :: List[Int] = [{}] }}
record Mega = {{ trio :: (Chunk, Chunk, Chunk) = (Chunk {{ .. }}, Chunk {{ .. }}, Chunk {{ .. }}) }}
"#,
        chunk_items.join(", ")
    );
    let err_expanded_big = check_err_msg(&expanded_big_src);
    assert!(
        err_expanded_big.contains("size") || err_expanded_big.contains("512"),
        "expanded nested defaults exceeding 512 nodes must be rejected, got: {}",
        err_expanded_big
    );

    // 4. End-to-end `std.os.exec-proc` with `Proc-Req { argv = [...], .. }` mocked via `on-effect`,
    //    verifying the `Stdin-Bytes (bytes-empty ())` default payload at runtime.
    let mock_out = eval_ok(
        r#"
use std.os.{ exec-proc }

run-mocked = () -> do
    on-effect k do
        | Exec-Proc req -> do
            stdin-len = match req.stdin do
                | Stdin-Bytes bs -> bytes-len bs
                | Stdin-Secret _ -> -1
            end
            k.resume (Ok (Proc-Output {
                stdout = bytes-from-str (to-string stdin-len),
                stderr = bytes-empty (),
                exit-code = 0,
                signal = None,
            }))
        end
    end
    match exec-proc (Proc-Req { argv = ["echo", "hi"], .. }) do
        | Ok out -> (out.exit-code, bytes-to-str out.stdout)
        | Err _ -> (-1, Err "failed")
    end
end

run-mocked ()
"#,
    );
    assert_eq!(
        mock_out,
        Data::tuple(vec![
            Data::Integer(0),
            Data::label("Ok", Data::string("0")),
        ])
    );
}

#[test]
fn remediation_record_default_dos_opaque_isolation_and_trail() {
    // MUST-FIX #5a: Doubling alias chain inside record default type expansion
    // fails closed cleanly within step/node budget instead of OOMing.
    let mut alias_bomb = String::from("type P1[a] = (a, a)\n");
    for i in 2..=22 {
        alias_bomb.push_str(&format!("type P{}[a] = P{}[P{}[a]]\n", i, i - 1, i - 1));
    }
    alias_bomb.push_str("record Bomb = { x :: P22[Int] | Int = 1 }\n");
    let alias_err = check_err_msg(&alias_bomb);
    assert!(
        alias_err.contains("complexity limit") || alias_err.contains("budget") || alias_err.contains("depth"),
        "doubling alias chain in record default must hit complexity cap, got: {}",
        alias_err
    );

    // MUST-FIX #5b: Binary record default DAG amplifying a large string fails closed
    // via string-weighted `cost_capped` budget.
    let big_str = "a".repeat(4096);
    let mut str_dag = format!("record S0 = {{ s :: String = \"{}\" }}\n", big_str);
    for i in 1..=8 {
        str_dag.push_str(&format!(
            "record S{} = {{ l :: S{} = S{} {{ .. }}, r :: S{} = S{} {{ .. }} }}\n",
            i,
            i - 1,
            i - 1,
            i - 1,
            i - 1
        ));
    }
    let str_err = check_err_msg(&str_dag);
    assert!(
        str_err.contains("size") || str_err.contains("512"),
        "string-amplifying binary record default DAG must hit size cap, got: {}",
        str_err
    );

    // MUST-FIX #6: Cross-module `PortableConst` default constructors and nested records
    // must NOT be sealed by unrelated local `opaque` types with colliding names in consumer.
    let dir = TempDir::new("opaque_default_isolation");
    dir.write(
        "prov.kk",
        r#"
@pub { Tag, Inner, Cfg, read-tag }
type Tag =
    | Mk-Tag Int
    | Empty-Tag
record Inner = { v :: Int }
record Cfg = {
    t :: Tag = Mk-Tag 7,
    e :: Tag = Empty-Tag,
    inner :: Inner = Inner { v = 9 },
}
read-tag = x -> match x do
    | Mk-Tag n -> n
    | Empty-Tag -> 0
end
"#,
    );
    dir.write(
        "main.kk",
        r#"
use prov.{ Cfg, read-tag }

opaque type Local-Tag =
    | Mk-Tag String
    | Empty-Tag
opaque record Inner = { secret :: String }

local-wrap = s -> Mk-Tag s
local-rec = s -> Inner { secret = s }

c = Cfg { .. }
(
    read-tag c.t,
    read-tag c.e,
    c.inner.v,
    match local-wrap "ok" do
        | Mk-Tag s -> s
        | Empty-Tag -> ""
    end,
    (local-rec "hi").secret,
)
"#,
    );
    let mut cache = ModuleCache::new();
    let res = eval_separate(&dir, &mut cache)
        .expect("cross-module record defaults must not be sealed by unrelated consumer opaque types");
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::Integer(7),
            Data::Integer(0),
            Data::Integer(9),
            Data::string("ok"),
            Data::string("hi"),
        ])
    );

    // Hardening: `record_default_sites_trail` rollback under intersection checking.
    let inter_rec_ok = eval_ok(
        r#"
record Opts = {
    retries :: Int = 3,
    label :: String = "def",
}
make-opts :: Int -> Opts
make-opts :: String -> Opts
make-opts = x -> if is-int x do Opts { retries = x, .. } else Opts { label = x, .. } end

o1 = make-opts 7
o2 = make-opts "hi"
(o1.retries, o1.label, o2.retries, o2.label)
"#,
    );
    assert_eq!(
        inter_rec_ok,
        Data::tuple(vec![
            Data::Integer(7),
            Data::string("def"),
            Data::Integer(3),
            Data::string("hi"),
        ])
    );
}

#[test]
fn audit_r1_record_default_contract_bypass_via_structural_record_neg_and_constrained() {
    // All contract-bypass forms via structural records (direct and aliased), inherited
    // `NominalRecordDefaults`, lists of structural records, and negated contract types must
    // fail at compile time with contract rejection.
    let cases = [
        (
            "structural record field with NominalRecord",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Box = { x :: Int }
record Outer = { a :: { x :: Port } = Box { x = 0 } }
"#,
        ),
        (
            "aliased structural record field with NominalRecord",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
type Has-Port = { x :: Port }
record Box = { x :: Int }
record Outer = { a :: Has-Port = Box { x = 0 } }
"#,
        ),
        (
            "structural record field with inherited NominalRecordDefaults",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Inner = { x :: Int = 0 }
record Outer = { b :: { x :: Port } = Inner { .. } }
"#,
        ),
        (
            "non-empty List of double-negated contract",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Outer = { ps :: List[not (not Port)] = [0] }
"#,
        ),
        (
            "double-negated contract type",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Outer = { port :: not (not Port) = 0 }
"#,
        ),
        (
            "Option of double-negated contract populated with Some 0",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Outer = { opt :: Option[not (not Port)] = Some 0 }
"#,
        ),
    ];

    for (label, src) in cases {
        let msg = check_err_msg(src);
        assert!(
            msg.contains("contract") || msg.contains("where"),
            "A-HIGH-1 `{}` expected contract rejection, got: {}",
            label,
            msg
        );
    }

    // Open structural record forms and mismatched non-empty List of structural record also
    // fail closed at compile time.
    for (label, src) in [
        (
            "open structural record field with NominalRecord",
            "type Port = Int where p -> p >= 1 and p <= 65535\nrecord Box = { x :: Int }\nrecord Outer = { a :: { x :: Port, .. } = Box { x = 0 } }\n",
        ),
        (
            "open structural record field with NominalRecordDefaults",
            "type Port = Int where p -> p >= 1 and p <= 65535\nrecord Inner = { x :: Int = 0 }\nrecord Outer = { b :: { x :: Port, .. } = Inner { .. } }\n",
        ),
        (
            "non-empty List of open structural record",
            "type Port = Int where p -> p >= 1 and p <= 65535\nrecord Box = { x :: Int }\nrecord Outer = { c :: List[{ x :: Port, .. }] = [Box { x = 0 }] }\n",
        ),
        (
            "non-empty List of closed structural record with NominalRecord",
            "type Port = Int where p -> p >= 1 and p <= 65535\nrecord Box = { x :: Int }\nrecord Outer = { c :: List[{ x :: Port }] = [Box { x = 0 }] }\n",
        ),
    ] {
        let msg = check_err_msg(src);
        assert!(
            !msg.is_empty(),
            "A-HIGH-1 `{}` must fail at compile time",
            label
        );
    }

    // Empty container / None defaults for the same types remain cleanly allowed.
    let empty_ok = eval_ok(
        r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Safe-Empty = {
    xs :: List[{ x :: Port }] = [],
    ps :: List[not (not Port)] = [],
    opt :: Option[not (not Port)] = None,
}
s = Safe-Empty { .. }
(count s.xs, count s.ps, is-none s.opt)
"#,
    );
    assert_eq!(
        empty_ok,
        Data::tuple(vec![
            Data::Integer(0),
            Data::Integer(0),
            Data::Boolean(true),
        ])
    );
}

#[test]
fn audit_r2_record_defaults_chain_depth_canonical_contract_and_constrained_has_fields() {
    // 1. [R2-A-HIGH-2] Deep forward-chained record defaults must fail cleanly with a
    //    diagnostic instead of overflowing the native Rust stack (both direct and Option-wrapped).
    {
        let mut chain = String::new();
        for k in 0..100 {
            chain.push_str(&format!(
                "record R{} = {{ x :: R{} = R{} {{ .. }} }}\n",
                k,
                k + 1,
                k + 1
            ));
        }
        chain.push_str("record R100 = { x :: Int = 1 }\n");
        let err = check_err_msg(&chain);
        assert!(
            err.contains("depth") || err.contains("complexity limit"),
            "R2-A-HIGH-2 100-record forward chain must fail cleanly with depth/limit diagnostic, got:\n{}",
            err
        );
    }
    {
        let mut opt_chain = String::new();
        for k in 0..150 {
            opt_chain.push_str(&format!(
                "record O{} = {{ next :: Option[O{}] = Some (O{} {{ next = None, .. }}), y :: Int = 1 }}\n",
                k,
                k + 1,
                k + 1
            ));
        }
        opt_chain.push_str("record O150 = { next :: Option[Int] = None, y :: Int = 1 }\n");
        let err = check_err_msg(&opt_chain);
        assert!(
            err.contains("depth") || err.contains("complexity limit"),
            "R2-A-HIGH-2 150-record Option forward chain must fail cleanly with depth/limit diagnostic, got:\n{}",
            err
        );
    }

    // 2. [R2-B-HIGH-1 / R2-A-MED-2 / R2-A-LOW-1] Canonical lookup and fail-closed validation
    //    in `validate_portable_const_against_expected_pte` across private helpers and shadowed
    //    consumer types (NominalRecord, CtorApp, and StructVariant).
    for (label, src) in [
        (
            "cross-module private NominalRecord helper",
            r#"
prov = module do
    @pub { Inner }
    record Sub[a] = { v :: a | Int = 0 }
    record Inner[a] = { s :: Sub[a] = Sub { .. } }
end
use prov.{ Inner }
type Port = Int where p -> p >= 1 and p <= 65535
record Outer = { x :: Inner[Port] = Inner { .. } }
"#,
        ),
        (
            "shadowed consumer NominalRecord",
            r#"
m = module do
    @pub { Inner }
    record Box[a] = { v :: a | Int = 0 }
    record Inner[a] = { s :: Box[a] = Box { .. } }
end
use m.{ Inner }
record Box = { dummy :: String }
type Pos = Int where n -> n > 0
record Outer = { x :: Inner[Pos] = Inner { .. } }
"#,
        ),
        (
            "cross-module private CtorApp helper",
            r#"
prov = module do
    @pub { Inner }
    type Wrap[a] = | Mk (a | Int)
    record Inner[a] = { w :: Wrap[a] = Mk 0 }
end
use prov.{ Inner }
type Pos = Int where n -> n > 0
record Outer = { x :: Inner[Pos] = Inner { .. } }
"#,
        ),
        (
            "shadowed consumer CtorApp",
            r#"
prov = module do
    @pub { Inner }
    type Wrap[a] = | Mk (a | Int)
    record Inner[a] = { w :: Wrap[a] = Mk 0 }
end
use prov.{ Inner }
type Wrap = | Mk String
type Pos = Int where n -> n > 0
record Outer = { x :: Inner[Pos] = Inner { .. } }
"#,
        ),
        (
            "cross-module private StructVariant helper",
            r#"
prov = module do
    @pub { Inner }
    type Wrap[a] = | Mk { v :: a | Int }
    record Inner[a] = { w :: Wrap[a] = Mk { v = 0 } }
end
use prov.{ Inner }
type Pos = Int where n -> n > 0
record Outer = { x :: Inner[Pos] = Inner { .. } }
"#,
        ),
        (
            "shadowed consumer StructVariant",
            r#"
prov = module do
    @pub { Inner }
    type Wrap[a] = | Mk { v :: a | Int }
    record Inner[a] = { w :: Wrap[a] = Mk { v = 0 } }
end
use prov.{ Inner }
type Wrap = | Mk { dummy :: String }
type Pos = Int where n -> n > 0
record Outer = { x :: Inner[Pos] = Inner { .. } }
"#,
        ),
    ] {
        let err = check_err_msg(src);
        assert!(
            err.contains("contract") || err.contains("where"),
            "R2-B-HIGH-1 `{}` expected contract rejection, got:\n{}",
            label,
            err
        );
    }

    // Separate-compilation cross-module private helper also fails closed with contract rejection.
    {
        let dir = TempDir::new("r2_private_helper_contract_bypass");
        dir.write(
            "prov.kk",
            r#"
@pub { Inner }
record Sub[a] = { v :: a | Int = 0 }
record Inner[a] = { s :: Sub[a] = Sub { .. } }
"#,
        );
        dir.write(
            "main.kk",
            r#"
use prov.{ Inner }
record Sub = { dummy :: String }
type Port = Int where p -> p >= 1 and p <= 65535
record Outer = { x :: Inner[Port] = Inner { .. } }
Outer { .. }
"#,
        );
        let mut cache = ModuleCache::new();
        let err = eval_separate(&dir, &mut cache)
            .expect_err("separate-compilation private/shadowed record default contract bypass must fail");
        assert!(
            err.contains("contract") || err.contains("where"),
            "expected contract rejection in separate compilation, got:\n{}",
            err
        );
    }

    // 3. [R2-A-MED-1] `PortableTypeExpr::Constrained` `has_fields` contracts (both direct,
    //    concrete-record instantiated, and substituted through a generic type parameter) must
    //    not be stripped before contract checks.
    for (label, src) in [
        (
            "direct Constrained has_fields contract",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
type Has-Port[r] = r has { x :: Port } => r | Int
record Outer[r] = { f :: Has-Port[r] = 0 }
"#,
        ),
        (
            "concrete record Constrained has_fields contract",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Port-Box = { x :: Port }
type Has-Port[r] = r has { x :: Port } => r | Int
record Outer = { f :: Has-Port[Port-Box] = 0 }
"#,
        ),
        (
            "substituted Constrained has_fields contract",
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
record Port-Box = { x :: Port }
type Has-Field[a, r] = r has { x :: a } => r | Int
record Outer = { f :: Has-Field[Port, Port-Box] = 0 }
"#,
        ),
    ] {
        let err = check_err_msg(src);
        assert!(
            err.contains("contract") || err.contains("where"),
            "R2-A-MED-1 `{}` expected contract rejection, got:\n{}",
            label,
            err
        );
    }

    // Contract-free `Constrained` `has_fields` default instantiated at a satisfying record
    // remains cleanly accepted.
    let ok_constrained = eval_ok(
        r#"
record Point = { x :: Int }
type Has-Int[r] = r has { x :: Int } => r | Int
record Outer = { f :: Has-Int[Point] = 0 }
o = Outer { .. }
match o.f do
    | Point { x } -> x
    | n -> n
end
"#,
    );
    assert_eq!(ok_constrained, Data::Integer(0));
}

#[test]
fn audit_r3_record_default_budget_stack_depth_and_precharge() {
    use std::time::Instant;

    let big_str = "a".repeat(31_500);

    // 1. [R3-A-HIGH-1] Exact Panel A R3 exploit Part 1: `A0` with 31,500-byte string default,
    //    `A1` with 200 fields `A0 { .. }`, and 100 constructions `[A1 { .. }, ...]`.
    {
        let mut src = format!("record A0 = {{ s :: String = \"{}\" }}\n", big_str);
        src.push_str("record A1 = {\n");
        for i in 0..200 {
            src.push_str(&format!("    f{} :: A0 = A0 {{ .. }},\n", i));
        }
        src.push_str("}\nxs = [\n");
        for _ in 0..100 {
            src.push_str("    A1 { .. },\n");
        }
        src.push_str("]\ncount xs\n");

        let t0 = Instant::now();
        let err = check_err_msg(&src);
        assert!(
            t0.elapsed().as_secs() < 5,
            "R3-A-HIGH-1 A0->A1 amplification must fail quickly, took {:?}",
            t0.elapsed()
        );
        assert!(
            err.contains("budget") || err.contains("complexity limit") || err.contains("size"),
            "R3-A-HIGH-1 A0->A1 amplification expected budget error, got:\n{}",
            err
        );
    }

    // 2. [R3-A-HIGH-1] Exact Panel A R3 exploit Part 2: `A0` with 31,500-byte string default
    //    plus 1,000 direct `A0 { .. }` fill sites must hit the cumulative fill budget quickly.
    {
        let mut src = format!("record A0 = {{ s :: String = \"{}\" }}\nxs = [\n", big_str);
        for _ in 0..1_000 {
            src.push_str("    A0 { .. },\n");
        }
        src.push_str("]\ncount xs\n");

        let t0 = Instant::now();
        let err = check_err_msg(&src);
        assert!(
            t0.elapsed().as_secs() < 5,
            "R3-A-HIGH-1 1,000 direct A0 fill sites must fail quickly, took {:?}",
            t0.elapsed()
        );
        assert!(
            err.contains("budget") || err.contains("complexity limit"),
            "R3-A-HIGH-1 1,000 direct A0 fill sites expected budget error, got:\n{}",
            err
        );
    }

    // 3. [R3-A-HIGH-1] Cumulative per-unit constant-default budget across multiple records
    //    staying under the per-record cap individually (`3 * ~495 < 2048` each, 40 records).
    {
        let mut src = format!("record A0 = {{ s :: String = \"{}\" }}\n", big_str);
        for r in 0..40 {
            src.push_str(&format!(
                "record B{} = {{ a :: A0 = A0 {{ .. }}, b :: A0 = A0 {{ .. }}, c :: A0 = A0 {{ .. }} }}\n",
                r
            ));
        }
        let t0 = Instant::now();
        let err = check_err_msg(&src);
        assert!(
            t0.elapsed().as_secs() < 5,
            "R3-A-HIGH-1 cross-record cumulative constant budget must fail quickly, took {:?}",
            t0.elapsed()
        );
        assert!(
            err.contains("budget") || err.contains("complexity limit"),
            "R3-A-HIGH-1 cross-record cumulative constant budget expected budget error, got:\n{}",
            err
        );
    }

    // 4. [R3-A-HIGH-1] Positive O(1) Arc-sharing control: 500 explicit `A0 { s = "ok" }`
    //    constructions (not omitting `s`) never deep-clone the 31,500-byte default.
    {
        let mut src = format!("record A0 = {{ s :: String = \"{}\" }}\nxs = [\n", big_str);
        for _ in 0..500 {
            src.push_str("    A0 { s = \"ok\" },\n");
        }
        src.push_str("]\ncount xs\n");
        let t0 = Instant::now();
        let out = eval_ok(&src);
        assert!(
            t0.elapsed().as_secs() < 5,
            "O(1) Arc-shared RecordDef.defaults explicit constructions took {:?}",
            t0.elapsed()
        );
        assert_eq!(out, Data::Integer(500));
    }

    // 5. [R3-A-MED-1] Exact Panel A R3 repro: 32-record forward chain `R1..R32` where each `Ri`
    //    wraps `R(i+1) { .. }` inside nested tuples/lists must fail cleanly with a nesting depth
    //    error on a 2 MiB stack thread (never `O(MAX_RECORD_DEFAULT_DEPTH^2)` frames).
    {
        let handle = std::thread::Builder::new()
            .name("r3-a-med-1-2mib".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut list_chain = String::new();
                let mut tuple_chain = String::new();
                for i in 1..32 {
                    let mut list_ty = format!("R{}", i + 1);
                    let mut list_val = format!("R{} {{ .. }}", i + 1);
                    let mut tup_ty = format!("T{}", i + 1);
                    let mut tup_val = format!("T{} {{ .. }}", i + 1);
                    for _ in 0..10 {
                        list_ty = format!("List[{}]", list_ty);
                        list_val = format!("[{}]", list_val);
                        tup_ty = format!("({}, Int)", tup_ty);
                        tup_val = format!("({}, 0)", tup_val);
                    }
                    list_chain.push_str(&format!(
                        "record R{} = {{ x :: {} = {} }}\n",
                        i, list_ty, list_val
                    ));
                    tuple_chain.push_str(&format!(
                        "record T{} = {{ x :: {} = {} }}\n",
                        i, tup_ty, tup_val
                    ));
                }
                list_chain.push_str("record R32 = { x :: Int = 1 }\n");
                tuple_chain.push_str("record T32 = { x :: Int = 1 }\n");

                for (label, src) in [
                    ("32-record nested-list forward chain", list_chain),
                    ("32-record nested-tuple forward chain", tuple_chain),
                ] {
                    let err = check_err_msg(&src);
                    assert!(
                        err.contains("depth"),
                        "R3-A-MED-1 `{}` expected nesting depth rejection, got:\n{}",
                        label,
                        err
                    );
                }
            })
            .expect("spawn 2 MiB stack thread");
        handle
            .join()
            .expect("R3-A-MED-1 2 MiB stack thread must not overflow or panic");
    }

    // 6. [R3-A-LOW-1] Pre-charge budget before cloning `TypeDef::Alias.target` and
    //    `RecordDef.fields` in record-default helpers.
    {
        let mut alias_dag = String::from("type D0 = (Int, Int)\n");
        for i in 1..=16 {
            alias_dag.push_str(&format!("type D{} = (D{}, D{})\n", i, i - 1, i - 1));
        }
        alias_dag.push_str("record Use-Alias = { x :: D16 | Int = 0 }\n");

        let t0 = Instant::now();
        let err = check_err_msg(&alias_dag);
        assert!(
            t0.elapsed().as_secs() < 5,
            "R3-A-LOW-1 alias DAG pre-charge took {:?}",
            t0.elapsed()
        );
        assert!(
            err.contains("complexity limit") || err.contains("budget") || err.contains("expansion"),
            "R3-A-LOW-1 alias DAG expected complexity/budget limit error, got:\n{}",
            err
        );
    }
}

#[test]
fn audit_r4_record_default_budget_exceeded_wording_and_union_short_circuit() {
    use std::time::Instant;

    let big_str = "a".repeat(31_500);

    // 1. [R4-A-LOW-1] All record-default budget diagnostics consistently use `"exceeded"`
    //    so `check_expr_union_fallback` short-circuits immediately instead of retrying
    //    remaining union candidates.
    {
        // Per-field constant size budget
        let oversized_str = "b".repeat(40_000);
        let err_field = check_err_msg(&format!(
            "record Too-Big = {{ s :: String = \"{}\" }}\n",
            oversized_str
        ));
        assert!(
            err_field.contains("exceeded"),
            "per-field constant size budget error must contain `exceeded`, got:\n{}",
            err_field
        );

        // Per-record cumulative default budget
        let err_rec = check_err_msg(&format!(
            "record A0 = {{ s :: String = \"{}\" }}\n\
             record Over-Rec = {{ a :: A0 = A0 {{ .. }}, b :: A0 = A0 {{ .. }}, c :: A0 = A0 {{ .. }}, d :: A0 = A0 {{ .. }}, e :: A0 = A0 {{ .. }} }}\n",
            big_str
        ));
        assert!(
            err_rec.contains("exceeded"),
            "per-record cumulative default budget error must contain `exceeded`, got:\n{}",
            err_rec
        );

        // Cross-record compilation-unit cumulative constant budget
        let mut src_unit = format!("record A0 = {{ s :: String = \"{}\" }}\n", big_str);
        for r in 0..40 {
            src_unit.push_str(&format!(
                "record B{} = {{ a :: A0 = A0 {{ .. }}, b :: A0 = A0 {{ .. }}, c :: A0 = A0 {{ .. }} }}\n",
                r
            ));
        }
        let err_unit = check_err_msg(&src_unit);
        assert!(
            err_unit.contains("exceeded"),
            "compilation-unit cumulative constant budget error must contain `exceeded`, got:\n{}",
            err_unit
        );
    }

    // 2. [R4-A-LOW-1] Fill materialization budget exhaustion inside a multi-member union
    //    annotation short-circuits immediately with `"exceeded"` rather than falling back
    //    through remaining union members.
    {
        let mut src = format!("record A0 = {{ s :: String = \"{}\" }}\n", big_str);
        src.push_str("record Alt = { tag :: Int }\n");
        src.push_str("xs = [\n");
        for _ in 0..40 {
            src.push_str("    (A0 { .. } :: A0 | Alt | Int | String | Bool),\n");
        }
        src.push_str("]\n0\n");
        let t0 = Instant::now();
        let err = check_err_msg(&src);
        assert!(
            t0.elapsed().as_secs() < 5,
            "R4-A-LOW-1 union-checked fill budget exhaustion must short-circuit quickly, took {:?}",
            t0.elapsed()
        );
        assert!(
            err.contains("exceeded"),
            "R4-A-LOW-1 union-checked fill budget error must contain `exceeded`, got:\n{}",
            err
        );
    }
}
