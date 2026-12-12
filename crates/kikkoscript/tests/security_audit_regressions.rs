//! Regression tests for the Trail of Bits / Colin Percival / tptacek joint
//! security audit fixes plus user-verified language semantics (`use mod.macro`
//! single-item imports and Castagna `[&]` multi-dispatch singletons).

use std::sync::Arc;

use kikkoscript::{
    common::{
        closure::Closure,
        data::Data,
        lambda::Lambda,
        opcode::Opcode,
        regex::RegexProgram,
        source::Source,
        ty::{SingletonTy, Ty},
    },
    compiler,
    host::{Host, HostError},
    kernel, typecheck_with_prelude,
};

#[test]
fn single_item_unbraced_macro_import_auto_qualifies_module_helpers() {
    let src = r#"
math-mac = mod {
    scale = n -> n * 2
    macro doubled = [e] -> quote { tmp = scale ($e); tmp + 1 }
}
use math-mac.doubled
scale = 20
doubled scale
"#;
    let out: i64 = Host::sandbox(500_000).eval_str_as(src).unwrap();
    assert_eq!(out, 41);
}

#[test]
fn raku_multi_sub_literal_dispatch_in_castagna_intersection() {
    let ok_src = r#"
a: ([&] ('monday' -> True) ('tuesday' -> False) ('wednesday' -> True)) = day -> match day {
    | 'monday'    -> True
    | 'tuesday'   -> False
    | 'wednesday' -> True
}
m: True = a 'monday'
t: False = a 'tuesday'
w: True = a 'wednesday'
d: 'monday' | 'wednesday' = 'monday'
r: True = a d
(m, t, w, r)
"#;
    let out: (bool, bool, bool, bool) = Host::sandbox(500_000).eval_str_as(ok_src).unwrap();
    assert_eq!(out, (true, false, true, true));

    let bad_src = r#"
a: ([&] ('monday' -> True) ('tuesday' -> False) ('wednesday' -> True)) = day -> match day {
    | 'monday'    -> True
    | 'tuesday'   -> False
    | 'wednesday' -> True
}
a 'thursday'
"#;
    let err = typecheck_with_prelude(Source::source(bad_src)).unwrap_err();
    assert!(
        err.to_string().contains("outside intersection function domain"),
        "expected static domain rejection, got: {}",
        err
    );
}

#[test]
fn c1_independent_deep_dag_ord_comparison_in_map_and_set_finishes_fast() {
    // Two independently built depth-35 DAGs have distinct Arc pointers at every
    // level (defeating pointer-equality shortcuts) and 2^35 logical leaves.
    // Memoized Ord/cmp_bounded must complete in milliseconds.
    let src = r#"
type Dag =
    | Leaf Int
    | Node (Dag, Dag)
mk = n -> if n == 0 then Leaf 1 else {
    sub = mk (n - 1)
    Node (sub, sub)
}
a = mk 35
b = mk 35
m = map-empty () |> map-assoc a 1 |> map-assoc b 2
s = set-empty () |> set-conj a |> set-conj b
(a == b, map-count m, set-count s)
"#;
    let out: (bool, i64, i64) = Host::sandbox(500_000).eval_str_as(src).unwrap();
    assert_eq!(out, (true, 1, 1));
}

#[test]
fn c2_regex_replace_amplification_halts_at_memory_budget_and_ws_is_budgeted() {
    let amp_src = r#"
big = "abcdefghij"
rep = big + big + big + big + big + big + big + big + big + big
r1 = rep + rep + rep + rep + rep + rep + rep + rep + rep + rep
regex-replace Qr{""} r1 "01234567890123456789012345678901234567890123456789"
"#;
    let err = Host::sandbox(500_000)
        .with_memory_budget(8_192)
        .eval_str(amp_src)
        .unwrap_err();
    match err {
        HostError::Runtime(trace) => {
            assert_eq!(
                trace.kind(),
                "Resource",
                "expected Resource error, got: {}",
                trace
            );
        }
        other => panic!("expected runtime Resource error, got: {:?}", other),
    }

    // `<ws>` scanning a long whitespace run must charge step budget.
    let rx = RegexProgram::compile("<ws>", Default::default()).unwrap();
    let spaces = " ".repeat(10_000);
    let mut tiny_budget = 10usize;
    let res = rx.find_first(&spaces, &mut tiny_budget);
    assert!(
        res.is_err(),
        "expected <ws> scan over 10k spaces to exhaust tiny step budget"
    );
}

#[test]
fn c3_exponential_type_alias_dag_dnf_intersection_and_clamp_levels_bounded() {
    // 1. 4^18 exponential type-alias DAG must hit resolve_type_budget cleanly.
    let mut src = String::from("type T0 = Int\n");
    for i in 1..=18 {
        src.push_str(&format!(
            "type T{i} = (T{p}, T{p}, T{p}, T{p})\n",
            i = i,
            p = i - 1
        ));
    }
    src.push_str("f: (T18 -> Int) = _ -> 0\nf\n");
    let err = typecheck_with_prelude(Source::source(&src)).unwrap_err();
    assert!(
        err.to_string().contains("complexity limit"),
        "expected type complexity limit error, got: {}",
        err
    );

    // 2. DNF intersection blowup (5 union factors of 20 singletons = 3.2M products)
    // must terminate quickly without OOM via cumulative budget.
    let make_union = |offset: i64| {
        Ty::union(
            (offset..(offset + 20))
                .map(|i| Ty::Singleton(SingletonTy::Int(i)))
                .collect(),
        )
    };
    let factors: Vec<Ty> = (0..5)
        .map(|k| {
            Ty::Tuple(vec![
                make_union(k * 100),
                make_union(k * 100 + 1000),
            ])
        })
        .collect();
    let _ = Ty::intersection(factors);

    // 3. `mut` binding holding a shared HM DAG must clamp levels fast without hanging.
    let dag_ty_src = r#"
pair = x -> (x, x)
f = x -> {
    a = pair x
    b = pair a
    c = pair b
    d = pair c
    e = pair d
    g = pair e
    h = pair g
    i = pair h
    j = pair i
    k = pair j
    l = pair k
    m = pair l
    mut box = m
    box
}
0
"#;
    let out: i64 = Host::sandbox(500_000).eval_str_as(dag_ty_src).unwrap();
    assert_eq!(out, 0);
}

#[test]
fn c4_deep_regex_named_capture_rejected_and_closure_chain_drops_safely() {
    // 1. Deeply nested `$<x>=` captures must fail cleanly with a parse error.
    let deep_rx = "$<a>=".repeat(300) + "x";
    let err = RegexProgram::compile(&deep_rx, Default::default()).unwrap_err();
    assert!(
        err.contains("maximum parser depth"),
        "expected nesting depth error, got: {}",
        err
    );

    // 2. Deep chain of unique closures capturing one another must drop iteratively
    // without blowing a 2 MiB OS thread stack.
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let src = r#"
build = n f -> if n == 0 then f else build (n - 1) (x -> f x)
c = build 8000 (x -> x)
42
"#;
            let out: i64 = Host::sandbox(500_000)
                .with_step_budget(2_000_000)
                .with_memory_budget(32 * 1024 * 1024)
                .eval_str_as(src)
                .unwrap();
            assert_eq!(out, 42);
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn c5_deep_dag_debug_unhandled_condition_host_error_and_io_stay_bounded() {
    // Build a depth-40 DAG in Rust directly (2^40 logical leaves, ~1 KiB heap).
    let mut dag = Data::Integer(1);
    for _ in 0..40 {
        dag = Data::tuple(vec![dag.clone(), dag]);
    }

    // 1. `Debug` must truncate cleanly rather than expanding 2^40 leaves.
    let dbg = format!("{:?}", dag);
    assert!(
        dbg.len() < 128 * 1024 && dbg.contains("..."),
        "Debug output should truncate deep DAG cleanly (len={})",
        dbg.len()
    );

    // 2. `HostError::TypeMismatch` Display must truncate via `format_preview`.
    let mismatch = HostError::TypeMismatch {
        expected: "i64",
        actual: dag.clone(),
    };
    let rendered = mismatch.to_string();
    assert!(
        rendered.len() < 1024,
        "HostError::TypeMismatch must bound preview, got len={}",
        rendered.len()
    );

    // 3. Unhandled condition carrying a depth-40 DAG must format cleanly.
    let cond_src = r#"
type Dag =
    | Leaf Int
    | Node (Dag, Dag)
mk = n -> if n == 0 then Leaf 1 else {
    sub = mk (n - 1)
    Node (sub, sub)
}
raise (Big-Dag (mk 40))
"#;
    let err = Host::sandbox(500_000).eval_str(cond_src).unwrap_err();
    assert!(
        matches!(err, HostError::Runtime(_)),
        "expected runtime unhandled condition, got: {:?}",
        err
    );
    let msg = err.to_string();
    assert!(
        msg.len() < 2048 && msg.contains("Big-Dag"),
        "Unhandled condition error must bound DAG preview, got len={}, msg={}",
        msg.len(),
        msg
    );

    // 4. `kernel::handle_io` must bound `Show` and `Write` instead of OOMing.
    let mut show_eff = kikkoscript::common::effect::Effect::new(
        kikkoscript::common::effect::EffectId(1),
        "Show",
        dag.clone(),
    );
    let mut sink = Vec::new();
    let res = kernel::handle_io(&mut show_eff, &mut sink).unwrap();
    assert!(res.is_err(), "Show on depth-40 DAG must fail bounded limit");

    let mut write_eff = kikkoscript::common::effect::Effect::new(
        kikkoscript::common::effect::EffectId(2),
        "Write",
        dag,
    );
    let res2 = kernel::handle_io(&mut write_eff, &mut sink).unwrap();
    assert!(res2.is_err(), "Write on depth-40 DAG must fail bounded limit");
}

#[test]
fn c6_lexer_unclosed_raku_interpolation_bomb_finishes_fast() {
    let mut bomb = String::new();
    for _ in 0..16 {
        bomb.push_str("QQ( #{ ");
    }
    let err = Host::sandbox(500_000).eval_str(&bomb).unwrap_err();
    assert!(
        matches!(err, HostError::Syntax(_)),
        "expected clean syntax error on unclosed nested QQ interpolation, got: {:?}",
        err
    );
}

#[test]
fn h1_mutually_recursive_closures_inside_map_and_set_do_not_panic() {
    let src = r#"
make-pair = () -> {
    is-even = n -> if n == 0 then True else is-odd (n - 1)
    is-odd  = n -> if n == 0 then False else is-even (n - 1)
    m = map-empty () |> map-assoc "even" is-even |> map-assoc "odd" is-odd
    s = set-empty () |> set-conj is-even |> set-conj is-odd
    (m, set-count s)
}
(m, sc) = make-pair ()
f = match map-get "even" m {
    | Some g -> g
    | None -> (_ -> False)
}
(f 10, f 7, sc)
"#;
    let out: (bool, bool, i64) = Host::sandbox(500_000).eval_str_as(src).unwrap();
    assert_eq!(out, (true, false, 2));
}

#[test]
fn h2_charge_host_value_fails_closed_on_oversized_host_return() {
    let host_fn = |_: Data| -> Result<Data, String> {
        let items: Vec<Data> = (0..2_000).map(Data::Integer).collect();
        Ok(Data::list(items))
    };
    let err = Host::sandbox(500_000)
        .with_memory_budget(4_096)
        .with_raw_fn("make-big", host_fn)
        .eval_str("make-big ()")
        .unwrap_err();
    match err {
        HostError::Runtime(trace) => {
            assert_eq!(trace.kind(), "Resource", "got: {}", trace);
        }
        other => panic!("expected Resource budget error, got: {:?}", other),
    }
}

#[cfg(unix)]
#[test]
fn h4_with_read_root_rejects_fifo_without_blocking() {
    use std::process::Command;
    use std::time::{SystemTime, UNIX_EPOCH};

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("kikkoscript-fifo-test-{}", nanos));
    std::fs::create_dir_all(&dir).unwrap();
    let fifo = dir.join("trap.fifo");

    let mk = Command::new("mkfifo").arg(&fifo).status();
    if let Ok(status) = mk {
        if status.success() {
            let src = r#"
effect Read-File
Read-File "trap.fifo"
"#;
            let res: Result<String, String> = Host::sandbox(500_000)
                .with_read_root(&dir)
                .eval_str_as(src)
                .unwrap();
            let msg = res.unwrap_err();
            assert!(
                msg.contains("not a regular file"),
                "expected non-regular file rejection for FIFO, got: {}",
                msg
            );
        }
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn h5_exec_drains_large_stderr_before_stdout_without_deadlock() {
    // Write 128 KiB to stderr (exceeding typical 64 KiB POSIX pipe buffer) before
    // printing "ok" to stdout. Sequential stdout-then-stderr reading deadlocks;
    // concurrent draining completes promptly.
    let src = r#"
effect Exec-Shell
Exec-Shell "awk 'BEGIN { for (i = 0; i < 4096; i++) print \"01234567890123456789012345678901\" > \"/dev/stderr\" }'; printf ok"
"#;
    let out: String = Host::sandbox(500_000).with_shell().eval_str_as(src).unwrap();
    assert_eq!(out, "ok");
}

#[test]
fn h6_verifier_rejects_not_init_and_compiler_gen_handles_trait_impl() {
    // 1. Crafted Lambda containing Opcode::NotInit must fail verify_detailed and Host::run_closure.
    let mut bad = Lambda::empty();
    bad.emit(Opcode::NotInit);
    let err = bad.verify_detailed().unwrap_err();
    assert!(
        err.contains("NotInit"),
        "expected NotInit rejection, got: {}",
        err
    );
    let host_err = Host::sandbox(500_000)
        .run_closure(Closure::wrap(Arc::new(bad)))
        .unwrap_err();
    match host_err {
        HostError::Runtime(trace) => assert_eq!(trace.kind(), "Bytecode"),
        other => panic!("expected Bytecode error, got: {:?}", other),
    }

    // 2. compiler::gen must route through compile_cst so `trait`/`impl` never panics.
    let trait_src = r#"
trait Showable a = { show: a -> String }
impl Showable Int = { show = _ -> "int" }
show 42
"#;
    let lambda = compiler::gen(Source::source(trait_src)).unwrap();
    let val = Host::new().with_typecheck(false).run_closure(Closure::wrap(lambda)).unwrap();
    assert_eq!(val, Data::string("int"));
}
