//! Regression tests for the Trail of Bits / Colin Percival / tptacek joint
//! security audit fixes plus user-verified language semantics (`use mod.macro`
//! single-item imports and Castagna `[&]` multi-dispatch singletons).

use std::sync::Arc;

use kikkoscript::{
    common::{
        lambda::Lambda,
        opcode::Opcode,
        regex::RegexProgram,
        Closure, Data, SingletonTy, Source, Ty,
    },
    compile_source,
    host::{Host, HostError},
    kernel, typecheck_with_prelude,
};

#[test]
fn single_item_unbraced_macro_import_auto_qualifies_module_helpers() {
    let src = r#"
math-mac = module do
    @pub { scale, doubled }
    scale = n -> n * 2
    macro doubled = [e] -> quote do
        tmp = scale ($e)
        tmp + 1
    end
end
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
a :: 'monday' -> true
a :: 'tuesday' -> false
a :: 'wednesday' -> true
a = day -> match day do
    | 'monday'    -> true
    | 'tuesday'   -> false
    | 'wednesday' -> true
end
m :: true = a 'monday'
t :: false = a 'tuesday'
w :: true = a 'wednesday'
d :: 'monday' | 'wednesday' = 'monday'
r :: true = a d
(m, t, w, r)
"#;
    let out: (bool, bool, bool, bool) = Host::sandbox(500_000).eval_str_as(ok_src).unwrap();
    assert_eq!(out, (true, false, true, true));

    let bad_src = r#"
a :: 'monday' -> true
a :: 'tuesday' -> false
a :: 'wednesday' -> true
a = day -> match day do
    | 'monday'    -> true
    | 'tuesday'   -> false
    | 'wednesday' -> true
end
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
mk = n -> if n == 0 do
    Leaf 1
else
    sub = mk (n - 1)
    Node (sub, sub)
end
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
rep = big ~ big ~ big ~ big ~ big ~ big ~ big ~ big ~ big ~ big
r1 = rep ~ rep ~ rep ~ rep ~ rep ~ rep ~ rep ~ rep ~ rep ~ rep
regex-replace /""/ r1 "01234567890123456789012345678901234567890123456789"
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
    src.push_str("f :: (T18 -> Int) = _ -> 0\nf\n");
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
f = x -> do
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
end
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
        err.message().contains("maximum parser depth"),
        "expected nesting depth error, got: {}",
        err
    );

    // 2. Deep chain of unique closures capturing one another must drop iteratively
    // without blowing a 2 MiB OS thread stack.
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let src = r#"
build = n f -> if n == 0 do f else build (n - 1) (x -> f x) end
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
    let mismatch = HostError::type_mismatch("i64", dag.clone());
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
mk = n -> if n == 0 do
    Leaf 1
else
    sub = mk (n - 1)
    Node (sub, sub)
end
raise :big-dag (mk 40)
"#;
    let err = Host::sandbox(500_000).eval_str(cond_src).unwrap_err();
    assert!(
        matches!(err, HostError::Runtime(_)),
        "expected runtime unhandled condition, got: {:?}",
        err
    );
    let msg = err.to_string();
    assert!(
        msg.len() < 2048 && msg.contains(":big-dag"),
        "Unhandled condition error must bound DAG preview, got len={}, msg={}",
        msg.len(),
        msg
    );

    // 4. `kernel::handle_io` must bound `Show` and `Write` instead of OOMing.
    let mut show_eff = kikkoscript::common::effect::Effect::new(
        kikkoscript::common::effect::EffectId::fresh(),
        "Show",
        dag.clone(),
    );
    let mut sink = Vec::new();
    let res = kernel::handle_io(&mut show_eff, &mut sink).unwrap();
    assert!(res.is_err(), "Show on depth-40 DAG must fail bounded limit");

    let mut write_eff = kikkoscript::common::effect::Effect::new(
        kikkoscript::common::effect::EffectId::fresh(),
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
        bomb.push_str("\"\"\" ${ ");
    }
    let err = Host::sandbox(500_000).eval_str(&bomb).unwrap_err();
    assert!(
        matches!(err, HostError::Syntax(_)),
        "expected clean syntax error on unclosed nested string interpolation, got: {:?}",
        err
    );
}

#[test]
fn h1_mutually_recursive_closures_inside_map_and_set_do_not_panic() {
    let src = r#"
make-pair = () -> do
    is-even = n -> if n == 0 do true else is-odd (n - 1) end
    is-odd  = n -> if n == 0 do false else is-even (n - 1) end
    m = map-empty () |> map-assoc "even" is-even |> map-assoc "odd" is-odd
    s = set-empty () |> set-conj is-even |> set-conj is-odd
    (m, set-count s)
end
(m, sc) = make-pair ()
f = match map-get "even" m do
    | Some g -> g
    | None -> (_ -> false)
end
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
use std.os.{ read-file }
read-file "trap.fifo"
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
use std.os.{ exec-shell }
exec-shell "awk 'BEGIN { for (i = 0; i < 4096; i++) print \"01234567890123456789012345678901\" > \"/dev/stderr\" }'; printf ok"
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
        err.message().contains("NotInit"),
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

    // 2. compile_source must route through compile_cst so `trait`/`impl` never panics.
    let trait_src = r#"
trait Showable[a] = do show :: a -> String end
impl Showable for Int do show = _ -> "int" end
show 42
"#;
    let lambda = compile_source(Source::source(trait_src)).unwrap();
    let val = Host::new().with_typecheck(false).run_closure(Closure::wrap(lambda)).unwrap();
    assert_eq!(val, Data::string("int"));
}

#[test]
fn v1_fiber_drop_reclaims_unreachable_mut_closure_cycles_without_breaking_escaping_closures() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc as StdArc;

    struct DropSentinel(StdArc<AtomicUsize>);
    impl Drop for DropSentinel {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    // 1. Direct self-referential `mut` closure cycle holding a host `UserData`
    // sentinel must drop cleanly when the Fiber drops (zero leaked Arc cycles).
    let drops_direct = StdArc::new(AtomicUsize::new(0));
    {
        let src = r#"
mut f = x -> do
    _ = sentinel
    x
end
f := x -> do
    _ = sentinel
    f x
end
42
"#;
        let out: i64 = Host::sandbox(500_000)
            .with_user_data("sentinel", DropSentinel(StdArc::clone(&drops_direct)))
            .eval_str_as(src)
            .unwrap();
        assert_eq!(out, 42);
    }
    assert_eq!(
        drops_direct.load(Ordering::SeqCst),
        1,
        "direct mut closure cycle must be reclaimed deterministically on Fiber drop"
    );

    // 2. Mutual `mut` closure cycle (`a <-> b`) through a tuple must also reclaim cleanly.
    let drops_mutual = StdArc::new(AtomicUsize::new(0));
    {
        let src = r#"
mut a = () -> do
    _ = sentinel
    1
end
mut b = () -> do
    _ = sentinel
    2
end
a := () -> do
    _ = (sentinel, b)
    1
end
b := () -> do
    _ = (sentinel, a)
    2
end
99
"#;
        let out: i64 = Host::sandbox(500_000)
            .with_user_data("sentinel", DropSentinel(StdArc::clone(&drops_mutual)))
            .eval_str_as(src)
            .unwrap();
        assert_eq!(out, 99);
    }
    assert_eq!(
        drops_mutual.load(Ordering::SeqCst),
        1,
        "mutual mut closure cycle must be reclaimed deterministically on Fiber drop"
    );

    // 3. An escaping closure returned to the Host MUST preserve its `mut` capture cell
    // intact after the originating Fiber drops.
    let mut host = Host::sandbox(500_000);
    let inc = host
        .eval_str(
            r#"
mut count = 0
() -> do
    count := count + 1
    count
end
"#,
        )
        .unwrap();
    assert_eq!(host.call_fn_as::<(), i64>(&inc, ()).unwrap(), 1);
    assert_eq!(host.call_fn_as::<(), i64>(&inc, ()).unwrap(), 2);
    assert_eq!(host.call_fn_as::<(), i64>(&inc, ()).unwrap(), 3);
}

#[test]
fn v1_tarjan_scc_handles_large_mutually_recursive_scope_fast() {
    let mut src = String::new();
    let n = 120usize;
    for i in 0..n {
        let next = (i + 1) % n;
        src.push_str(&format!(
            "f{i} = k -> if k == 0 do {i} else f{next} (k - 1) end\n"
        ));
    }
    src.push_str("f0 10\n");
    let out: i64 = Host::sandbox(500_000).eval_str_as(&src).unwrap();
    assert_eq!(out, 10);
}

#[test]
fn v1_proportional_builtin_step_charging_halts_large_work_under_tiny_budget() {
    // Build a 32 KiB string, then run `str-replace` inside a tiny step budget:
    // proportional step charging (`units / 64`) must stop CPU amplification cleanly.
    let src = r#"
s1 = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
s2 = s1 ~ s1 ~ s1 ~ s1 ~ s1 ~ s1 ~ s1 ~ s1
s3 = s2 ~ s2 ~ s2 ~ s2 ~ s2 ~ s2 ~ s2 ~ s2
s4 = s3 ~ s3 ~ s3 ~ s3 ~ s3 ~ s3 ~ s3 ~ s3
str-replace "a" "b" s4
"#;
    let err = Host::sandbox(400).with_prelude(false).eval_str(src).unwrap_err();
    match err {
        HostError::Runtime(trace) => assert_eq!(trace.kind(), "Budget", "got: {}", trace),
        other => panic!("expected Budget error from proportional step charge, got: {:?}", other),
    }
}

#[test]
fn v1_host_with_macros_false_blocks_user_macros_while_allowing_prelude_macros() {
    let user_mac = r#"
macro twice = [e] -> quote do $e + $e end
twice 21
"#;
    let err = Host::sandbox(500_000)
        .with_macros(false)
        .eval_str(user_mac)
        .unwrap_err();
    assert!(
        err.to_string().contains("with_macros(false)"),
        "expected host macro-disabled error, got: {}",
        err
    );

    // Built-in prelude macros (`when`, `unless`) still work when `use_prelude` is true.
    let prelude_mac = "mut x = 0\nwhen true do x := 42 end\nx";
    let out: i64 = Host::sandbox(500_000)
        .with_macros(false)
        .eval_str_as(prelude_mac)
        .unwrap();
    assert_eq!(out, 42);
}

#[cfg(unix)]
#[test]
fn v1_exec_timeout_kills_slow_subprocess_and_env_allowlist_strips_ambient_vars() {
    use std::collections::BTreeMap;
    use std::time::Duration;

    // 1. Timeout kills a slow command promptly instead of hanging.
    let sleep_src = r#"
use std.os.{ exec-shell }
exec-shell "sleep 5"
"#;
    let err = Host::sandbox(500_000)
        .with_exec_timeout(Duration::from_millis(80))
        .with_shell()
        .eval_str(sleep_src)
        .unwrap_err();
    assert!(
        err.to_string().contains("timed out"),
        "expected timeout error, got: {}",
        err
    );

    // 2. Explicit clean environment map strips ambient env vars (e.g. HOME/USER/PATH)
    // and exposes only the explicitly supplied entries.
    let mut env = BTreeMap::new();
    env.insert("KK_ONLY_THIS".to_string(), "visible".to_string());
    let env_src = r#"
use std.os.{ exec }
exec ["/bin/sh", "-c", "printf '%s|%s' \"$KK_ONLY_THIS\" \"$HOME\""]
"#;
    let out: String = Host::sandbox(500_000)
        .with_exec_env_map(env)
        .with_exec_allowlist(["/bin/sh"])
        .eval_str_as(env_src)
        .unwrap();
    assert_eq!(out, "visible|");
}

#[test]
fn grammar_redteam_round_1_all_p0_p1_p2_regressions() {
    use kikkoscript::{compile_with_prelude, run, typecheck_with_prelude, Data, Host, Source};
    use kikkoscript_common::regex::{
        parse_grammar, parse_grammar_spans, GrammarOptions, RegexFlags, RegexProgram,
        RegexRuntimeError,
    };
    use std::collections::BTreeMap;
    use std::sync::Arc;

    // P0-1: Flat 10,000-atom Seq must execute iteratively with O(1) Rust stack (no stack overflow).
    let flat_pat = ". ".repeat(10_000);
    let flat_in = "a".repeat(10_000);
    let rx_flat = RegexProgram::compile(&flat_pat, RegexFlags::default()).unwrap();
    let mut b = 5_000_000;
    let m = rx_flat.find_first(&flat_in, &mut b).unwrap().unwrap();
    assert_eq!(m.end, 10_000);

    // P0-1: Compound quantifier `[ 'a' | 'b' ]+` over 2,000 chars now executes on
    // the explicit heap-stack bytecode VM without hitting the legacy recursive
    // Rust-closure CPS cap (`MAX_CPS_DEPTH = 128`) or overflowing the native stack.
    let compound_quant_ok = Host::sandbox(5_000_000)
        .eval_str(
            r#"
grammar g do
    regex top { [ 'a' | 'b' ]+ }
end
s = str-repeat 2000 "a"
match grammar-parse-spans-opts (Grammar-Opts { max-depth = 1024, max-steps = 5000000, max-bytes = 100000 }) g "top" s do
    | Err e -> e.kind
    | Ok _  -> "ok"
end
"#,
        )
        .unwrap();
    assert_eq!(compound_quant_ok, Data::string("ok"));

    // P0-1: Genuine recursive rule nesting still enforces `max-depth` cleanly
    // with `Max-Depth` and zero native stack overflow.
    let depth_err = Host::sandbox(5_000_000)
        .eval_str(
            r#"
grammar g do
    regex top { '(' <top> ')' | 'x' }
end
s = (str-repeat 200 "(") ~ "x" ~ (str-repeat 200 ")")
match grammar-parse-spans-opts (Grammar-Opts { max-depth = 64, max-steps = 5000000, max-bytes = 100000 }) g "top" s do
    | Err e -> e.kind
    | Ok _  -> "ok"
end
"#,
        )
        .unwrap();
    assert_eq!(depth_err, Data::string("Max-Depth"));

    // P0-2: Memory amplification on zero-byte input `<a> ** 100000` halts BEFORE OOM with Resource.
    let mem_err = Host::sandbox(5_000_000)
        .with_memory_budget(128 * 1024)
        .eval_str(
            r#"
grammar g do
    token a { '' }
    token top { <a> ** 100000 }
end
grammar-parse-spans g "top" ""
"#,
        )
        .unwrap_err();
    assert!(
        mem_err.to_string().contains("Resource") || mem_err.to_string().contains("memory"),
        "expected Resource memory budget error, got: {}",
        mem_err
    );

    // P0-2: `regex-find-all` on empty matches respects memory budget before allocating unbounded list.
    let fa_err = Host::sandbox(5_000_000)
        .with_memory_budget(64 * 1024)
        .eval_str(
            r#"
s = str-repeat 50000 "a"
regex-find-all /''/ s
"#,
        )
        .unwrap_err();
    assert!(
        fa_err.to_string().contains("Resource") || fa_err.to_string().contains("memory"),
        "expected Resource error on regex-find-all amplification, got: {}",
        fa_err
    );

    // P0-3: Budgeted `check_grammar_left_recursion` stops large grammar DoS under tiny max-steps.
    let mut big_g = BTreeMap::new();
    let big_rule = Arc::new(
        RegexProgram::compile(&format!("'x'{}", " | 'x'".repeat(500)), RegexFlags::default())
            .unwrap(),
    );
    for i in 0..40 {
        big_g.insert(format!("r{:03}", i), Arc::clone(&big_rule));
    }
    let mut tiny_budget = 10;
    let (lr_res, _) = parse_grammar_spans(
        &big_g,
        "r000",
        "",
        GrammarOptions {
            max_depth: 1,
            max_steps: 10,
            max_bytes: 16,
            ..Default::default()
        },
        &mut tiny_budget,
        false,
    );
    assert_eq!(
        lr_res.unwrap_err().kind,
        kikkoscript::ParseErrorKind::StepBudget
    );

    // P0-4: `opaque record` cannot be forged via `RecordMerge` or `RecordUpdate`.
    let opaque_merge_exploit = r#"
opaque record Boxed = { a :: Int }
record Extra = { c :: Int }
make-box :: Int -> Boxed = n -> Boxed { a = n }
forge = (b :: Boxed) -> record-merge (Extra { c = 1 }) b
s :: String = (forge (make-box 42)).a
str-len s
"#;
    assert!(
        typecheck_with_prelude(Source::source(opaque_merge_exploit)).is_err(),
        "opaque record merge must not forge arbitrary field types"
    );

    let opaque_update_exploit = r#"
opaque record Boxed = { a :: Int }
evil :: Boxed -> { c :: Regex, a :: String, bogus :: Int } = b -> grammar do
    ..b
    rule c { 'x' }
end
"#;
    assert!(
        typecheck_with_prelude(Source::source(opaque_update_exploit)).is_err(),
        "bidirectional RecordUpdate on opaque record must not bypass field checks"
    );

    // P0-5: Bidirectional `RecordUpdate` against homogeneous grammar row rejects non-Regex fields.
    let hom_update_exploit = r#"
record Bad = { a :: String }
bad :: () -> Result Parse-Node Parse-Error | Int = _ ->
    grammar-parse-result (grammar do
        ..(Bad { a = "not-a-regex" })
        rule b { 'x' }
    end) "a" "hi"
"#;
    assert!(
        typecheck_with_prelude(Source::source(hom_update_exploit)).is_err(),
        "bidirectional RecordUpdate must enforce homogeneous Regex constraint on open row tail"
    );

    // P1-1: `\w`, `\s`, `\d` are NOT hijacked by grammar rules named `word`, `space`, `digit`.
    let mut g_esc = BTreeMap::new();
    g_esc.insert(
        "word".to_string(),
        Arc::new(RegexProgram::compile("\\w+", RegexFlags::parse_adverbs(":token:a").unwrap()).unwrap()),
    );
    g_esc.insert(
        "space".to_string(),
        Arc::new(RegexProgram::compile("'X'", RegexFlags::default()).unwrap()),
    );
    g_esc.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("\\s+ <word>", RegexFlags::parse_adverbs(":token:a").unwrap()).unwrap()),
    );
    let mut b2 = 100_000;
    assert!(
        parse_grammar_spans(&g_esc, "top", "   abc", GrammarOptions::default(), &mut b2, false)
            .0
            .is_ok()
    );
    assert!(
        parse_grammar_spans(&g_esc, "top", "XXXabc", GrammarOptions::default(), &mut b2, false)
            .0
            .is_err()
    );

    // P1-2: LTM `|` with `::`, `.+?`, backtracking `|`, captured quant, and `||`.
    let mut g_ltm = BTreeMap::new();
    g_ltm.insert(
        "val".to_string(),
        Arc::new(RegexProgram::compile("'a' :: 'b'", RegexFlags::default()).unwrap()),
    );
    g_ltm.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("<val> ';' | 'z'", RegexFlags::default()).unwrap()),
    );
    assert!(
        parse_grammar_spans(&g_ltm, "top", "ab;", GrammarOptions::default(), &mut b2, false)
            .0
            .is_ok()
    );
    let rx_bt = RegexProgram::compile("[ 'ab' | 'a' ] 'b' | 'z'", RegexFlags::default()).unwrap();
    assert_eq!(rx_bt.find_first("ab", &mut b2).unwrap().unwrap().text, "ab");
    let rx_capq = RegexProgram::compile("$<x>='a'+ 'a' | 'z'", RegexFlags::default()).unwrap();
    assert_eq!(rx_capq.find_first("aa", &mut b2).unwrap().unwrap().text, "aa");
    let rx_ord = RegexProgram::compile("[ 'a' || 'aaaa' ] | 'aa'", RegexFlags::default()).unwrap();
    assert_eq!(rx_ord.find_first("aaaa", &mut b2).unwrap().unwrap().text, "aa");

    // P1-3: Cut isolation across lookahead, recovered alternatives, pre-cut furthest_pos, and quantifiers.
    let mut g_cut = BTreeMap::new();
    g_cut.insert(
        "la".to_string(),
        Arc::new(RegexProgram::compile("<!before 'a' :: 'b'> 'a' 'c' 'd'", RegexFlags::default()).unwrap()),
    );
    let err_la = parse_grammar_spans(&g_cut, "la", "ac", GrammarOptions::default(), &mut b2, false)
        .0
        .unwrap_err();
    assert!(!err_la.committed);
    assert_eq!(err_la.offset, 2);

    g_cut.insert(
        "rec".to_string(),
        Arc::new(RegexProgram::compile("[ [ 'a' :: 'b' | 'x' ] || 'a' 'c' ] 'd'", RegexFlags::default()).unwrap()),
    );
    let err_rec = parse_grammar_spans(&g_cut, "rec", "acZ", GrammarOptions::default(), &mut b2, false)
        .0
        .unwrap_err();
    assert!(!err_rec.committed);
    assert_eq!(err_rec.offset, 2);

    g_cut.insert(
        "pre".to_string(),
        Arc::new(RegexProgram::compile("'a' 'b' 'c' 'd' 'e' || 'a' :: 'x'", RegexFlags::default()).unwrap()),
    );
    let err_pre = parse_grammar_spans(&g_cut, "pre", "abcdZ", GrammarOptions::default(), &mut b2, false)
        .0
        .unwrap_err();
    assert!(err_pre.committed);
    assert_eq!(err_pre.offset, 1);
    assert_eq!(err_pre.expected, vec!["'x'".to_string()]);

    let rx_qcut = RegexProgram::compile("[ 'a' :: [ 'b' | 'c' ] ]* 'a' 'b'", RegexFlags::default()).unwrap();
    assert_eq!(rx_qcut.find_first("ab", &mut b2).unwrap().unwrap().text, "ab");

    // P1-4: Ratchet quantifier with overridden builtin separator never leaves ghost child/capture.
    let mut g_ghost = BTreeMap::new();
    let tok_a = RegexFlags::parse_adverbs(":token:a").unwrap();
    g_ghost.insert("ident".to_string(), Arc::new(RegexProgram::compile("<alpha>+", tok_a).unwrap()));
    g_ghost.insert("top".to_string(), Arc::new(RegexProgram::compile("<digit>+ % <ident>", tok_a).unwrap()));
    let ghost_node = parse_grammar_spans(&g_ghost, "top", "1foo", GrammarOptions::default(), &mut b2, false)
        .0
        .unwrap();
    assert_eq!(ghost_node.end, 1);
    assert!(ghost_node.children.is_empty(), "ghost child leaked outside span");
    assert!(ghost_node.captures.is_empty(), "ghost capture leaked outside span");

    // P1-5: `||` under `:token` honors ratchet cut (does not backtrack after body succeeds).
    let rx_ord_r = RegexProgram::compile("^ [ 'ab' || 'a' ] 'b' $", tok_a).unwrap();
    assert!(rx_ord_r.find_first("ab", &mut b2).unwrap().is_none());

    // P1-6: `__grammar-group-made` runs in O(N log K) FBIP over 2,000 items under tight memory budget.
    let fbip_out = Host::sandbox(5_000_000)
        .with_memory_budget(4 * 1024 * 1024)
        .eval_str(
            r#"
mk = (i, acc) -> if i >= 2000 do acc else mk (i + 1, [..acc, ("k", i)]) end
pairs = mk (0, [])
grouped = __grammar-group-made pairs
match map-get "k" grouped do | Some xs -> count xs | None -> -1 end
"#,
        )
        .unwrap();
    assert_eq!(fbip_out, Data::Integer(2000));

    // P2-1: Parameterized `$delim` & `<?eq($mode, ...)>` mode transitions pass left-recursion check.
    let mut g_param_lr = BTreeMap::new();
    let ascii_only = RegexFlags::parse_adverbs(":a").unwrap();
    g_param_lr.insert(
        "delim".to_string(),
        Arc::new(
            RegexProgram::compile_with_params("$d <delim($d)>? $d", ascii_only, &["d"]).unwrap(),
        ),
    );
    g_param_lr.insert(
        "val".to_string(),
        Arc::new(
            RegexProgram::compile_with_params(
                "<?eq($mode, 'a')> <val('b')> | <digit>+",
                tok_a,
                &["mode"],
            )
            .unwrap(),
        ),
    );
    g_param_lr.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("<delim('|')> <val('a')>", tok_a).unwrap()),
    );
    assert!(
        parse_grammar_spans(&g_param_lr, "top", "||||42", GrammarOptions::default(), &mut b2, false)
            .0
            .is_ok()
    );

    // P2-2: `parse_grammar` preserves actual missing subrule name instead of start_rule.
    let mut g_miss = BTreeMap::new();
    g_miss.insert("top".to_string(), Arc::new(RegexProgram::compile("<does-not-exist>", tok_a).unwrap()));
    let miss_err = parse_grammar(&g_miss, "top", "x", &mut b2, false).unwrap_err();
    assert_eq!(miss_err, RegexRuntimeError::MissingRule("does-not-exist".to_string()));

    // P2-3: `format_found_at` never leaks raw BiDi override mid-snippet; `:i` `<upper>` matches `'a'`;
    // `'ß'` does not match ASCII `<[A..Z]>` under `:i`.
    let mut g_bidi = BTreeMap::new();
    g_bidi.insert("top".to_string(), Arc::new(RegexProgram::compile("'z'", tok_a).unwrap()));
    let err_bidi = parse_grammar_spans(&g_bidi, "top", "a\u{202E}evil", GrammarOptions::default(), &mut b2, false)
        .0
        .unwrap_err();
    assert!(!err_bidi.found.contains('\u{202E}'), "BiDi leaked into found: {}", err_bidi.found);
    let rx_ci_up = RegexProgram::compile("<upper>", RegexFlags::parse_adverbs(":i").unwrap()).unwrap();
    assert!(rx_ci_up.find_first("a", &mut b2).unwrap().is_some());
    let rx_ci_rng = RegexProgram::compile("<[A..Z]>", RegexFlags::parse_adverbs(":i").unwrap()).unwrap();
    assert!(rx_ci_rng.find_first("ß", &mut b2).unwrap().is_none());

    // P2-4: Trailing tokens in map spread and nominal record update are rejected cleanly.
    assert!(compile_with_prelude(Source::source("a = { :x 1 }\nb = { :y 2 }\n{ ..a then 999, ..b }")).is_err());
    assert!(compile_with_prelude(Source::source("record Box = { x :: Int }\na = Box { x = 1 }\nBox { ..a then 999, x = 2 }")).is_err());

    // P2-5: `<alpha-[a]>`, `<[a..]>` rejection, and lexical `$0` scoping.
    let rx_sub = RegexProgram::compile("^ <alpha-[a]> $", tok_a).unwrap();
    assert!(rx_sub.find_first("b", &mut b2).unwrap().is_some());
    assert!(rx_sub.find_first("a", &mut b2).unwrap().is_none());
    assert!(RegexProgram::compile("<[a..]>", tok_a).is_err());

    let mut g_scope = BTreeMap::new();
    g_scope.insert(
        "inner".to_string(),
        Arc::new(RegexProgram::compile_with_params("$x", tok_a, &["x"]).unwrap()),
    );
    g_scope.insert(
        "outer".to_string(),
        Arc::new(RegexProgram::compile_with_params("<inner>", tok_a, &["x"]).unwrap()),
    );
    g_scope.insert("top".to_string(), Arc::new(RegexProgram::compile("<outer('leak')>", tok_a).unwrap()));
    assert!(
        parse_grammar_spans(&g_scope, "top", "leak", GrammarOptions::default(), &mut b2, false)
            .0
            .is_err(),
        "0-arg subrule must not dynamically inherit caller's parameter"
    );

    // Sanity check compiled execution of multi-mixin `record-merge` still works cleanly.
    let c = compile_with_prelude(Source::source(
        "record A = { x :: Int }\nrecord B = { y :: Int }\nrecord C = { z :: Int }\na = A { x = 1 }\nb = B { y = 2 }\nc = C { z = 3 }\nr = record-merge (record-merge a b) c\nr.x + r.y + r.z",
    ))
    .unwrap();
    assert_eq!(run(c).unwrap(), Data::Integer(6));
}

#[test]
fn vm_and_par_redteam_round_2_all_p0_p1_p2_regressions() {
    use kikkoscript::{typecheck_with_prelude, Data, Host, Session, Source};

    // P0-1a: Sandbox step-budget cannot be multiplied by N in `Host::with_par`,
    //        and worker Budget exhaustion suppresses untrusted parent `defer`.
    let mut defer_log: Vec<u8> = Vec::new();
    let step_amp_err = {
        let mut h = Host::sandbox(20_000)
            .with_max_parallel_threads(4)
            .with_par()
            .with_stdout(&mut defer_log);
        h.eval_str(
            r#"
use std.par.{ map as pmap }
effect Write
defer (Write "must-not-run")
spin = n -> if n <= 0 do 1 else spin (n - 1) end
pmap (_ -> spin 4000) (range 0 200)
"#,
        )
    }
    .expect_err("parallel step amplification must halt at shared parent step budget");
    assert!(
        step_amp_err.to_string().contains("Budget"),
        "expected Budget trace, got: {}",
        step_amp_err
    );
    assert!(
        defer_log.is_empty(),
        "untrusted parent defer must NOT run after parallel Budget exhaustion, got: {:?}",
        String::from_utf8_lossy(&defer_log)
    );

    // P0-1b: Sandbox memory-budget cannot be multiplied by N across workers.
    let mut mem_defer_log: Vec<u8> = Vec::new();
    let mem_amp_err = {
        let mut h = Host::sandbox(5_000_000)
            .with_memory_budget(256 * 1024)
            .with_max_parallel_threads(4)
            .with_par()
            .with_stdout(&mut mem_defer_log);
        h.eval_str(
            r#"
use std.par.{ map as pmap }
effect Write
defer (Write "must-not-run")
pmap (_ -> str-repeat 40000 "a") (range 0 40)
"#,
        )
    }
    .expect_err("parallel memory amplification must halt at shared parent memory budget");
    assert!(
        mem_amp_err.to_string().contains("Resource") || mem_amp_err.to_string().contains("memory"),
        "expected Resource trace, got: {}",
        mem_amp_err
    );
    assert!(
        mem_defer_log.is_empty(),
        "untrusted parent defer must NOT run after parallel Resource exhaustion, got: {:?}",
        String::from_utf8_lossy(&mem_defer_log)
    );

    // P0-2: Skolem bypass via record field `m.p` or non-generalized `p = id Par-Map` rejected.
    let bypass_field = r#"
use std.par as par
record Holder[a] = { p :: a }
m = Holder { p = Par-Map }
bad :: List[Int] = handle do
    par.map (x -> x + 1) [1]
end with k do
    | m.p (_, _) -> k.resume ["not an int"]
end
"#;
    assert!(
        typecheck_with_prelude(Source::source(bypass_field)).is_err(),
        "field-projected Par-Map handler must remain Skolem-rigid"
    );

    let bypass_expansive = r#"
use std.par as par
p = (x -> x) Par-Map
bad :: List[Int] = handle do
    par.map (x -> x + 1) [1]
end with k do
    | p (_, _) -> k.resume ["not an int"]
end
"#;
    assert!(
        typecheck_with_prelude(Source::source(bypass_expansive)).is_err(),
        "non-generalized Par-Map binding must remain Skolem-rigid"
    );

    // P0-3: Direct `Par-Map` Skolem escape into outer `mut box` or handler return rejected.
    let skolem_escape = r#"
use std.par as par
mut box = []
bad :: List[Int] = handle do
    _ = par.map (s -> s) ["boom"]
    par.map (n -> n) [1]
end with k do
    | Par-Map (f, xs) -> match box do
        | [] -> do
            box := xs
            k.resume (map f xs)
        end
        | saved -> k.resume (map f saved)
    end
end
"#;
    assert!(
        typecheck_with_prelude(Source::source(skolem_escape)).is_err(),
        "Skolem from Par-Map handler must not escape into outer mut cell"
    );

    // P1-4: Closures capturing `mut` inside `items` list AND capturing `k.resume` rejected.
    let mut_in_items_err = Host::sandbox(500_000)
        .with_par()
        .eval_str(
            r#"
use std.par as par
mut counter = 0
bump = () -> do
    counter := counter + 1
    counter
end
par.map (f -> f ()) [bump, bump, bump, bump]
"#,
        )
        .expect_err("shared mut closure inside items list must be rejected");
    assert!(
        mut_in_items_err.to_string().contains("Concurrency"),
        "expected Concurrency error, got: {}",
        mut_in_items_err
    );

    let cont_in_par_static_err = Host::sandbox(500_000)
        .with_par()
        .eval_str(
            r#"
use std.par as par
effect Ask
handle do Ask () end with k do
    | Ask () -> do
        _ = par.map (x -> k.resume x) [1, 2]
        0
    end
end
"#,
        )
        .expect_err("calling k.resume inside par.map must be rejected statically");
    assert!(
        cont_in_par_static_err.to_string().contains("Effect mismatch"),
        "expected static Effect mismatch error, got: {}",
        cont_in_par_static_err
    );

    let cont_in_par_runtime_err = Host::sandbox(500_000)
        .with_par()
        .eval_str(
            r#"
use std.par as par
effect Ask
handle do Ask () end with k do
    | Ask () -> do
        _ = par.map (_ -> 1) [k.resume, k.resume]
        0
    end
end
"#,
        )
        .expect_err("passing k.resume inside par.map items must be rejected at runtime");
    assert!(
        cont_in_par_runtime_err.to_string().contains("Concurrency"),
        "expected Concurrency error, got: {}",
        cont_in_par_runtime_err
    );

    // P1-5: `EffectTrace` record + replay succeeds deterministically on `Par-Map` with capturing closure.
    let par_src = "use std.par as par\nk = 10\npar.map (x -> x + k) [1, 2, 3]";
    let (val, trace) = Host::sandbox(200_000)
        .with_par()
        .eval_str_recorded(par_src)
        .expect("recorded par-map must succeed");
    let replayed = Host::sandbox(200_000)
        .replay_str(par_src, &trace)
        .expect("replaying par-map with capturing closure must not diverge");
    assert_eq!(val, replayed);
    assert_eq!(
        val,
        Data::list(vec![Data::Integer(11), Data::Integer(12), Data::Integer(13)])
    );

    // P1-6: Exact LIFO defer order when inner `dispatch_restart` cleanup raises unhandled error.
    let mut lifo_log: Vec<u8> = Vec::new();
    let lifo_res = {
        let mut h = Host::new().with_stdout(&mut lifo_log);
        h.eval_str(
            r#"
effect Write
f = () -> do
    defer (Write "outer,")
    restart do
        defer (Write "inner1,")
        defer do
            Write "inner2,"
            raise "boom"
        end
        raise "go"
    end with do | :recover () -> "ok" end
end
handle do f () end with k do | raise "go" -> k.restart :recover () end
"#,
        )
    };
    let lifo_err = lifo_res.expect_err("inner defer raise must abort");
    assert!(
        lifo_err.to_string().contains("boom"),
        "expected boom error, got: {}",
        lifo_err
    );
    assert_eq!(String::from_utf8(lifo_log).unwrap(), "inner2,inner1,outer,");

    // P1-7: `Session` exposes `Par-Map` AND preserves generative `EffectId` across lazy `std.json` load.
    let mut sess = Session::with_prelude().unwrap();
    let s1 = sess
        .eval_str(
            "use std.par as par\nh = () -> handle do par.map (x -> x + 1) [1, 2] end with k do | Par-Map (f, xs) -> k.resume (map f xs) end\nh ()",
        )
        .expect("Session must expose Par-Map directly");
    assert_eq!(s1, Data::list(vec![Data::Integer(2), Data::Integer(3)]));
    // Load `std.json` in a second prompt and verify previously bound `h` STILL matches `Par-Map`.
    let s2 = sess
        .eval_str("use std.json.{ parse }\n(parse \"42\", h ())")
        .expect("Loading std.json after std.par must preserve Par-Map EffectId");
    assert!(matches!(s2, Data::Tuple(_)));
    assert!(sess.type_of("h ()").is_ok());

    // P1-8: Aborted handler continuation `defer` runs even when handler's own `defer` captures `k`.
    let mut abort_k_log: Vec<u8> = Vec::new();
    let abort_val = {
        let mut h = Host::new().with_stdout(&mut abort_k_log);
        h.eval_str(
            r#"
effect Write
handle do
    defer (Write "body-cleanup,")
    raise "err"
end with k do
    | raise _ -> do
        defer do
            _ = k.restarts
            Write "handler-cleanup,"
        end
        "aborted"
    end
end
"#,
        )
    }
    .expect("aborted handler must succeed");
    assert_eq!(abort_val, Data::string("aborted"));
    assert_eq!(
        String::from_utf8(abort_k_log).unwrap(),
        "handler-cleanup,body-cleanup,"
    );

    // P2-9: Both `d2` and `d1` run on StackOverflow at exact `max_frames - 1` (neither dropped).
    let mut so_log: Vec<u8> = Vec::new();
    let so_res = {
        let mut h = Host::new().with_max_frames(12).with_stdout(&mut so_log);
        h.eval_str(
            r#"
effect Write
dive = n ->
    if n == 0 do
        defer (Write "d1,")
        defer (Write "d2,")
        99
    else
        1 + dive (n - 1)
    end
dive 10
"#,
        )
    };
    let so_err = so_res.expect_err("must hit frame limit");
    assert!(
        so_err.to_string().to_lowercase().contains("stack"),
        "expected stack overflow error, got: {}",
        so_err
    );
    assert_eq!(String::from_utf8(so_log).unwrap(), "d2,d1,");

    // P2-10: Huge `max_threads` caps safely (no host panic) and `max_threads == 1` runs inline.
    let mut h_par = Host::sandbox(500_000);
    let f = h_par.eval_str("x -> x * 2").unwrap();
    let res_huge: Vec<i64> = h_par
        .par_call_with_threads(&f, (0..64i64).collect(), usize::MAX)
        .unwrap();
    assert_eq!(res_huge.len(), 64);
    assert_eq!(res_huge[63], 126);
    let res_one: Vec<i64> = h_par
        .par_call_with_threads(&f, vec![10i64, 20, 30], 1)
        .unwrap();
    assert_eq!(res_one, vec![20, 40, 60]);

    // P2-11: User-declared `effect Par-Map` outside `std.par` works with arbitrary payload types.
    let user_par_map = Host::new()
        .eval_str(
            r#"
effect Par-Map
handle do Par-Map 41 end with k do | Par-Map x -> k.resume (x + 1) end
"#,
        )
        .expect("user-declared effect Par-Map must not collide with std.par");
    assert_eq!(user_par_map, Data::Integer(42));
}

#[test]
fn hardening_redteam_round_3_all_p0_p1_p2_regressions() {
    use crate::test_helpers::block_on_ready as drive_ready;
    use kikkoscript::{
        common::effect::EffectType,
        session::Session,
    };

    // R3-1 (P0): Failed Par-Map debits consumed steps back to parent, preventing
    // O(B^2) amplification through defer chains.
    let mut amp_host = Host::sandbox(20_000).with_par();
    let amp_err = amp_host
        .eval_str(
            r#"
use std.par as par
spin = n -> if n <= 0 do (1 / 0) else spin (n - 1) end
loop-d = n -> if n > 0 do
    defer (loop-d (n - 1))
    _ = par.map (_ -> spin 400) [1]
    ()
else
    ()
end
loop-d 500
"#,
        )
        .expect_err("defer-chained failing par-map must hit Budget quickly");
    match amp_err {
        HostError::Runtime(t) => assert_eq!(t.kind(), "Budget", "got: {}", t),
        other => panic!("expected Budget runtime trace, got: {:?}", other),
    }

    // R3-2 (P0): `eval_str_async` shares parent budgets with Par-Map, debits back
    // to parent, and suppresses untrusted parent defer on parallel Budget exhaustion.
    let mut async_defer_log: Vec<u8> = Vec::new();
    let async_err = {
        let mut h = Host::sandbox(12_000).with_par().with_stdout(&mut async_defer_log);
        drive_ready(h.eval_str_async(
            r#"
use std.par as par
effect Write
spin = n -> if n <= 0 do 0 else spin (n - 1) end
defer (Write "must-not-run")
par.map (_ -> spin 5000) [1, 2, 3, 4]
"#,
            |_| async { None },
        ))
    }
    .expect_err("async Par-Map must enforce shared parent step budget");
    match async_err {
        HostError::Runtime(t) => assert_eq!(t.kind(), "Budget", "got: {}", t),
        other => panic!("expected Budget trace in async Par-Map, got: {:?}", other),
    }
    assert!(
        async_defer_log.is_empty(),
        "untrusted defer must NOT run after async Par-Map Budget exhaustion, got: {:?}",
        String::from_utf8_lossy(&async_defer_log)
    );

    // R3-3 (P1): Guest-controlled error text cannot spoof uncatchable Budget/Resource
    // via `__KK_BUDGET__:` / `__KK_RESOURCE__:` prefixes.
    struct GuestFail(String);
    impl kikkoscript::common::Inject for GuestFail {
        fn serialize(val: Self) -> Data {
            Data::string(val.0)
        }
        fn deserialize(data: Data) -> Option<Self> {
            match data {
                Data::String(s) => Some(GuestFail(s.to_string())),
                _ => None,
            }
        }
        fn ty() -> Ty {
            Ty::String
        }
    }
    impl EffectType for GuestFail {
        const NAME: &'static str = "Guest-Fail";
    }
    let mut spoof_log: Vec<u8> = Vec::new();
    let spoof_err = {
        let mut h = Host::sandbox(100_000)
            .with_stdout(&mut spoof_log)
            .on_effect::<GuestFail, (), _>(|GuestFail(msg)| Err(msg));
        h.eval_str(
            r#"
effect Guest-Fail
effect Write
defer (Write "ran-defer")
Guest-Fail "__KK_BUDGET__:spoofed"
"#,
        )
    }
    .expect_err("Guest-Fail must abort");
    match spoof_err {
        HostError::Runtime(t) => assert_eq!(t.kind(), "Effect", "must stay Effect, got: {}", t),
        other => panic!("expected Effect trace, got: {:?}", other),
    }
    assert_eq!(String::from_utf8(spoof_log).unwrap(), "ran-defer");

    // R3-4 (P1): Inside Par-Map, regex/grammar and O(N) work exceeding a single
    // 2,048-step quantum succeed under an adequate shared budget.
    let par_work_res = Host::sandbox(1_000_000)
        .with_par()
        .eval_str(
            r#"
use std.par as par
grammar g do
    flags #{:a}
    rule TOP { <item>+ }
    token item { \w+ ','? }
end
big = str-join "," (map to-string (range 0 120))
res = par.map (txt -> match grammar-parse-result g "TOP" txt do | Ok _ -> true | Err _ -> false end) [big, big]
res
"#,
        )
        .expect("Par-Map workers must claim beyond 2,048-step quantum for grammar ops");
    assert_eq!(
        par_work_res,
        Data::list(vec![Data::Boolean(true), Data::Boolean(true)])
    );

    // R3-5 (P1): Pure Par-Map over > 65,535 primitive elements succeeds without false
    // Concurrency rejection.
    let mut big_par_host = Host::sandbox(50_000_000);
    let inc_fn = big_par_host.eval_str("x -> x + 1").unwrap();
    let big_out: Vec<i64> = big_par_host
        .par_call_with_threads(&inc_fn, (0..70_000i64).collect(), 2)
        .expect("70,000 pure integers must not trigger MAX_VISITS false positive");
    assert_eq!(big_out.len(), 70_000);
    assert_eq!(big_out[69_999], 70_000);

    // R3-6 (P2): Bare Data::Label in par_call obeys step & memory budgets.
    let lbl_host = Host::sandbox(5);
    let lbl_fn = Data::label("Wrap", Data::Unit);
    let lbl_err = lbl_host
        .par_call::<i64, Data>(&lbl_fn, (0..20i64).collect())
        .expect_err("Data::Label in par_call must enforce step budget");
    match lbl_err {
        HostError::Runtime(t) => assert_eq!(t.kind(), "Budget", "got: {}", t),
        other => panic!("expected Budget trace for Label par_call, got: {:?}", other),
    }

    // R3-7 (P2): Replay succeeds when effect payload contains Data::Effect OR a
    // closure capturing a mut cell that is mutated AFTER the effect is raised.
    struct LogAny(Data);
    impl kikkoscript::common::Inject for LogAny {
        fn serialize(val: Self) -> Data {
            val.0
        }
        fn deserialize(data: Data) -> Option<Self> {
            Some(LogAny(data))
        }
        fn ty() -> Ty {
            Ty::Var(kikkoscript::common::TyVarId(0))
        }
    }
    impl EffectType for LogAny {
        const NAME: &'static str = "Log-Any";
    }
    let replay_src = r#"
effect Log-Any
effect Local-Tag
mut x = 10
f = () -> x
_ = Log-Any (Local-Tag, f)
x := 99
x
"#;
    let (rec_val, rec_trace) = Host::sandbox(200_000)
        .on_effect::<LogAny, (), _>(|_| Ok(()))
        .eval_str_recorded(replay_src)
        .expect("recording effect with Data::Effect and mut-capturing closure must succeed");
    let rep_val = Host::sandbox(200_000)
        .replay_str(replay_src, &rec_trace)
        .expect("replaying Data::Effect and post-mutated closure payload must not diverge");
    assert_eq!(rec_val, Data::Integer(99));
    assert_eq!(rep_val, Data::Integer(99));

    // R3-8 (P1): Nested aborted handlers run innermost deferred cleanups.
    let mut nested_log: Vec<u8> = Vec::new();
    let nested_val = {
        let mut h = Host::new().with_stdout(&mut nested_log);
        h.eval_str(
            r#"
effect Write
effect Outer
effect Inner
handle do
    handle do
        defer (Write "innermost,")
        Inner ()
        "done"
    end with k1 do
        | Inner () -> do
            defer (Write "mid,")
            Outer ()
            k1.resume ()
        end
    end
end with k2 do
    | Outer () -> "aborted"
end
"#,
        )
    }
    .expect("nested aborted handler must succeed");
    assert_eq!(nested_val, Data::string("aborted"));
    assert_eq!(String::from_utf8(nested_log).unwrap(), "mid,innermost,");

    // R3-9 (P1): `dispatch_restart` runs aborted handler continuation defer even when
    // the handler's own defer captured `k`.
    let mut restart_k_log: Vec<u8> = Vec::new();
    let restart_k_val = {
        let mut h = Host::new().with_stdout(&mut restart_k_log);
        h.eval_str(
            r#"
effect Write
handle do
    restart do
        handle do
            defer (Write "body,")
            raise "in"
        end with k do
            | raise "in" -> do
                defer do
                    _ = k.restarts
                    Write "h,"
                end
                raise "out"
            end
        end
    end with do
        | :rec () -> "ok"
    end
end with k2 do
    | raise "out" -> k2.restart :rec ()
end
"#,
        )
    }
    .expect("restart with handler defer capturing k must succeed");
    assert_eq!(restart_k_val, Data::string("ok"));
    assert_eq!(String::from_utf8(restart_k_log).unwrap(), "h,body,");

    // R3-10 (P2): Strict LIFO ordering when two nested handlers both capture `k`
    // in their defers during error unwinding.
    let mut lifo2_log: Vec<u8> = Vec::new();
    let lifo2_err = {
        let mut h = Host::new().with_stdout(&mut lifo2_log);
        h.eval_str(
            r#"
effect Write
handle do
    defer (Write "outer-body,")
    raise "e1"
end with k1 do
    | raise "e1" -> do
        defer do
            _ = k1.restarts
            Write "outer-h,"
        end
        handle do
            defer (Write "inner-body,")
            raise "e2"
        end with k2 do
            | raise "e2" -> do
                defer do
                    _ = k2.restarts
                    Write "inner-h,"
                end
                raise "fatal"
            end
        end
    end
end
"#,
        )
    }
    .expect_err("fatal raise must abort");
    assert!(lifo2_err.to_string().contains("fatal"));
    assert_eq!(
        String::from_utf8(lifo2_log).unwrap(),
        "inner-h,inner-body,outer-h,outer-body,"
    );

    // R3-11 (P0): Rigid Skolem escape via homogeneous record row (`record-to-map`)
    // must be rejected statically.
    let hom_skolem_err = typecheck_with_prelude(Source::source(
        r#"
use std.par as par
record A = { a :: Int }
leak = r -> do
    _ = record-merge (A { a = 1 }) r
    _ = handle (par.map (x -> x + 1) [1, 2]) with k do
        | Par-Map (f, xs) -> do
            m = record-to-map r
            _ = map-assoc "k" xs m
            k.resume (map f xs)
        end
    end
    r
end
"#,
    ))
    .expect_err("Skolem escape through homogeneous record row must be rejected");
    assert!(
        hom_skolem_err.to_string().contains("escape")
            || hom_skolem_err.to_string().contains("Skolem")
            || hom_skolem_err.to_string().contains("abstract"),
        "expected Skolem escape error, got: {}",
        hom_skolem_err
    );

    // R3-12 (P0): Bidirectional `record-to-map` on in-module unsealed opaque record
    // must check every field against `v_exp`.
    let opaque_map_err = typecheck_with_prelude(Source::source(
        r#"
opaque record BadRec = { a :: Int, b :: String }
r :: BadRec = BadRec { a = 1, b = "oops" }
m :: Map[String, Int | Bool] = record-to-map r
m
"#,
    ))
    .expect_err("unsealed opaque record must not bypass bidirectional record-to-map");
    assert!(
        opaque_map_err.to_string().contains("String")
            || opaque_map_err.to_string().contains("Mismatch")
            || opaque_map_err.to_string().contains("subtype"),
        "expected type error for String vs Int | Bool, got: {}",
        opaque_map_err
    );

    // R3-13 (P1): User-declared `effect Par-Map` must NOT trigger `Host::with_par()`
    // or violate static return-type soundness.
    let hijack_err = Host::new()
        .with_par()
        .with_strict_effects(true)
        .eval_str(
            r#"
effect Par-Map
x :: Int = Par-Map (n -> n + 1, [1, 2])
x
"#,
        )
        .expect_err("user-declared effect Par-Map must not be handled by Host::with_par()");
    assert!(
        hijack_err.to_string().contains("Unhandled effect `Par-Map`"),
        "expected unhandled effect error, got: {}",
        hijack_err
    );

    // R3-14 (P0/P1/P2): Session lazy std.* load must NOT clobber user-shadowed
    // prelude bindings, must NOT leak Par-Map into user_bindings, and must roll
    // back cleanly if the triggering prompt fails.
    let mut sess = Session::with_prelude().unwrap();
    sess.eval_str("id = 42").unwrap();
    let failed = sess.eval_str("use std.concurrency.{ scope }\n1 / 0");
    assert!(failed.is_err());
    assert!(
        !sess.user_bindings().iter().any(|k| k == "std"),
        "failed prompt must roll back std"
    );
    let after_json = sess
        .eval_str("use std.json.{ parse }\n(id, parse \"7\")")
        .expect("loading std.json must preserve user-shadowed id = 42");
    assert_eq!(
        after_json,
        Data::tuple(vec![
            Data::Integer(42),
            Data::label("Ok", Data::label("Json-Num", Data::Float(7.0))),
        ])
    );
    sess.eval_str("use std.par.{ map as pmap }\npmap").unwrap();
    let user_keys = sess.user_bindings();
    assert!(
        user_keys.iter().any(|k| k == "id"),
        "user-shadowed id must remain in user_bindings, got: {:?}",
        user_keys
    );
    assert!(
        !user_keys.iter().any(|k| k == "Par-Map"),
        "Par-Map must not leak into user_bindings, got: {:?}",
        user_keys
    );

    // R3-15 (P0): Deep flat `::` / `:::` cuts and flat `Quant` sequences inside
    // `AltLongest` (`|`) must never overflow the Rust stack.
    let many_cuts = ":: ".repeat(5_000) + "'x'";
    let cut_rx = RegexProgram::compile(&many_cuts, kikkoscript::common::regex::RegexFlags::default())
        .expect("5,000 flat cuts compile");
    let mut cut_budget = 200_000;
    let cut_res = cut_rx.find_first_bounded("x", &mut cut_budget, 1024 * 1024);
    assert!(
        cut_res.is_ok(),
        "flat :: chain must run in O(1) Rust stack, got: {:?}",
        cut_res
    );

    let many_quants = "'a'? ".repeat(5_000) + "| 'b'";
    let quant_rx =
        RegexProgram::compile(&many_quants, kikkoscript::common::regex::RegexFlags::default())
            .expect("5,000 flat quants compile");
    let mut quant_budget = 200_000;
    let quant_res = quant_rx.find_first_bounded("a", &mut quant_budget, 1024 * 1024);
    assert!(
        quant_res.is_err(),
        "5,000 nested CPS quants inside AltLongest must return clean MaxDepth/Budget error, got: {:?}",
        quant_res
    );
}

#[test]
fn wave_1_security_and_type_soundness_audit_regressions() {
    use kikkoscript::{
        common::{
            Closure,
            HostFnHandle, UserDataHandle,
            Inject,
            lambda::Lambda,
            opcode::Opcode,
        },
        Host, HostError, Source,
    };
    use kikkoscript_derive::Inject as DeriveInject;

    // 1. CRIT-4: `Source::named(evil, "<std.par>")` cannot forge `PAR_MAP_EFFECT_ID`.
    let forged = Source::named(
        "effect Par-Map\nx :: Int = Par-Map (n -> n + 1, [1, 2])\nx\n",
        "<std.par>",
    );
    let err = Host::new()
        .with_par()
        .eval_source(forged)
        .expect_err("Source::named('<std.par>') must not forge reserved PAR_MAP_EFFECT_ID");
    assert!(
        err.to_string().contains("Unhandled effect `Par-Map`"),
        "expected Unhandled effect `Par-Map`, got: {}",
        err
    );

    // 2. CRIT-4: User-declared `effect Dir-Read-File` cannot hijack `Host::with_ro_dir`.
    let tmp = std::env::temp_dir().join(format!("kk-wave1-crit4-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    std::fs::write(tmp.join("ok.txt"), "hello").unwrap();
    let dir_hijack = Host::sandbox(200_000)
        .with_ro_dir("ro", &tmp)
        .eval_str(
            r#"
use std.os.{ dir-cap }
ro = ok-unwrap (dir-cap "ro")
effect Dir-Read-File
record Fake-Dir-Path = { dir :: UserData, path :: String }
Dir-Read-File (Fake-Dir-Path { dir = ro, path = "ok.txt" })
"#,
        )
        .expect_err("user-declared effect Dir-Read-File must not hijack std.os Dir-Read-File");
    assert!(
        dir_hijack.to_string().contains("Unhandled effect `Dir-Read-File`"),
        "expected Unhandled effect `Dir-Read-File`, got: {}",
        dir_hijack
    );

    // 3. CRIT-4: User-declared `effect Read-File` escaping to `Host::with_read_root`
    //    must fail static typechecking when claimed to return `Int`.
    let read_type_err = Host::sandbox(200_000)
        .with_read_root(&tmp)
        .check_str(
            r#"
effect Read-File
x :: Int = Read-File "ok.txt"
x + 1
"#,
        )
        .expect_err("Read-File returning Int must be statically rejected against Host::with_read_root");
    assert!(
        matches!(read_type_err, HostError::Syntax(_)),
        "expected static Syntax error, got: {:?}",
        read_type_err
    );
    let _ = std::fs::remove_dir_all(&tmp);

    // 4. CRIT-5: Value restriction rejects generalizing `mut` wrapped in `do` or `mod`.
    let block_mut_poly = Host::new()
        .check_str(
            r#"
pair = do
    mut cell = []
    (x -> do cell := [x] end, () -> cell)
end
(set, get) = pair
_ = set 1
bad :: List[String] = get ()
bad
"#,
        )
        .expect_err("mut inside do-block must stay monomorphic (Value Restriction)");
    assert!(
        matches!(block_mut_poly, HostError::Syntax(_)),
        "expected static type error, got: {:?}",
        block_mut_poly
    );

    let mod_mut_poly = Host::new()
        .check_str(
            r#"
m = module do
    mut cell = []
    set = x -> do cell := [x] end
    get = () -> cell
end
_ = m.set 1
bad :: List[String] = m.get ()
bad
"#,
        )
        .expect_err("mut inside mod-block must stay monomorphic (Value Restriction)");
    assert!(
        matches!(mod_mut_poly, HostError::Syntax(_)),
        "expected static type error, got: {:?}",
        mod_mut_poly
    );

    // 5. CRIT-6: `:use-value` on `:std/contract-failed` re-validates replacement and
    //    rejects invalid values without infinite-looping.
    let bad_restart = Host::new()
        .eval_str(
            r#"
type Zip = String where /^ \d ** 5 $/
handle do
    z :: Zip = "abc"
    z
end with k do
    | raise :std/contract-failed _ -> k.restart :use-value "still-bad"
end
"#,
        )
        .expect_err("invalid :use-value replacement must fail contract re-validation");
    assert!(
        bad_restart.to_string().contains(":std/contract-failed"),
        "expected :std/contract-failed, got: {}",
        bad_restart
    );

    // 6. CRIT-6: Shadowing `not` must NOT invert occurrence typing.
    let shadow_not_err = Host::new()
        .check_str(
            r#"
not = b -> b
f = (v :: Int | String) ->
    if not (is-string v) do v + 1 else 0 end
f "boom"
"#,
        )
        .expect_err("shadowed `not` must not narrow `v :: Int | String` to Int");
    assert!(
        matches!(shadow_not_err, HostError::Syntax(_)),
        "expected static type error, got: {:?}",
        shadow_not_err
    );

    // 7. CRIT-6: Shadowing `std` must NOT hijack `std.map` nested-path inference.
    let shadow_std_err = Host::new()
        .check_str(
            r#"
std = module do
    map = module do
        get-in = p m -> 123
        assoc-in = p v m -> m
        update-in = p fb f m -> m
    end
end
x :: Option[Int] = std.map.get-in [:a] { :a 1 }
x
"#,
        )
        .expect_err("shadowed `std.map` must not bypass callee return type Int vs Option[Int]");
    assert!(
        matches!(shadow_std_err, HostError::Syntax(_)),
        "expected static type error, got: {:?}",
        shadow_std_err
    );

    // 8. HIGH-6: Bytecode verifier rejects unverified nested Lambda inside compound constant.
    let mut inner_bad = Lambda::with_arity(1);
    inner_bad.emit(Opcode::NotInit);
    let mut outer = Lambda::empty();
    outer.constants.push(Data::list(vec![Data::Lambda(Arc::new(inner_bad))]));
    outer.emit(Opcode::Con);
    outer.emit_u16(0);
    assert!(
        outer.verify_detailed().is_err(),
        "verify_detailed must reject invalid Lambda hidden inside Data::List constant"
    );

    // 9. HIGH-6: `Host::call_fn` rejects crafted unverified Closure and enforces step budget on HostFn.
    let mut bad_callable = Lambda::with_arity(1);
    bad_callable.emit(Opcode::NotInit);
    let mut host = Host::sandbox(10_000);
    let bad_call = host
        .call_fn(&Data::Closure(Box::new(Closure::wrap(Arc::new(bad_callable)))), Data::Unit)
        .expect_err("call_fn must verify Closure bytecode before execution");
    assert!(
        matches!(bad_call, HostError::Runtime(ref t) if t.kind() == "Bytecode"),
        "expected Bytecode error, got: {:?}",
        bad_call
    );

    let mut zero_step_host = Host::sandbox(0);
    let hf = Data::host_fn("noop", Ok);
    let hf_budget = zero_step_host
        .call_fn(&hf, Data::Integer(1))
        .expect_err("call_fn on HostFn must enforce step budget");
    assert!(
        matches!(hf_budget, HostError::Runtime(ref t) if t.kind() == "Budget"),
        "expected Budget error on HostFn, got: {:?}",
        hf_budget
    );

    // 10. HIGH-9: `charge_host_value` accounts for Closure captures returned from HostFn.
    let big_str = "A".repeat(128 * 1024);
    let closure_val = Host::new()
        .with_value("big", big_str)
        .eval_str("() -> big")
        .unwrap();
    let closure_for_fn = closure_val.clone();
    let mem_err = Host::sandbox(50_000)
        .with_memory_budget(64 * 1024)
        .with_raw_fn("make-big-closure", move |_| Ok(closure_for_fn.clone()))
        .eval_str("make-big-closure ()")
        .expect_err("HostFn returning Closure capturing 128 KiB must exceed 64 KiB budget");
    assert!(
        matches!(mem_err, HostError::Runtime(ref t) if t.kind() == "Resource"),
        "expected Resource error, got: {:?}",
        mem_err
    );

    // 11. HIGH-9: Reentrant HostFn <-> Host::call_fn hits clean StackOverflow cap.
    let reentrant_err = Host::sandbox(100_000)
        .with_raw_fn("bounce", |f| {
            let mut h = Host::sandbox(100_000);
            h.call_fn(&f, f.clone()).map_err(|e| e.to_string())
        })
        .eval_str("f = x -> bounce x\nf f")
        .expect_err("unbounded HostFn <-> call_fn reentrancy must stop cleanly");
    assert!(
        reentrant_err.to_string().contains("reentrancy"),
        "expected reentrancy limit error, got: {}",
        reentrant_err
    );

    // 12. MED-4: Deeply nested Data (> 128 levels) fails Inject::deserialize cleanly without overflow.
    let mut deep = Data::Integer(1);
    for _ in 0..300 {
        deep = Data::label("Some", deep);
    }
    #[derive(DeriveInject, Debug, PartialEq)]
    enum DeepOpt {
        Some(Box<DeepOpt>),
        None,
    }
    impl Inject for Box<DeepOpt> {
        fn serialize(item: Self) -> Data {
            DeepOpt::serialize(*item)
        }
        fn deserialize(data: Data) -> Option<Self> {
            DeepOpt::deserialize(data).map(Box::new)
        }
        fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
            DeepOpt::deserialize_bounded(data, depth).map(Box::new)
        }
    }
    assert!(
        DeepOpt::deserialize(deep).is_none(),
        "deeply nested Inject value (>128) must return None cleanly"
    );

    // 13. MED-4: Derive Inject with raw Rust identifier `r#type` strips `r#` in `ty()`.
    #[derive(DeriveInject, Debug, PartialEq)]
    enum RawFieldEnum {
        Tagged { r#type: String },
    }
    let raw_ty = RawFieldEnum::ty().to_string();
    assert!(
        raw_ty.contains("type") && !raw_ty.contains("r#type"),
        "expected stripped `type` in derived ty(), got: {}",
        raw_ty
    );

    // 14. MED-4: `BTreeMap<String, i64>::ty()` is `Map String Int` and works with Host::with_value.
    let mut sample_map = std::collections::BTreeMap::new();
    sample_map.insert("a".to_string(), 7_i64);
    let map_val: Option<i64> = Host::new()
        .with_value("m", sample_map)
        .eval_str_as("map-get \"a\" m")
        .expect("BTreeMap host value must typecheck as Map String Int");
    assert_eq!(map_val, Some(7));

    // 15. MED-5: Impure HostFn rejected in `par_call`; host global wins over prelude `id`.
    let mut impure_host = Host::new().with_impure_fn("impure-inc", |x: i64| Ok(x + 1));
    let impure_closure = impure_host.eval_str("x -> impure-inc x").unwrap();
    let par_err = impure_host
        .par_call::<i64, i64>(&impure_closure, vec![1, 2, 3])
        .expect_err("impure HostFn must be rejected by par_call");
    assert!(
        par_err.to_string().contains("Concurrency") && par_err.to_string().contains("parallel"),
        "expected Concurrency/parallel rejection, got: {}",
        par_err
    );

    let host_global_wins: i64 = Host::new()
        .with_value("id", 42_i64)
        .eval_str_as("id")
        .expect("host global `id` must not be shadowed by prelude `id`");
    assert_eq!(host_global_wins, 42);

    // 16. MED-6: Deterministic creation-order Ord on HostFnHandle & UserDataHandle.
    let h1 = HostFnHandle::new("a", Ok);
    let h2 = HostFnHandle::new("b", Ok);
    assert!(h1 < h2);
    let u1 = UserDataHandle::new(1_i64);
    let u2 = UserDataHandle::new(2_i64);
    assert!(u1 < u2);

    // 17. MED-7: Large string equality charges proportional step budget.
    let eq_budget_err = Host::sandbox(200)
        .with_prelude(false)
        .with_value("a", "x".repeat(40_000))
        .with_value("b", "x".repeat(40_000))
        .eval_str("a == b")
        .expect_err("comparing two 40 KiB unshared strings under 200-step budget must fail Budget");
    assert!(
        matches!(eq_budget_err, HostError::Runtime(ref t) if t.kind() == "Budget"),
        "expected Budget error, got: {:?}",
        eq_budget_err
    );
}

#[test]
fn wave_2_orphaned_codepaths_session_macros_edition_and_std_needs_regressions() {
    use kikkoscript::{
        Edition, MacroOrigin, Module, Session, Source, Span, STD_CONCURRENCY_SOURCE,
        STD_JSON_SOURCE,
    };

    // 1. Crate-root re-exports for STD_*_SOURCE, Span, MacroOrigin, Edition.
    assert!(STD_CONCURRENCY_SOURCE.contains("std = module do"));
    assert!(STD_JSON_SOURCE.contains("std = module do"));
    let _span_check: Span = Span::point(&Source::source("1"), 0);
    let _origin_ty: Option<MacroOrigin> = None;
    let host_ed = Host::new().with_edition(Edition::E2026);
    assert_eq!(host_ed.edition(), Edition::E2026);
    assert_eq!(Edition::parse("2026").unwrap(), Edition::E2026);
    assert!(Edition::parse("1999").is_err());

    // 2. `prelude.kk` `type Token-Tree` covers `Set [Token-Tree]` emitted for `#{ ... }`.
    let set_macro_val: i64 = Host::new()
        .eval_str_as(
            r#"
macro is-set-tree = [tree] -> match tree.item do
    | Set _ -> Lit 1
    | _ -> Lit 0
end
check-tree :: Token-Tree -> Int
check-tree = t -> match t do
    | Set elems -> count elems
    | _ -> 0
end
(is-set-tree #{10, 20, 30}) + check-tree (Set [Lit 1, Lit 2])
"#,
        )
        .expect("macro and Token-Tree annotation matching `Set` must type-check and run");
    assert_eq!(set_macro_val, 3);

    // 3. LOW-3: `module_std_needs` lexes tokens instead of naive substring `.contains()`,
    //    so `"std.os"` or `` `cmd` `` inside comments/strings does not trigger `std.os` load.
    let child_src = Source::named(
        ";; mention std.os and `echo hi` in comment\n@pub { note }\nnote = \"std.os and grammar \"\n",
        "child.kk",
    );
    let root_src = Source::named("use child.{ note }\nstr-len note\n", "main.kk");
    let mod_tree = Module::from_parts(root_src, vec![Module::from_parts(child_src, vec![])]);
    let mod_res: i64 = Host::new()
        .eval_module_as(&mod_tree)
        .expect("module with std.os only in strings/comments must evaluate cleanly");
    assert_eq!(mod_res, 19);

    // 4. `Session`: memory budget, macro toggle, and `infer_session_env_ty` for Map/Set + traits.
    let mut sess = Session::with_prelude()
        .unwrap()
        .with_memory_budget(64 * 1024)
        .with_macros(false);
    assert!(
        sess.eval_str("macro bad = [x] -> x").is_err(),
        "Session::with_macros(false) must reject user macros"
    );
    let mem_err = sess
        .eval_str("grow = n s -> if n == 0 do s else grow (n - 1) (s ~ s) end\ngrow 18 \"x\"")
        .expect_err("Session::with_memory_budget must catch exponential string growth");
    assert!(
        mem_err.to_string().contains("Memory budget exceeded"),
        "expected Memory budget exceeded error, got: {}",
        mem_err
    );

    let mut trait_sess = Session::with_prelude().unwrap();
    trait_sess
        .eval_str("m = { :a 1, :b 2 }\ns = #{1, 2, 3}")
        .unwrap();
    trait_sess
        .eval_str("trait Tag[a] = do\n    tag :: a -> String\nend\nimpl Tag for Map[Keyword, Int] = do\n    tag = _ -> \"kw-map\"\nend\nimpl Tag for Set[Int] = do\n    tag = _ -> \"int-set\"\nend")
        .unwrap();
    let res = trait_sess
        .eval_str("(tag m, tag s, map inc [1, 2])")
        .expect("Session trait dispatch on persisted Map/Set and curried prelude map must work");
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::string("kw-map"),
            Data::string("int-set"),
            Data::list(vec![Data::Integer(2), Data::Integer(3)]),
        ])
    );
}

#[test]
fn wave_3_host_os_exec_net_hardening_regressions() {
    use kikkoscript::host::current_os_all_uids;
    use std::time::{Duration, Instant};

    // 1. HIGH-8: `current_os_all_uids` returns 4 non-negative UIDs on Unix.
    #[cfg(unix)]
    {
        let uids = current_os_all_uids().expect("current_os_all_uids must succeed on Unix");
        assert!(uids.iter().all(|&u| u >= 0));
    }

    // 2. CRIT-3: `with_exec` defaults to `ExecEnvPolicy::Clear` (zero ambient env leakage),
    //    `Exec-Proc` rejects dangerous env keys (`LD_PRELOAD`, `BASH_ENV`, `IFS`),
    //    and `with_exec_cwd_roots` confines `cwd` + rejects symlinks.
    #[cfg(unix)]
    {
        let env_bin = ["/usr/bin/env", "/bin/env"]
            .into_iter()
            .find(|p| std::path::Path::new(p).exists())
            .map(String::from)
            .or_else(|| {
                std::env::var("PATH").ok().and_then(|p| {
                    std::env::split_paths(&p)
                        .map(|d| d.join("env"))
                        .find(|f| f.is_file())
                        .map(|f| f.to_string_lossy().into_owned())
                })
            })
            .expect("env binary");

        let out_str: String = Host::new()
            .with_shell()
            .eval_str_as(&format!("str-trim (Exec [\"{}\"])", env_bin))
            .expect("Exec with default Clear env policy must succeed");
        assert!(
            out_str.is_empty(),
            "CRIT-3: default Exec policy must clear ambient environment, got: {:?}",
            out_str
        );

        let tmp = std::env::temp_dir().join(format!("kk_w3_sec_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let jail = tmp.join("jail");
        let outside = tmp.join("outside");
        std::fs::create_dir_all(&jail).unwrap();
        std::fs::create_dir_all(&outside).unwrap();
        std::os::unix::fs::symlink(&outside, jail.join("sym")).unwrap();

        let src = format!(
            r#"
use std.os.{{ exec-proc, default-proc }}
ok-cwd = is-ok (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], cwd = Some (Cwd-Path "{jail}") }}))
esc-cwd = is-err (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], cwd = Some (Cwd-Path "{outside}") }}))
sym-cwd = is-err (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], cwd = Some (Cwd-Path "{sym}") }}))
ld-err = is-err (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], env = Some {{ "LD_PRELOAD" "/tmp/pwn.so" }} }}))
ifs-err = is-err (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], env = Some {{ "IFS" "/" }} }}))
[ok-cwd, esc-cwd, sym-cwd, ld-err, ifs-err]
"#,
            env = env_bin,
            jail = jail.display(),
            outside = outside.display(),
            sym = jail.join("sym").display()
        );
        let checks: Vec<bool> = Host::new()
            .with_exec_cwd_roots([&jail])
            .with_exec_proc_allowlist([&env_bin])
            .eval_str_as(&src)
            .expect("CRIT-3 exec-proc confinement test must run");
        assert_eq!(checks, vec![true, true, true, true, true]);

        // 3. HIGH-8 & LOW-2: `dir-mkdir` applies exact mode despite `umask`,
        //    pinned root `(dev, ino)` detects directory swap, and `mktemp-dir` caps at 64 dirs.
        use std::os::unix::fs::MetadataExt;
        let rw_dir = tmp.join("rw");
        std::fs::create_dir_all(&rw_dir).unwrap();
        let mkdir_ok: bool = Host::new()
            .with_rw_dir("out", &rw_dir)
            .eval_str_as(
                r#"
use std.os.{ dir-cap, dir-mkdir }
out = ok-unwrap (dir-cap "out")
is-ok (dir-mkdir 504 out "exact-mode")
"#,
            )
            .unwrap();
        assert!(mkdir_ok);
        let actual_mode = std::fs::symlink_metadata(rw_dir.join("exact-mode"))
            .unwrap()
            .mode()
            & 0o7777;
        assert_eq!(
            actual_mode, 0o770,
            "LOW-2: dir-mkdir must apply exact mode 0o770 regardless of umask"
        );

        // Pinning check: construct host with `with_ro_dir`, then swap the directory on disk.
        let swap_dir = tmp.join("swap_target");
        let swap_old = tmp.join("swap_old");
        let swap_new = tmp.join("swap_new");
        std::fs::create_dir_all(&swap_dir).unwrap();
        std::fs::create_dir_all(&swap_new).unwrap();
        std::fs::write(swap_dir.join("a.txt"), "orig").unwrap();
        std::fs::write(swap_new.join("a.txt"), "swapped").unwrap();
        let mut pinned_host = Host::new().with_ro_dir("cap", &swap_dir);
        std::fs::rename(&swap_dir, &swap_old).unwrap();
        std::fs::rename(&swap_new, &swap_dir).unwrap();
        let swap_err: bool = pinned_host
            .eval_str_as(
                r#"
use std.os.{ dir-cap, dir-read-file }
cap = ok-unwrap (dir-cap "cap")
match (dir-read-file cap "a.txt") do
    | Err msg -> str-contains "changed concurrently" msg
    | Ok _ -> false
end
"#,
            )
            .unwrap();
        assert!(
            swap_err,
            "HIGH-8: swapped capability root directory must be detected via pinned (dev, ino)"
        );

        // `mktemp-dir` 64-directory creation cap.
        let mk_base = tmp.join("mkcap");
        std::fs::create_dir_all(&mk_base).unwrap();
        let cap_hit: bool = Host::new()
            .with_mktemp_dir(&mk_base)
            .eval_str_as(
                r#"
use std.os.{ mktemp-dir }
loop = n -> if n == 0 do
    match (mktemp-dir "over") do
        | Err msg -> str-contains "limit" msg
        | Ok _ -> false
    end
else
    _ = mktemp-dir "ok"
    loop (n - 1)
end
loop 64
"#,
            )
            .unwrap();
        assert!(cap_hit, "HIGH-8: mktemp-dir must fail closed after 64 directories");

        // 4. HIGH-7: Exec timeout returns promptly even when a background grandchild keeps stdout open.
        let t0 = Instant::now();
        let timeout_res = Host::new()
            .with_shell()
            .with_exec_timeout(Duration::from_millis(250))
            .eval_str(r#"Exec-Shell "(sleep 15) & sleep 15""#);
        let elapsed = t0.elapsed();
        assert!(timeout_res.is_err(), "timed-out shell command must fail");
        assert!(
            elapsed < Duration::from_secs(3),
            "HIGH-7: timed-out command with grandchild holding stdout hung for {:?}",
            elapsed
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    // 5. MED-3: `with_tcp_host_port_allowlist` permits exact `(host, port)` and blocks other ports.
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind ephemeral tcp");
    let allowed_port = listener.local_addr().unwrap().port();
    let other_port = if allowed_port == 65535 {
        allowed_port - 1
    } else {
        allowed_port + 1
    };
    let accept_thread = std::thread::spawn(move || {
        let _ = listener.accept();
    });
    let mut tcp_host = Host::new().with_tcp_host_port_allowlist([("127.0.0.1", allowed_port)]);
    let open_ok: Result<bool, HostError> = tcp_host.eval_str_as(&format!(
        r#"
use std.net.{{ tcp-open, tcp-close }}
match tcp-open "127.0.0.1" {} do
    | Ok h -> do
        _ = tcp-close h
        true
    end
    | Err _ -> false
end
"#,
        allowed_port
    ));
    assert_eq!(
        open_ok.as_ref().ok(),
        Some(&true),
        "MED-3: allowed (host, port) must connect, got: {:?}",
        open_ok
    );
    let _ = accept_thread.join();

    let open_denied: bool = tcp_host
        .eval_str_as(&format!(
            r#"
use std.net.{{ tcp-open }}
is-err (tcp-open "127.0.0.1" {})
"#,
            other_port
        ))
        .expect("denied port check must evaluate to Err Result");
    assert!(
        open_denied,
        "MED-3: different port on same host must be denied"
    );
}

#[test]
fn wave_4_vm_perf_json_concurrency_par_and_supervisor_regressions() {
    use kikkoscript::{compile_with_prelude, Session};

    // 1. Static TailCall / CallSelf / TailCallSelf / TailCallSelfN emission & CFG verifier hardening.
    let compiled = compile_with_prelude(Source::source(
        r#"
fib = n -> if n <= 1 do n else fib (n - 1) + fib (n - 2) end
count-down = n -> if n <= 0 do 0 else count-down (n - 1) end
sum-down = (n, acc) -> if n == 0 do acc else sum-down (n - 1, acc + n) end
(fib 10, count-down 100, sum-down (5000, 0))
"#,
    ))
    .expect("compile self-recursive functions");
    assert!(
        compiled.lambda.count_opcode(Opcode::CallSelf) >= 2,
        "non-tail self-recursion must emit Opcode::CallSelf"
    );
    assert!(
        compiled.lambda.count_opcode(Opcode::TailCallSelf) >= 1,
        "unary tail self-recursion must emit Opcode::TailCallSelf"
    );
    assert!(
        compiled.lambda.count_opcode(Opcode::TailCallSelfN) >= 1,
        "tuple-parameter tail self-recursion must emit flattened Opcode::TailCallSelfN"
    );
    let val: (i64, i64) = Host::new()
        .eval_str_as(
            r#"
fib = n -> if n <= 1 do n else fib (n - 1) + fib (n - 2) end
sum-down = (n, acc) -> if n == 0 do acc else sum-down (n - 1, acc + n) end
(fib 10, sum-down (5000, 0))
"#,
        )
        .unwrap();
    assert_eq!(val, (55, 12_502_500));

    // Crafted TailCall in root lambda MUST be rejected by `verify_detailed`.
    let mut bad_root = Lambda::empty();
    bad_root.constants.push(Data::Integer(1));
    bad_root.emit(Opcode::Con);
    bad_root.emit_u16(0);
    bad_root.emit(Opcode::Con);
    bad_root.emit_u16(0);
    bad_root.emit(Opcode::TailCall);
    bad_root.emit_u16(0);
    assert!(
        bad_root.verify_detailed().is_err(),
        "TailCall in root lambda must be rejected by verifier"
    );

    // 2. O(1) `list-len` / `count` and tail-recursive `reduce-right` on 2500-element list
    //    (exceeds `max_frames = 1024`, proving zero stack growth).
    let rr: (i64, i64) = Host::sandbox(2_000_000)
        .eval_str_as(
            r#"
xs = range 0 2500
(count xs, reduce-right (x acc -> acc + x) 0 xs)
"#,
        )
        .expect("tail-recursive reduce-right and O(1) count must run on 2500 items");
    assert_eq!(rr, (2500, 2499 * 2500 / 2));

    // 3. RFC 8259 native `#![no_std]` `std.json`: \uXXXX + UTF-16 surrogate pairs,
    //    control char rejection & escaping, leading-zero rejection, lossless `parse-exact` `Json-Int`.
    let json_checks: Vec<bool> = Host::sandbox(1_000_000)
        .eval_str_as(
            r#"
use std.json.{ parse, parse-exact, stringify, stringify-pretty, as-string, as-int, get-field }

;; Surrogate pair `\uD83D\uDE00` -> U+1F600 grinning face + `\u0041` -> "A"
emoji-ok = match parse "\"\\u0041\\uD83D\\uDE00\"" do
    | Ok (Json-Str s) -> s == "A😀"
    | _ -> false
end

;; Lone high/low surrogates, unescaped control char, leading zero rejected.
lone-hi-err = is-err (parse "\"\\uD83D\"")
lone-lo-err = is-err (parse "\"\\uDE00\"")
ctrl-err = is-err (parse "\"a\x01b\"")
lead-zero-err = is-err (parse "01")
trailing-comma-err = is-err (parse "[1, 2,]")

;; Control chars below 0x20 serialized as valid RFC 8259 escapes and round-trip.
ctrl-rt = match parse (stringify (Json-Str "a\x01\x08\x0c\n\r\tb")) do
    | Ok (Json-Str s) -> s == "a\x01\x08\x0c\n\r\tb"
    | _ -> false
end

;; Lossless 64-bit integer via `parse-exact` (precision beyond 2^53).
big-int-ok = match parse-exact "{\"id\": 9007199254740993, \"f\": 1.5}" do
    | Ok doc -> match (get-field "id" doc |> option-and-then as-int, get-field "f" doc) do
        | (Some 9007199254740993, Some (Json-Num 1.5)) ->
            str-contains "9007199254740993" (stringify doc)
            and str-contains "9007199254740993" (stringify-pretty doc)
        | _ -> false
    end
    | Err _ -> false
end

[emoji-ok, lone-hi-err, lone-lo-err, ctrl-err, lead-zero-err, trailing-comma-err, ctrl-rt, big-int-ok]
"#,
        )
        .expect("RFC 8259 std.json verification must pass");
    assert_eq!(json_checks, vec![true; 8]);

    // 4. `std.ord` IEEE-safe `NaN` total ordering (`NaN == NaN`, `NaN > +Inf`).
    let nan_ord: Vec<bool> = Host::sandbox(500_000)
        .eval_str_as(
            r#"
use std.ord.{ compare-float, compare-num, sort-with }
nan = sqrt (-1.0)
c1 = compare-float nan nan == EQ
c2 = compare-float 999999.0 nan == LT
c3 = compare-float nan 999999.0 == GT
c4 = compare-num nan 0.0 == GT
sorted = sort-with compare-float [3.0, nan, 1.0, 2.0]
c5 = match sorted do
    | [1.0, 2.0, 3.0, last] -> is-nan last
    | _ -> false
end
[c1, c2, c3, c4, c5]
"#,
        )
        .expect("std.ord NaN total ordering test must pass");
    assert_eq!(nan_ord, vec![true; 5]);

    // 5. HIGH-4: `std.concurrency` isolated `race` child-tree cancellation,
    //    `race-all`, `await-all`, `try-send`/`try-recv`, and queue cancel no-lost-wakeup.
    let conc_checks: Vec<bool> = Host::sandbox(2_000_000)
        .eval_str_as(
            r#"
use std.concurrency.{
    scope, sub-scope, fork, await, await-all, yield, cancel-task,
    race, race-all, make-queue, try-send, try-recv
}

;; (a) `race` cancels losing branch AND all child tasks spawned by losing branch (LIFO defer).
mut child-cleaned = false
winner = race (sa -> do
    _ = fork sa (-> do
        defer do child-cleaned := true end
        yield sa
        yield sa
        yield sa
        "loser-child"
    end)
    yield sa
    yield sa
    yield sa
    "slow"
end) (sb -> do
    yield sb
    "fast"
end)

;; (b) `race-all` + `await-all` + `try-send`/`try-recv`.
ra = race-all [
    (s -> do
        yield s
        yield s
        1
    end),
    (s -> 2),
    (s -> do
        yield s
        3
    end),
]
(aa, q-ok) = scope (s -> do
    ts = [fork s (-> 10), fork s (-> 20), fork s (-> 30)]
    vals = await-all s ts
    q = make-queue s 1
    t1 = try-send q 42
    t2 = try-send q 99
    r1 = try-recv q
    r2 = try-recv q
    q.close ()
    t3 = try-send q 100
    (vals, t1 and not t2 and r1 == Some 42 and is-none r2 and not t3)
end)

;; (c) Queue cancel no-lost-wakeup: Sender A parked & woken then cancelled must hand off to Sender B.
handoff = scope (s -> do
    q = make-queue s 1
    q.send 1
    sa = fork s (-> q.send 2)
    sb = fork s (-> q.send 3)
    yield s
    ;; Both sa and sb are parked on full queue. Pop 1 -> wakes sa, then cancel sa before it runs.
    v1 = q.recv ()
    cancel-task s sa
    v2 = q.recv ()
    await s sb
    (v1, v2)
end)

[winner == "fast", child-cleaned, ra == 2, aa == [10, 20, 30], q-ok, handoff == (Some 1, Some 3)]
"#,
        )
        .expect("std.concurrency Wave 4 hardening test must pass");
    assert_eq!(conc_checks, vec![true; 6]);

    // 6. HIGH-5 / MED-1 / MED-2: `Host::par_call` panic isolation, spawn penalty,
    //    and fair atomic regex step leases without T-fold overspend.
    let par_host = Host::sandbox(20_000).with_par().with_max_parallel_threads(4);
    let panic_fn = Data::host_fn("panic-worker", |v: Data| -> Result<Data, String> {
        if v == Data::Integer(2) || v == Data::Integer(4) {
            panic!("simulated double worker panic");
        }
        Ok(v)
    });
    let panic_res: Result<Vec<i64>, HostError> = par_host.par_call(&panic_fn, vec![1i64, 2, 3, 4]);
    assert!(
        panic_res.is_err(),
        "HIGH-5: double worker panic must return clean HostError without aborting host"
    );

    // MED-1: tiny step budget (< 4 * 256 spawn penalty) rejects multi-thread spawn cleanly.
    let id_fn = Host::new().eval_str("x -> x").unwrap();
    let tiny_par = Host::sandbox(500).with_par().with_max_parallel_threads(4);
    let spawn_err: Result<Vec<i64>, HostError> = tiny_par.par_call(&id_fn, vec![1i64, 2, 3, 4]);
    assert!(
        spawn_err
            .expect_err("MED-1: tiny step budget must fail thread spawn penalty")
            .to_string()
            .contains("Budget"),
        "expected Budget error on spawn penalty"
    );

    // MED-2: parallel regex workers share a tight step budget atomically without T-fold overspend.
    let mut rx_par = Host::sandbox(10_000).with_par().with_max_parallel_threads(4);
    let rx_err = rx_par
        .eval_str(
            r#"
use std.par as par
evil = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaX"
par.map (s -> regex-match /(a+)+b/ s) [evil, evil, evil, evil]
"#,
        )
        .expect_err("MED-2: pathological parallel regex must halt cleanly at shared budget");
    assert!(
        rx_err.to_string().contains("Budget") || rx_err.to_string().contains("step budget"),
        "expected Budget error, got: {}",
        rx_err
    );

    // 7. New pure-`.kk` `std.supervisor` (OTP One-For-One, One-For-All, Rest-For-One,
    //    Transient/Temporary/Permanent policies, sliding-window intensity breaker, and Session loading).
    let sup_checks: Vec<bool> = Host::sandbox(3_000_000)
        .eval_str_as(
            r#"
use std.supervisor.{
    supervise, supervise-strict, default-opts, child-spec,
}
use std.concurrency.{ yield }

;; (a) One-For-One + Transient worker fails twice then succeeds on 3rd attempt.
mut tries-a = 0
mut b-starts = 0
rep1 = supervise default-opts [
    child-spec "flaky" Transient (s -> do
        tries-a := tries-a + 1
        yield s
        if tries-a < 3 do raise :worker/boom "retry" else "ok-3" end
    end),
    child-spec "steady" Temporary (s -> do
        b-starts := b-starts + 1
        yield s
        "steady-ok"
    end),
]
ok1 = not rep1.intensity-exceeded
    and rep1.restarts == 2
    and b-starts == 1
    and map-get "flaky" rep1.results == Some (Child-Ok "ok-3")
    and map-get "steady" rep1.results == Some (Child-Ok "steady-ok")

;; (b) Rest-For-One: when child 1 fails, child 0 stays untouched while child 2 restarts.
mut c0-runs = 0
mut c1-runs = 0
mut c2-runs = 0
mut c2-defers = 0
rep2 = supervise (Supervisor-Opts { strategy = Rest-For-One, max-restarts = 3, window-ticks = 10 }) [
    child-spec "c0" Transient (s -> do
        c0-runs := c0-runs + 1
        yield s
        yield s
        yield s
        0
    end),
    child-spec "c1" Transient (s -> do
        c1-runs := c1-runs + 1
        yield s
        if c1-runs == 1 do raise :worker/crash "first" else 1 end
    end),
    child-spec "c2" Transient (s -> do
        defer do c2-defers := c2-defers + 1 end
        c2-runs := c2-runs + 1
        yield s
        yield s
        yield s
        2
    end),
]
ok2 = not rep2.intensity-exceeded
    and rep2.restarts == 1
    and c0-runs == 1
    and c1-runs == 2
    and c2-runs == 2
    and c2-defers == 2

;; (c) Intensity breaker trips when Permanent/Transient child exceeds max-restarts in window.
rep3 = supervise (Supervisor-Opts { strategy = One-For-All, max-restarts = 2, window-ticks = 10 }) [
    child-spec "always-crash" Transient (s -> do
        yield s
        raise :worker/fatal "boom"
    end),
]
ok3 = rep3.intensity-exceeded and rep3.restarts == 2

;; (d) `supervise-strict` raises `:std/supervisor-intensity-exceeded`.
ok4 = handle do
    _ = supervise-strict (Supervisor-Opts { strategy = One-For-One, max-restarts = 1, window-ticks = 5 }) [
        child-spec "perm" Permanent (s -> do
            yield s
            "done"
        end),
    ]
    false
end with do
    | raise :std/supervisor-intensity-exceeded _ -> true
end

[ok1, ok2, ok3, ok4]
"#,
        )
        .expect("std.supervisor OTP suite must pass");
    assert_eq!(sup_checks, vec![true, true, true, true]);

    // Verify `Session` incremental loading of `std.concurrency` followed by `std.supervisor`
    // preserves already-loaded `std.concurrency` cleanly.
    let mut sess = Session::with_prelude().unwrap();
    sess.eval_str("use std.concurrency.{ scope }").unwrap();
    let s_res = sess
        .eval_str(
            r#"
use std.supervisor.{ supervise, default-opts, child-spec }
r = supervise default-opts [child-spec "one" Temporary (_ -> 7)]
map-get "one" r.results
"#,
        )
        .expect("Session must load std.supervisor cleanly after std.concurrency");
    assert_eq!(
        s_res,
        Data::label("Some", Data::label("Child-Ok", Data::Integer(7)))
    );
}

#[test]
fn wave13a2_soundness_patch_crit1_to_5_high1_2_4_and_dup_can_regressions() {
    use kikkoscript::{typecheck_with_prelude, Host, Source};

    let assert_rejects = |label: &str, code: &str| {
        assert!(
            typecheck_with_prelude(Source::source(code)).is_err(),
            "Wave 13A.2 soundness check `{}` must be rejected statically",
            label
        );
    };

    // --- CRIT-1: `k.resume` preserves `outer_eff`, and `std.concurrency` stays `..e` polymorphic ---
    assert_rejects(
        "CRIT-1a: k.resume cannot drop outer_eff into pure can () callback",
        r#"
effect Ask
effect Boom
run-pure :: (Int -> Int can ()) -> Int
run-pure = f -> f 1
handle do
    x = Ask ()
    Boom ()
    x
end with k do
    | Ask () -> run-pure k.resume
end
"#,
    );

    assert_rejects(
        "CRIT-1b: forked task effects cannot escape scope as pure can ()",
        r#"
use std.concurrency.{ scope, fork, await }
effect Ask
run-scoped :: () -> Int can Condition
run-scoped = () -> scope (s -> do
    t = fork s (-> Ask ())
    await s t
end)
"#,
    );

    let crit1_pos: (i64, i64, i64, i64) = Host::sandbox(500_000)
        .eval_str_as(
            r#"
use std.concurrency.{ scope, sub-scope, fork, await, yield }
effect Ask-A
effect Ask-B
effect Outer

;; Effectful forked tasks inside scope & sub-scope across yield/await
r1 = handle do
    scope (s -> do
        t1 = fork s (-> do
            a = Ask-A ()
            yield s
            a + 10
        end)
        t2 = fork s (-> sub-scope s (sub -> do
            b = fork sub (-> Ask-A () + 20)
            await sub b
        end))
        await s t1 + await s t2
    end)
end with k do
    | Ask-A () -> k.resume 6
end

;; Distinct independent `scope` calls stay polymorphic over different effect rows
r2 = handle do
    scope (s -> do
        t = fork s (-> Ask-B ())
        await s t
    end)
end with k do
    | Ask-B () -> k.resume 7
end

;; Nested `scope` inside a forked task compiles and runs cleanly
r3 = scope (outer -> do
    t = fork outer (-> scope (inner -> do
        u = fork inner (-> 21)
        await inner u + 21
    end))
    await outer t
end)

;; Handling an outer effect inside a `handle` arm over `k.resume`
effect Inner
r4 = handle do
    x = Inner ()
    Outer () + x
end with k do
    | Inner () -> handle (k.resume 40) with k2 do
        | Outer () -> k2.resume 2
    end
end

(r1, r2, r3, r4)
"#,
        )
        .expect("CRIT-1 positive controls must pass");
    assert_eq!(crit1_pos, (42, 7, 42, 42));

    // --- CRIT-2: `k.decline` propagates `outer_eff`, `has-restart`/curried `restart` are pure ---
    assert_rejects(
        "CRIT-2a: k.decline cannot execute inside pure can () function",
        r#"
effect Ask
run-pure :: (() -> Int can ()) -> Int
run-pure = f -> f ()
handle do
    Ask ()
end with k do
    | Ask () -> run-pure k.decline
end
"#,
    );

    let crit2_pos: (i64, bool, i64) = Host::sandbox(200_000)
        .eval_str_as(
            r#"
effect Ask

;; Open-row handler using `k.decline ()` propagates `Ask` without effect-row cycle
pass-odd :: (() -> Int can (Ask, ..e)) -> Int can (Ask, ..e)
pass-odd = thunk -> handle (thunk ()) with k do
    | Ask n if n mod 2 == 0 -> k.resume (n * 10)
    | Ask _ -> k.decline ()
end

declined-res = handle do
    pass-odd (-> Ask 2 + Ask 3)
end with k do
    | Ask n -> k.resume (n + 100)
end

;; `has-restart` and partially applied `restart` / `try-restart` are pure `can ()`
check-pure-has :: (Keyword -> Bool can ()) -> Bool can ()
check-pure-has = f -> f :use-value

curried-ok = handle do
    restart do
        raise :demo/need 1
    end with do
        | :use-value v -> if is-int v do v else 0 end
    end
end with k do
    | raise :demo/need _ -> do
        has-it = check-pure-has k.has-restart
        invoke-uv :: (Int -> Int can Condition) = k.restart :use-value
        if has-it do invoke-uv 99 else 0 end
    end
end

has-flag = handle do
    restart do
        raise :demo/need 1
    end with do
        | :use-value v -> if is-bool v do v else false end
    end
end with k do
    | raise :demo/need _ -> check-pure-has k.has-restart
end

(declined-res, has-flag, curried-ok)
"#,
        )
        .expect("CRIT-2 positive controls must pass");
    assert_eq!(crit2_pos, (123, true, 99));

    // --- CRIT-3: `mut m = module do ... end` is not registered as a polymorphic module ---
    assert_rejects(
        "CRIT-3a: mut module binding cannot be used polymorphically at Int and String",
        r#"
mut m = module do
    @pub { id }
    id = x -> x
end
(m.id 1, m.id "oops")
"#,
    );

    assert_rejects(
        "CRIT-3b: mut module binding reassignment cannot forge Int -> String unsafeCoerce",
        r#"
mut m = module do
    @pub { f }
    f = x -> x
end
m := module do
    @pub { f }
    f = (n :: Int) -> n + 1
end
m.f "boom"
"#,
    );

    assert_rejects(
        "CRIT-3c: `use m.{ Pos }` rejected on mutable module binding",
        r#"
mut m = module do
    @pub { Pos }
    type Pos = Int where n -> n > 0
end
use m.{ Pos }
x :: Pos = 1
x
"#,
    );

    // --- CRIT-4a/b/c: `raise` omits `resume`; `raise`/`warn` payloads have Top `not Never` ---
    assert_rejects(
        "CRIT-4a: on-raise handle omits .resume",
        r#"
do
    on-raise err do
        | :demo/err _ -> err.resume 1
    end
    raise :demo/err ()
end
"#,
    );

    assert_rejects(
        "CRIT-4a: handle | raise arm omits .resume",
        r#"
handle (raise :demo/err ()) with k do
    | raise :demo/err _ -> k.resume 1
end
"#,
    );

    assert_rejects(
        "CRIT-4b: raise payload cannot be used as Int without narrowing",
        r#"
do
    on-raise do
        | :demo/bad x -> x + 1
    end
    raise :demo/bad "not-an-int"
end
"#,
    );

    assert_rejects(
        "CRIT-4c: warn payload cannot be used as Int without narrowing",
        r#"
do
    on-warn w do
        | :demo/w x -> do
            _ = x + 1
            w.resume ()
        end
    end
    warn :demo/w "not-an-int"
end
"#,
    );

    assert_rejects(
        "CRIT-4b: ADT pattern cannot match Top raise payload",
        r#"
do
    on-raise do
        | :demo/bad (Some x) -> x + 1
    end
    raise :demo/bad 1
end
"#,
    );

    assert_rejects(
        "CRIT-4b: nominal record pattern cannot match Top raise payload",
        r#"
record Fake-Secret = { raw :: String }
do
    on-raise do
        | :demo/leak (Fake-Secret { raw }) -> raw
    end
    raise :demo/leak 1
end
"#,
    );

    assert_rejects(
        "CRIT-4b: non-Top typed pattern cannot narrow Top raise payload",
        r#"
do
    on-raise do
        | :demo/bad (x :: Int) -> x + 1
    end
    raise :demo/bad "boom"
end
"#,
    );

    let crit4_opaque_sealed: bool = Host::sandbox(200_000)
        .eval_str_as(
            r#"
vault = module do
    @pub { Token, make }
    opaque record Token = { raw :: String }
    make = s -> Token { raw = s }
end

;; Opaque record raised as condition payload remains sealed (`is-record` returns false)
do
    on-raise do
        | :vault/leak v -> not (is-record v)
    end
    raise :vault/leak (vault.make "top-secret")
    false
end
"#,
        )
        .expect("opaque record raised via condition must stay sealed");
    assert!(crit4_opaque_sealed);

    // --- CRIT-5: `on-restart` payload is `not Never`, scalar `:use-value` runtime-checked, non-scalar non-restartable ---
    assert_rejects(
        "CRIT-5a: on-restart cannot coerce untyped payload to Int",
        r#"
bad :: Int = restart (raise :demo/x ()) with do
    | :use-value v -> v
end
bad
"#,
    );

    assert_rejects(
        "CRIT-5b: with-default cannot coerce String fallback into List[Int] element",
        r#"
x :: Int = with-default "not-an-int" (-> first [])
x
"#,
    );

    let crit5_contracts: (i64, Vec<bool>) = Host::sandbox(300_000)
        .eval_str_as(
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
type Tag = String where s -> str-len s > 0
type Pos-Fn = Int -> Int where f -> f 1 > 0
record Box-Rec = { n :: Int } where b -> b.n > 0
type Non-Empty = List[Int] where xs -> count xs > 0

vault = module do
    @pub { Safe-Port, make }
    opaque record Safe-Port = { p :: Int } where r -> r.p >= 1 and r.p <= 65535
    make = p -> Safe-Port { p = p }
end

;; Valid scalar `:use-value` recovers cleanly
ok-scalar = do
    on-raise err do
        | :std/contract-failed _ -> err.restart :use-value 443
    end
    x :: Port = 0
    x
end

;; Wrong-typed scalar `:use-value` ("bad" for Int Port) is rejected with `:std/contract-failed`
mut wrong-scalar-rejected = false
_ = do
    on-raise err do
        | :std/contract-failed _ -> do
            if not wrong-scalar-rejected do
                wrong-scalar-rejected := true
                err.restart :use-value "not-an-int"
            else
                1
            end
        end
    end
    x :: Port = 0
    x
end

;; Wrong-typed String `:use-value` (123 for String Tag) is rejected cleanly
mut wrong-str-rejected = false
_ = do
    on-raise err do
        | :std/contract-failed _ -> do
            if not wrong-str-rejected do
                wrong-str-rejected := true
                err.restart :use-value 123
            else
                "ok"
            end
        end
    end
    t :: Tag = ""
    t
end

;; Non-scalar contracts (function, record, opaque record, list) MUST NOT offer `:use-value`
fn-no-restart = do
    on-raise err do
        | :std/contract-failed _ -> not (err.has-restart :use-value)
    end
    f :: Pos-Fn = (n -> n - 5)
    _ = f
    false
end

rec-no-restart = do
    on-raise err do
        | :std/contract-failed _ -> not (err.has-restart :use-value)
    end
    _ = Box-Rec { n = 0 }
    false
end

opaque-no-restart = do
    on-raise err do
        | :std/contract-failed _ -> not (err.has-restart :use-value)
    end
    _ = vault.make 0
    false
end

list-no-restart = do
    on-raise err do
        | :std/contract-failed _ -> not (err.has-restart :use-value)
    end
    xs :: Non-Empty = []
    _ = xs
    false
end

;; `str-byte-slice` rejects non-String `:use-value` replacement
mut slice-bad-rejected = false
_ = do
    on-raise err do
        | :std/invalid-utf8-boundary _ -> do
            if not slice-bad-rejected do
                slice-bad-rejected := true
                err.restart :use-value 999
            else
                "safe"
            end
        end
    end
    str-byte-slice 0 99 "hi"
end

(ok-scalar, [wrong-scalar-rejected and wrong-str-rejected, fn-no-restart, rec-no-restart, opaque-no-restart, list-no-restart, slice-bad-rejected])
"#,
        )
        .expect("CRIT-5 contract restart soundness controls must pass");
    assert_eq!(crit5_contracts, (443, vec![true; 6]));

    // --- HIGH-1: `is_non_expansive` guards all 5 forms & `ScopedModule::is_pure_init` ---
    assert_rejects(
        "HIGH-1a: contracted TypeAscribe is expansive (monomorphic)",
        r#"
type Any-Opt[a] = Option[a] where _ -> true
x = None :: Any-Opt[_]
(x :: Option[Int], x :: Option[String])
"#,
    );

    assert_rejects(
        "HIGH-1b: contracted NominalRecord is expansive (monomorphic)",
        r#"
record Box[a] = { v :: Option[a] } where _ -> true
b = Box { v = None }
(b :: Box[Int], b :: Box[String])
"#,
    );

    assert_rejects(
        "HIGH-1c: contracted NominalRecordUpdate is expansive (monomorphic)",
        r#"
record Box[a] = { v :: Option[a] } where _ -> true
b0 = Box { v = None }
b1 = Box { ..b0, v = None }
(b1 :: Box[Int], b1 :: Box[String])
"#,
    );

    assert_rejects(
        "HIGH-1d: contracted ADT ctor call is expansive (monomorphic)",
        r#"
type Any-Opt[a] = Option[a] where _ -> true
type Wrap[a] = | Wrap (Any-Opt[a])
w = Wrap None
(w :: Wrap[Int], w :: Wrap[String])
"#,
    );

    assert_rejects(
        "HIGH-1e: block with refutable pattern assign is expansive (monomorphic)",
        r#"
x = do
    Some _ = Some 1
    None
end
(x :: Option[Int], x :: Option[String])
"#,
    );

    assert_rejects(
        "HIGH-1f: effectful mod body is not pure_init (cannot generalize)",
        r#"
effect Ping
m = module do
    @pub { x }
    x = Ping ()
end
(m.x :: Option[Int], m.x :: Option[String])
"#,
    );

    {
        use kikkoscript::{compile_module_with_prelude_cache, Module, ModuleCache};
        let contracted_dep = Module::from_parts(
            Source::named(
                "@pub { Pos, p }\ntype Pos = Int where n -> n > 0\np :: Pos = 1\n",
                "contracted_init.kk",
            ),
            Vec::new(),
        )
        .with_name("contracted_init");
        let pure_dep = Module::from_parts(
            Source::named("@pub { id }\nid = x -> x\n", "pure_init.kk"),
            Vec::new(),
        )
        .with_name("pure_init");
        let root = Module::from_parts(
            Source::named(
                "use contracted_init.{ p }\nuse pure_init.{ id }\nid p\n",
                "main.kk",
            ),
            vec![contracted_dep, pure_dep],
        );
        let mut cache = ModuleCache::new();
        compile_module_with_prelude_cache(&root, &mut cache)
            .expect("separate-compilation module with contracted init must compile");
        let c_iface = cache
            .values()
            .find(|m| m.interface.canonical_name == "contracted_init")
            .expect("contracted_init cached");
        assert!(
            !c_iface.interface.is_pure_init,
            "module with contracted top-level binding must have is_pure_init == false"
        );
        let p_iface = cache
            .values()
            .find(|m| m.interface.canonical_name == "pure_init")
            .expect("pure_init cached");
        assert!(
            p_iface.interface.is_pure_init,
            "pure module must have is_pure_init == true"
        );

        // End-to-end `prune_unused_pure_deps` check: an unused dependency with a
        // failing contracted top-level binding (`bad :: Pos = 0`, `TypeAscribe`, or
        // contracted `NominalRecord`) MUST NOT be pruned even when root references
        // zero runtime bindings from it; executing root must raise `:std/contract-failed`.
        let unused_contracted_cases = [
            (
                "bad_binding",
                "@pub { Pos, bad }\ntype Pos = Int where n -> n > 0\nbad :: Pos = 0\n",
            ),
            (
                "bad_ascribe",
                "@pub { Pos, bad }\ntype Pos = Int where n -> n > 0\nbad = 0 :: Pos\n",
            ),
            (
                "bad_nom_rec",
                "@pub { Pos-Rec, bad }\nrecord Pos-Rec = { n :: Int } where r -> r.n > 0\nbad = Pos-Rec { n = 0 }\n",
            ),
        ];
        for (mod_name, dep_src) in unused_contracted_cases {
            let dep_file = format!("{}.kk", mod_name);
            let dep = Module::from_parts(Source::named(dep_src, &dep_file), Vec::new())
                .with_name(mod_name);
            let root_src = format!("use {}\n42\n", mod_name);
            let root_unused = Module::from_parts(Source::named(&root_src, "main.kk"), vec![dep]);
            let mut host = Host::sandbox(300_000);
            let bc = host
                .compile_module_bytecode(&root_unused)
                .expect("root importing unused contracted dep must compile");
            let err = host
                .run_bytecode(bc)
                .expect_err(&format!(
                    "prune_unused_pure_deps must NOT prune unused contracted dep `{}`",
                    mod_name
                ));
            match err {
                HostError::Runtime(trace) => {
                    assert_eq!(trace.kind(), "Condition", "got: {}", trace);
                    assert!(
                        trace.to_string().contains(":std/contract-failed"),
                        "expected :std/contract-failed for unused contracted dep `{}`, got: {}",
                        mod_name,
                        trace
                    );
                }
                other => panic!(
                    "expected runtime Condition for unused contracted dep `{}`, got: {:?}",
                    mod_name, other
                ),
            }
        }

        // Positive control: an unused pure dependency compiles and runs cleanly.
        let unused_pure_dep = Module::from_parts(
            Source::named("@pub { ok }\nok = 1\n", "unused_pure.kk"),
            Vec::new(),
        )
        .with_name("unused_pure");
        let root_unused_pure = Module::from_parts(
            Source::named("use unused_pure\n42\n", "main.kk"),
            vec![unused_pure_dep],
        );
        let mut host = Host::sandbox(300_000);
        let bc = host
            .compile_module_bytecode(&root_unused_pure)
            .expect("root importing unused pure dep must compile");
        assert_eq!(host.run_bytecode(bc).unwrap(), Data::Integer(42));
    }

    assert_rejects(
        "HIGH-1g: mod body with local mut cell cannot generalize via is_pure_init",
        r#"
m = module do
    @pub { get, set }
    mut cell = None
    set = x -> cell := Some x
    get = () -> cell
end
m.set 42
bad :: Option[String] = m.get ()
bad
"#,
    );

    // --- HIGH-2: `mut_sym_contracts` for forward `mut` and outer/inner `as` aliases ---
    let high2_res: Vec<bool> = Host::sandbox(300_000)
        .eval_str_as(
            r#"
type Port = Int where p -> p >= 1 and p <= 65535
type Non-Empty = List[Int] where xs -> count xs > 0

;; 1. Forward-referenced `mut` binding (read before declaration, then mutated directly and via closure)
fwd-caught = do
    on-raise do
        | :std/contract-failed _ -> true
    end
    do
        read-p = () -> p
        mut p :: Port = 8080
        set-p = v -> p := v
        _ = read-p ()
        set-p 443
        if read-p () != 443 do
            false
        else
            set-p 99999
            false
        end
    end
end

;; 2. Outer `as` alias: `mut (x :: Port) as y = 8080`
mut (x1 :: Port) as y1 = 8080
x1 := 80
y1 := 443
outer-valid-ok = x1 == 80 and y1 == 443
outer-x-caught = do
    on-raise do | :std/contract-failed _ -> true end
    x1 := 0
    false
end
outer-y-caught = do
    on-raise do | :std/contract-failed _ -> true end
    y1 := 70000
    false
end

;; 3. Inner `as` alias: `mut (x as y) :: Port = 8080`
mut (x2 as y2) :: Port = 8080
x2 := 80
y2 := 443
inner-valid-ok = x2 == 80 and y2 == 443
inner-x-caught = do
    on-raise do | :std/contract-failed _ -> true end
    x2 := 0
    false
end
inner-y-caught = do
    on-raise do | :std/contract-failed _ -> true end
    y2 := 70000
    false
end

;; 4. Compound patterns with `as` aliases: `mut ([a, ..rest] :: Non-Empty) as xs`,
;;    fixed-length `mut ([a, b] :: Non-Empty) as xs2`, and inner `mut ([a, b] as xs3) :: Non-Empty`
mut ([a, ..rest] :: Non-Empty) as xs = [1, 2]
compound-alias-caught = do
    on-raise do | :std/contract-failed _ -> true end
    xs := []
    false
end

mut ([fa, fb] :: Non-Empty) as xs2 = [1, 2]
xs2 := [3, 4]
fixed-outer-valid = xs2 == [3, 4]
fixed-outer-caught = do
    on-raise do | :std/contract-failed _ -> true end
    xs2 := []
    false
end

mut ([ia, ib] as xs3) :: Non-Empty = [1, 2]
xs3 := [5, 6]
fixed-inner-valid = xs3 == [5, 6]
fixed-inner-caught = do
    on-raise do | :std/contract-failed _ -> true end
    xs3 := []
    false
end

[
    fwd-caught,
    outer-valid-ok,
    outer-x-caught,
    outer-y-caught,
    inner-valid-ok,
    inner-x-caught,
    inner-y-caught,
    compound-alias-caught,
    fixed-outer-valid,
    fixed-outer-caught,
    fixed-inner-valid,
    fixed-inner-caught,
]
"#,
        )
        .expect("HIGH-2 forward mut & as-alias contract tests must pass");
    assert_eq!(high2_res, vec![true; 12]);

    // --- HIGH-4: phantom-parameterized ADTs & records are invariant, recursive covariant ADT stays covariant ---
    assert_rejects(
        "HIGH-4a: phantom-parameterized ADT cannot coerce Tag[Int] to Tag[Int | String]",
        r#"
type Tag[a] = | Tag Int
t :: Tag[Int] = Tag 1
t2 :: Tag[Int | String] = t
t2
"#,
    );

    assert_rejects(
        "HIGH-4b: phantom-parameterized ADT cannot coerce Brand[Int] to Brand[String]",
        r#"
type Brand[a] = | Brand Int
b :: Brand[Int] = Brand 1
b2 :: Brand[String] = b
b2
"#,
    );

    assert_rejects(
        "HIGH-4c: phantom-parameterized ADT cannot coerce Brand[Int | String] to Brand[Int]",
        r#"
type Brand[a] = | Brand Int
b :: Brand[Int | String] = Brand 1
b2 :: Brand[Int] = b
b2
"#,
    );

    assert_rejects(
        "HIGH-4d: phantom-parameterized nominal record cannot coerce Brand-Rec[Int] to Brand-Rec[String]",
        r#"
record Brand-Rec[a] = { raw :: Int }
b :: Brand-Rec[Int] = Brand-Rec { raw = 1 }
b2 :: Brand-Rec[String] = b
b2
"#,
    );

    assert_rejects(
        "HIGH-4e: phantom-parameterized nominal record cannot coerce Brand-Rec[Int] to Brand-Rec[Int | String]",
        r#"
record Brand-Rec[a] = { raw :: Int }
b :: Brand-Rec[Int] = Brand-Rec { raw = 1 }
b2 :: Brand-Rec[Int | String] = b
b2
"#,
    );

    assert_rejects(
        "HIGH-4f: phantom-parameterized opaque record cannot coerce Brand-Op[Int] to Brand-Op[String]",
        r#"
opaque record Brand-Op[a] = { raw :: Int }
b :: Brand-Op[Int] = Brand-Op { raw = 1 }
b2 :: Brand-Op[String] = b
b2
"#,
    );

    let high4_cov_ok: bool = Host::sandbox(200_000)
        .eval_str_as(
            r#"
type Box-List[a] =
    | B-Nil
    | B-Cons (a, Box-List[a])
xs :: Box-List[Int] = B-Cons (1, B-Nil)
ys :: Box-List[Int | String] = xs
match ys do
    | B-Cons (1, B-Nil) -> true
    | _ -> false
end
"#,
        )
        .expect("HIGH-4 recursive covariant ADT must remain covariant");
    assert!(high4_cov_ok);

    // --- Item 8: duplicate `can` effect clause rejected ---
    assert_rejects(
        "Item-8: duplicate `can` clause on function type annotation rejected",
        r#"
effect E1
effect E2
f :: Int -> Int can E1 can E2
f = x -> x
f 1
"#,
    );
}

#[test]
fn wave13a2_high3b_read_only_loadcap_aliases_and_empty_par_bypasses() {
    use kikkoscript::{
        common::{
            lambda::{Captured, Lambda},
            opcode::Opcode,
            Closure, Data, HostFnHandle,
        },
        Host, HostError,
    };
    use std::sync::Arc;

    // 1. Read-only `LoadCap` sibling closure aliasing a `mut` cell with a NEVER-CALLED
    //    writer sibling must be rejected by `std.par.{map, filter, flat-map}`
    //    (both non-empty and empty inputs).
    let sibling_par_calls = [
        ("map non-empty", "reader = _ -> x\npar.map reader [1, 2, 3]"),
        ("map empty", "reader = _ -> x\npar.map reader []"),
        ("filter empty", "reader = _ -> x == 0\npar.filter reader []"),
        ("flat-map empty", "reader = _ -> [x]\npar.flat-map reader []"),
    ];
    for (label, call_snippet) in sibling_par_calls {
        let src = format!(
            r#"
use std.par as par
mut x = 0
_writer = v -> do
    x := v
    x
end
{}
"#,
            call_snippet
        );
        let err = Host::sandbox(200_000)
            .with_par()
            .eval_str(&src)
            .expect_err(&format!(
                "read-only LoadCap sibling with uncalled writer must fail on {}",
                label
            ));
        assert!(
            err.to_string().contains("mut") || err.to_string().contains("Concurrency"),
            "unexpected error for sibling alias on {}: {}",
            label,
            err
        );
    }

    // 2. Read-only `LoadCap` closure where the defining frame mutates `x` (both before and
    //    after `std.par.map`) must be rejected.
    let frame_mut_after = r#"
use std.par as par
mut x = 0
reader = _ -> x
res = par.map reader [1, 2]
x := 99
res
"#;
    assert!(
        Host::sandbox(200_000)
            .with_par()
            .eval_str(frame_mut_after)
            .is_err(),
        "defining-frame mutation after par.map must taint reader cell upfront"
    );

    let frame_mut_before = r#"
use std.par as par
mut x = 0
reader = _ -> x
x := 99
par.map reader [1, 2]
"#;
    assert!(
        Host::sandbox(200_000)
            .with_par()
            .eval_str(frame_mut_before)
            .is_err(),
        "defining-frame mutation before par.map must taint reader cell"
    );

    // 3. Read-only `LoadCap` alias smuggled inside `items` (and across a 2-hop factory)
    //    must be rejected.
    let smuggled_in_items = r#"
use std.par as par
make = () -> do
    mut x = 0
    mid = () -> do
        reader = () -> x
        writer = v -> do
            x := v
            x
        end
        (reader, writer)
    end
    mid ()
end
(r, _w) = make ()
par.map (f -> f ()) [r, r]
"#;
    assert!(
        Host::sandbox(200_000)
            .with_par()
            .eval_str(smuggled_in_items)
            .is_err(),
        "2-hop read-only alias smuggled in items must be rejected"
    );

    // 4. `Host::par_call` rejects read-only `LoadCap` aliases on BOTH non-empty and empty inputs,
    //    and preserves `UpvalueCell::is_mutable()` across `EffectTrace` snapshot/freeze.
    let mut host = Host::sandbox(200_000).with_par();
    let reader_val = host
        .eval_str(
            r#"
mut x = 7
reader = n -> x + n
_writer = v -> do
    x := v
    x
end
reader
"#,
        )
        .expect("evaluate reader closure");
    assert!(
        host.par_call::<i64, i64>(&reader_val, vec![1, 2]).is_err(),
        "Host::par_call must reject read-only alias of mutable upvalue on non-empty input"
    );
    assert!(
        host.par_call::<i64, i64>(&reader_val, Vec::new()).is_err(),
        "Host::par_call must reject read-only alias of mutable upvalue on empty input"
    );

    // Freeze `reader_val` through an EffectTrace record/replay snapshot and verify the
    // cloned cell retains `is_mutable() == true`.
    struct InspectClosure(Data);
    impl kikkoscript::Inject for InspectClosure {
        fn serialize(val: Self) -> Data {
            val.0
        }
        fn deserialize(data: Data) -> Option<Self> {
            Some(InspectClosure(data))
        }
        fn ty() -> kikkoscript::Ty {
            <Data as kikkoscript::Inject>::ty()
        }
    }
    impl kikkoscript::EffectType for InspectClosure {
        const NAME: &'static str = "Inspect-Closure";
    }
    let mut rec_host =
        Host::sandbox(200_000).on_effect(|_req: InspectClosure| Ok(()));
    let bc = rec_host
        .compile_bytecode(kikkoscript::Source::source(
            r#"
effect Inspect-Closure
mut x = 10
reader = n -> x + n
_writer = v -> do
    x := v
    x
end
Inspect-Closure reader
"#,
        ))
        .expect("compile trace script with reader closure");
    let (_val, trace) = rec_host
        .run_bytecode_recorded(bc)
        .expect("record trace with reader closure");
    let frozen_reader = trace.events[0].payload.clone();
    assert!(
        host.par_call::<i64, i64>(&frozen_reader, vec![1]).is_err(),
        "EffectTrace frozen snapshot must preserve UpvalueCell mutability flag"
    );

    // 5. Empty-input bypass closure across `std.par.{map, filter, flat-map}` and `Host::par_call`.
    let par_empty_bypasses = [
        "use std.par as par\nmut acc = 0\npar.map (x -> do acc := acc + x\n x end) []",
        "use std.par as par\nmut acc = 0\npar.filter (x -> do acc := acc + x\n true end) []",
        "use std.par as par\nmut acc = 0\npar.flat-map (x -> do acc := acc + x\n [x] end) []",
    ];
    for code in par_empty_bypasses {
        assert!(
            Host::sandbox(200_000).with_par().eval_str(code).is_err(),
            "empty-list std.par call must still reject mutating callback: {}",
            code
        );
    }

    let impure_hf = Data::HostFn(HostFnHandle::new_impure("impure_empty", Ok));
    assert!(
        host.par_call::<i64, i64>(&impure_hf, Vec::new()).is_err(),
        "Host::par_call must reject impure HostFn on empty input"
    );
    assert!(
        matches!(
            host.par_call::<i64, i64>(&Data::Integer(42), Vec::new()),
            Err(HostError::TypeMismatch(_))
        ),
        "Host::par_call must reject non-callable on empty input"
    );
    let mut bad_lam = Lambda::with_arity(1);
    bad_lam.captures.push(Captured::Local(0));
    bad_lam.emit(Opcode::Return);
    bad_lam.emit_u16(0);
    // Missing capture slot in closure (0 != 1) must fail bytecode verification even on empty input.
    let bad_closure = Data::Closure(Box::new(Closure::wrap(Arc::new(bad_lam))));
    assert!(
        host.par_call::<i64, i64>(&bad_closure, Vec::new()).is_err(),
        "Host::par_call must verify closure bytecode even on empty input"
    );

    // 6. Pure controls: pure recursive closures, mutually recursive closures, Or-pattern
    //    bindings, and empty inputs on pure callables must all succeed.
    let pure_ok: (Vec<i64>, Vec<bool>, Vec<i64>, Vec<i64>) = Host::sandbox(200_000)
        .with_par()
        .eval_str_as(
            r#"
use std.par as par

fact = n -> if n <= 1 do 1 else n * fact (n - 1) end
even = n -> if n == 0 do true else odd (n - 1) end
odd = n -> if n == 0 do false else even (n - 1) end

or-res = match Ok 10 do
    | Ok v | Err v -> par.map (x -> x + v) [1, 2, 3]
end

empty-res = par.map (x -> x + 1) []

(par.map fact [1, 2, 3, 4], par.map even [0, 1, 2, 3], or-res, empty-res)
"#,
        )
        .expect("pure recursive, mutually recursive, Or-pattern, and empty par.map must succeed");
    assert_eq!(pure_ok.0, vec![1, 2, 6, 24]);
    assert_eq!(pure_ok.1, vec![true, false, true, false]);
    assert_eq!(pure_ok.2, vec![11, 12, 13]);
    assert!(pure_ok.3.is_empty());

    let pure_fn = host.eval_str("x -> x + 1").unwrap();
    let empty_out: Vec<i64> = host.par_call(&pure_fn, Vec::<i64>::new()).unwrap();
    assert!(empty_out.is_empty());
}

#[test]
fn wave13a2_reflector_remediation_regressions() {
    use kikkoscript::{
        analyze_package_effects,
        common::{
            lambda::{Captured, Lambda},
            opcode::Opcode,
            Closure, Data, RecGroup, Upvalue,
        },
        compile_module_with_prelude_cache, Edition, Fiber, Host, Module, ModuleCache, Session,
        Source, MODULE_MUT_CAPABILITY,
    };
    use std::sync::Arc;

    let assert_rejects = |label: &str, code: &str| {
        let res = Host::sandbox(200_000).eval_str(code);
        assert!(
            res.is_err(),
            "{} must be rejected, but succeeded with {:?}",
            label,
            res
        );
    };

    // --- Must-Fix #1: dynamic_record_rows stays rigid across ModuleInterface and REPL Session ---
    {
        let leak_src = r#"
@pub { leak }
leak = v -> handle (raise v) with do
    | raise x -> if is-record x do Some x else None end
end
"#;
        let reexport_src = r#"
@pub { leak2 }
use leak_mod.{ leak }
leak2 = leak
"#;

        // 1a. Direct cross-module import rejects static field access `str-len r.a`.
        let bad_main = r#"
use leak_mod.{ leak }
record Sample = { a :: Int }
match leak (Sample { a = 1 }) do
    | Some r -> str-len r.a
    | None -> 0
end
"#;
        let bad_mod = Module::from_parts(
            Source::named(bad_main, "main.kk"),
            vec![Module::from_parts(
                Source::named(leak_src, "leak_mod.kk"),
                Vec::new(),
            )],
        );
        let mut cache = ModuleCache::new();
        let bad_err = compile_module_with_prelude_cache(&bad_mod, &mut cache)
            .expect_err("Must-Fix #1a: cross-module imported dynamic record row must reject `str-len r.a`");
        assert!(
            !bad_err.to_string().contains("Anonymous record literals"),
            "Must-Fix #1a failed for wrong reason: {}",
            bad_err
        );

        // 1b. Direct cross-module import still allows `record-to-map r`.
        let ok_main = r#"
use leak_mod.{ leak }
record Sample2 = { a :: Int, b :: String }
match leak (Sample2 { a = 1, b = "hi" }) do
    | Some r -> map-count (record-to-map r)
    | None -> 0
end
"#;
        let ok_mod = Module::from_parts(
            Source::named(ok_main, "main.kk"),
            vec![Module::from_parts(
                Source::named(leak_src, "leak_mod.kk"),
                Vec::new(),
            )],
        );
        let (closure, _) = compile_module_with_prelude_cache(&ok_mod, &mut cache)
            .expect("Must-Fix #1b: cross-module imported dynamic record row must allow record-to-map");
        let val = Fiber::init(closure)
            .with_step_budget(200_000)
            .eval()
            .expect("eval cross-module record-to-map");
        assert_eq!(val, Data::Integer(2));

        // 1c. 2-hop re-export preserves rigidity (`str-len r.a` rejected, `record-to-map r` allowed).
        let bad_reexp_mod = Module::from_parts(
            Source::named(
                r#"
use reexp.{ leak2 }
record Sample = { a :: Int }
match leak2 (Sample { a = 1 }) do
    | Some r -> str-len r.a
    | None -> 0
end
"#,
                "main.kk",
            ),
            vec![
                Module::from_parts(Source::named(leak_src, "leak_mod.kk"), Vec::new()),
                Module::from_parts(Source::named(reexport_src, "reexp.kk"), Vec::new()),
            ],
        );
        let bad_reexp_err = compile_module_with_prelude_cache(&bad_reexp_mod, &mut cache)
            .expect_err("Must-Fix #1c: 2-hop re-exported dynamic record row must reject `str-len r.a`");
        assert!(
            !bad_reexp_err.to_string().contains("Anonymous record literals"),
            "Must-Fix #1c failed for wrong reason: {}",
            bad_reexp_err
        );

        let ok_reexp_mod = Module::from_parts(
            Source::named(
                r#"
use reexp.{ leak2 }
record Sample = { a :: Int }
match leak2 (Sample { a = 1 }) do
    | Some r -> map-count (record-to-map r)
    | None -> 0
end
"#,
                "main.kk",
            ),
            vec![
                Module::from_parts(Source::named(leak_src, "leak_mod.kk"), Vec::new()),
                Module::from_parts(Source::named(reexport_src, "reexp.kk"), Vec::new()),
            ],
        );
        let (closure2, _) = compile_module_with_prelude_cache(&ok_reexp_mod, &mut cache)
            .expect("Must-Fix #1c: 2-hop re-exported dynamic record row must allow record-to-map");
        let val2 = Fiber::init(closure2)
            .with_step_budget(200_000)
            .eval()
            .expect("eval 2-hop re-exported record-to-map");
        assert_eq!(val2, Data::Integer(1));

        // 1d. REPL Session across turns rejects `str-len r.a` and allows `record-to-map r`.
        let mut sess = Session::with_prelude().expect("prelude session");
        sess.eval_str(
            r#"
record Sample2 = { a :: Int, b :: String }
leak = v -> handle (raise v) with do
    | raise x -> if is-record x do Some x else None end
end
"#,
        )
        .expect("define leak in REPL turn 1");
        let repl_bad_err = sess
            .eval_str(
                r#"
match leak (Sample2 { a = 1, b = "ok" }) do
    | Some r -> str-len r.a
    | None -> 0
end
"#,
            )
            .expect_err("Must-Fix #1d: REPL turn 2 must reject `str-len r.a` on dynamic record row");
        assert!(
            !repl_bad_err.to_string().contains("Anonymous record literals"),
            "Must-Fix #1d failed for wrong reason: {}",
            repl_bad_err
        );
        let repl_ok = sess
            .eval_str(
                r#"
match leak (Sample2 { a = 1, b = "ok" }) do
    | Some r -> map-count (record-to-map r)
    | None -> 0
end
"#,
            )
            .expect("Must-Fix #1d: REPL turn 2 must allow `record-to-map r`");
        assert_eq!(repl_ok, Data::Integer(2));

        // Monomorphic dynamic record value persisted into turn 3 also stays rigid.
        sess.eval_str(r#"r-opt = leak (Sample2 { a = 1, b = "ok" })"#)
            .expect("bind r-opt in REPL turn 3");
        let repl_bad_err2 = sess
            .eval_str(
                r#"
match r-opt do
    | Some r -> str-len r.a
    | None -> 0
end
"#,
            )
            .expect_err(
                "Must-Fix #1d: REPL turn 4 must reject `str-len r.a` on persisted Option[dynamic record]",
            );
        assert!(
            !repl_bad_err2.to_string().contains("Anonymous record literals"),
            "Must-Fix #1d turn 4 failed for wrong reason: {}",
            repl_bad_err2
        );
        let repl_ok2 = sess
            .eval_str(
                r#"
match r-opt do
    | Some r -> map-count (record-to-map r)
    | None -> 0
end
"#,
            )
            .expect("Must-Fix #1d: REPL turn 4 must allow `record-to-map r` on persisted value");
        assert_eq!(repl_ok2, Data::Integer(2));
    }

    // --- Must-Fix #2: phantom-wrapper variance propagation ---
    assert_rejects(
        "Must-Fix #2a: Boxed[Int] wrapping Brand[a] cannot coerce to Boxed[Int | String]",
        r#"
type Brand[a] = | Brand Int
type Boxed[a] = | Mk (a, Brand[a])
b :: Boxed[Int] = Mk (1, Brand 0)
b2 :: Boxed[Int | String] = b
b2
"#,
    );
    assert_rejects(
        "Must-Fix #2b: ContraBox[Int | String] wrapping Brand[a] cannot coerce to ContraBox[Int]",
        r#"
type Brand[a] = | Brand Int
type ContraBox[a] = | Mk (a -> Int, Brand[a])
cb :: ContraBox[Int | String] = Mk (_ -> 0, Brand 0)
cb2 :: ContraBox[Int] = cb
cb2
"#,
    );
    assert_rejects(
        "Must-Fix #2c: 2-hop phantom wrapper cannot coerce Boxed2[Int] to Boxed2[Int | String]",
        r#"
type Brand[a] = | Brand Int
type Wrap[a] = | Wrap Brand[a]
type Boxed2[a] = | Mk (a, Wrap[a])
b :: Boxed2[Int] = Mk (1, Wrap (Brand 0))
b2 :: Boxed2[Int | String] = b
b2
"#,
    );
    assert_rejects(
        "Must-Fix #2d: self-recursive type with phantom second param keeps second param invariant",
        r#"
type Self-Phantom[a, b] =
    | Sp-End a
    | Sp-Next (a, Self-Phantom[a, Int])
x :: Self-Phantom[Int, Int] = Sp-End 1
y :: Self-Phantom[Int, Int | String] = x
y
"#,
    );
    let self_phantom_cov_ok: bool = Host::sandbox(200_000)
        .eval_str_as(
            r#"
type Self-Phantom[a, b] =
    | Sp-End a
    | Sp-Next (a, Self-Phantom[a, Int])
x :: Self-Phantom[Int, Int] = Sp-End 1
y :: Self-Phantom[Int | String, Int] = x
match y do
    | Sp-End 1 -> true
    | _ -> false
end
"#,
        )
        .expect("Must-Fix #2d: covariant first parameter of Self-Phantom must stay covariant");
    assert!(self_phantom_cov_ok);

    // --- Must-Fix #3: compound-pattern `:=` atomic check-before-commit and per-site isolation ---
    {
        let atomic_res: Vec<i64> = Host::sandbox(300_000)
            .eval_str_as(
                r#"
type Port = Int where p -> p >= 1 and p <= 65535
type Even = Int where n -> n mod 2 == 0

;; 3a. Failing contract on first element must leave both `a` and `b` untouched.
mut a1 :: Port = 8080
mut b1 = 1
handle do
    (a1, b1) := (-1, 2)
end with do
    | raise _ -> ()
end

;; 3b. Failing contract on second element must also leave earlier `b2` untouched.
mut a2 :: Port = 8080
mut b2 = 1
handle do
    (b2, a2) := (2, -1)
end with do
    | raise _ -> ()
end

;; 3c. Scalar `:use-value` restart updates the temporary and commits both targets.
mut a3 :: Port = 8080
mut b3 = 1
handle do
    (a3, b3) := (-1, 2)
end with k do
    | raise :std/contract-failed _ -> k.restart :use-value 9090
end

[a1, b1, a2, b2, a3, b3]
"#,
            )
            .expect("Must-Fix #3a-c atomic compound assignment tests must pass");
        assert_eq!(atomic_res, vec![8080, 1, 8080, 1, 9090, 2]);

        let per_site_res: (i64, i64, bool) = Host::sandbox(300_000)
            .eval_str_as(
                r#"
type Port = Int where p -> p >= 1 and p <= 65535
type Even = Int where n -> n mod 2 == 0

;; 3d. Later `(a :: Even, b) := (8082, 2)` must not retro-inject `Even` into earlier `8081` init
;;     or into a later plain `(a, b) := (8083, 3)` reassignment.
mut (a :: Port, b) = (8081, 1)
(a :: Even, b) := (8082, 2)
(a, b) := (8083, 3)

odd-rejected = handle do
    (a :: Even, b) := (8085, 4)
    false
end with do
    | raise :std/contract-failed _ -> true
end

(a, b, odd-rejected)
"#,
            )
            .expect("Must-Fix #3d per-site compound contract isolation must pass");
        assert_eq!(per_site_res, (8083, 3, true));
    }

    // --- Must-Fix #4: forward-block generalization and block TypeDecl shadowing ---
    {
        // 4a. Block `TypeDecl` shadowing must not hide an earlier contract from `is_non_expansive`.
        assert_rejects(
            "Must-Fix #4a: shadowed TypeDecl in block cannot bypass value restriction for earlier contract",
            r#"
r = do
    type A = Int where x -> x > 0
    x :: A = 1
    type A = Int
    None
end
a :: Option[Int] = r
b :: Option[String] = r
(a, b)
"#,
        );

        let shadowed_contract_raised: bool = Host::sandbox(200_000)
            .eval_str_as(
                r#"
handle do
    type A = Int where x -> x > 0
    x :: A = -1
    type A = Int
    false
end with do
    | raise :std/contract-failed _ -> true
end
"#,
            )
            .expect("Must-Fix #4a runtime check");
        assert!(shadowed_contract_raised);

        // 4b. Forward-referenced binding with a `where` contract must not generalize.
        assert_rejects(
            "Must-Fix #4b: forward-referenced contracted binding must not generalize",
            r#"
type Always-Opt[a] = Option[a] where _ -> true
do
    _peek = () -> x
    x :: Always-Opt[_] = None
    a :: Option[Int] = x
    b :: Option[String] = x
    (a, b)
end
"#,
        );

        // 4c. Non-forward contracted binding inside a forward-referenced block must not generalize.
        assert_rejects(
            "Must-Fix #4c: non-forward contracted binding in forward block must not generalize",
            r#"
type Always-Opt[a] = Option[a] where _ -> true
do
    _peek = () -> y
    x :: Always-Opt[_] = None
    y = 1
    a :: Option[Int] = x
    b :: Option[String] = x
    (a, b)
end
"#,
        );

        // 4d. Forward-referenced binding referencing an impure module export must not generalize.
        assert_rejects(
            "Must-Fix #4d: forward-block binding referencing impure module export must not generalize",
            r#"
m = module do
    @pub { slot }
    mut c = 0
    slot = do
        c := c + 1
        None
    end
end
do
    _peek = () -> y
    x = m.slot
    y = 1
    a :: Option[Int] = x
    b :: Option[String] = x
    (a, b)
end
"#,
        );
    }

    // --- Must-Fix #5: nested scope inside cap_sym ScopedHandle reports Module-Mut ---
    {
        let cap_nested_cases = [
            (
                "nested non-cap handle inside cap handle",
                r#"
@pub { k-val }
effect Yield
type Step = | Done Int | Suspended (() -> Step)
make = () -> handle (handle do
    mut c = 0
    c := c + 1
    Yield ()
    Done c
end with do
    | raise _ -> Done 0
end) with k do
    | Yield () -> Suspended (() -> k.resume ())
end
k-val = make ()
"#,
            ),
            (
                "nested defer inside cap handle",
                r#"
@pub { k-val }
effect Yield
type Step = | Done Int | Suspended (() -> Step)
make = () -> handle do
    defer do
        mut c = 0
        c := c + 1
        ()
    end
    Yield ()
    Done 0
end with k do
    | Yield () -> Suspended (() -> k.resume ())
end
k-val = make ()
"#,
            ),
            (
                "nested restart inside cap handle",
                r#"
@pub { k-val }
effect Yield
type Step = | Done Int | Suspended (() -> Step)
make = () -> handle (restart do
    mut c = 0
    c := c + 1
    Yield ()
    Done c
end with do
    | :reset _ -> Done 0
end) with k do
    | Yield () -> Suspended (() -> k.resume ())
end
k-val = make ()
"#,
            ),
            (
                "nested lambda inside cap handle",
                r#"
@pub { k-val }
effect Yield
type Step = | Done Int | Suspended (() -> Step)
make = () -> handle (do
    inner = () -> do
        mut c = 0
        c := c + 1
        Yield ()
        Done c
    end
    inner ()
end) with k do
    | Yield () -> Suspended (() -> k.resume ())
end
k-val = make ()
"#,
            ),
        ];
        for (label, code) in cap_nested_cases {
            let m = Module::from_parts(Source::named(code, "dep/src/lib.kk"), Vec::new());
            let rep = analyze_package_effects(&m, Edition::E2026, true)
                .unwrap_or_else(|e| panic!("Must-Fix #5 ({}) failed to analyze: {}", label, e));
            assert!(
                rep.effect_names.contains(MODULE_MUT_CAPABILITY),
                "Must-Fix #5 ({}) must report Module-Mut, got: {:?}",
                label,
                rep.effect_names
            );
        }

        // Negative control: nested non-cap handle without an enclosing continuation-capturing
        // handle keeps a local non-escaping `mut` pure (no false-positive Module-Mut).
        let pure_nested = r#"
@pub { val }
make = () -> handle do
    mut c = 0
    c := c + 1
    c
end with do
    | raise _ -> 0
end
val = make ()
"#;
        let m_pure = Module::from_parts(Source::named(pure_nested, "dep/src/lib.kk"), Vec::new());
        let rep_pure = analyze_package_effects(&m_pure, Edition::E2026, true)
            .expect("Must-Fix #5 negative control failed to analyze");
        assert!(
            !rep_pure.effect_names.contains(MODULE_MUT_CAPABILITY),
            "Must-Fix #5 negative control must not falsely report Module-Mut, got: {:?}",
            rep_pure.effect_names
        );
    }

    // --- Must-Fix #6a & #6c: LambdaMutCache memory_budget & RecGroup mutability parity ---
    {
        use kikkoscript::{Effect, Fiber, ResumeSignal};

        // 6a. `LambdaMutCache` allocation in `is_current_local_mutated` charges `memory_budget`
        //     before allocating `Box<LambdaMutCache>` + `Arc<[bool]>`.
        let mut child_budget_lam = Lambda::with_arity(1);
        child_budget_lam.captures.push(Captured::Local(0));
        child_budget_lam.emit(Opcode::Del);
        child_budget_lam.emit(Opcode::LoadCap);
        child_budget_lam.emit_u16(0);
        child_budget_lam.emit(Opcode::Return);
        child_budget_lam.emit_u16(0);

        let mut parent_budget_lam = Lambda::empty();
        parent_budget_lam.decls = 1;
        let child_idx = parent_budget_lam.index_data(Data::Lambda(Arc::new(child_budget_lam))) as u16;
        let one_idx = parent_budget_lam.index_data(Data::Integer(1)) as u16;
        parent_budget_lam.emit(Opcode::Con);
        parent_budget_lam.emit_u16(one_idx);
        parent_budget_lam.emit(Opcode::Save);
        parent_budget_lam.emit_u16(0);
        parent_budget_lam.emit(Opcode::Con);
        parent_budget_lam.emit_u16(one_idx);
        parent_budget_lam.emit(Opcode::Save);
        parent_budget_lam.emit_u16(0);
        parent_budget_lam.emit(Opcode::Closure);
        parent_budget_lam.emit_u16(child_idx);
        let parent_arc = Arc::new(parent_budget_lam);
        let budget_err = Fiber::init(Closure::wrap(Arc::clone(&parent_arc)))
            .with_memory_budget(64)
            .with_step_budget(10_000)
            .eval()
            .expect_err("Must-Fix #6a: LambdaMutCache must fail tight 64-byte memory_budget");
        assert_eq!(budget_err.kind(), "Resource");
        Fiber::init(Closure::wrap(parent_arc))
            .with_memory_budget(64 * 1024)
            .with_step_budget(10_000)
            .eval()
            .expect("Must-Fix #6a: LambdaMutCache succeeds with adequate memory_budget");

        let host = Host::sandbox(200_000).with_par();

        // 6c-1. Overwriting a RecGroup slot via `RecGroup::store_stripped` marks it mutable,
        //       causing `Host::par_call` to reject any closure aliasing it.
        let group = RecGroup::new(1);
        let mut reader_lam = Lambda::with_arity(1);
        reader_lam.captures.push(Captured::Local(0));
        reader_lam.emit(Opcode::Del);
        reader_lam.emit(Opcode::LoadCap);
        reader_lam.emit_u16(0);
        reader_lam.emit(Opcode::Return);
        reader_lam.emit_u16(0);
        let mut reader_cl = Closure::wrap(Arc::new(reader_lam));
        reader_cl.captures.push(Upvalue::WeakGroup {
            group: Arc::downgrade(&group),
            group_id: group.id(),
            slot: 0,
        });
        reader_cl.retain_rec_group(Arc::clone(&group));

        // Initial fill (None -> Some) keeps RecGroup immutable.
        RecGroup::store_stripped(&group, 0, Data::Integer(7));
        assert!(!group.is_mutable());
        let reader_data = Data::Closure(Box::new(reader_cl));
        let ok_out: Vec<i64> = host
            .par_call(&reader_data, vec![1, 2])
            .expect("immutable RecGroup must remain allowed in Host::par_call");
        assert_eq!(ok_out, vec![7, 7]);

        // Overwrite (Some -> Some) marks RecGroup mutable and makes Host::par_call reject it.
        RecGroup::store_stripped(&group, 0, Data::Integer(9));
        assert!(group.is_mutable());
        assert!(
            host.par_call::<i64, i64>(&reader_data, vec![1, 2]).is_err(),
            "Must-Fix #6c: overwritten RecGroup must be rejected by Host::par_call"
        );

        // 6c-2. Mutating via `Upvalue::store` on `WeakGroup` also marks RecGroup mutable.
        let group2 = RecGroup::new(1);
        let weak_up = Upvalue::WeakGroup {
            group: Arc::downgrade(&group2),
            group_id: group2.id(),
            slot: 0,
        };
        weak_up.store(Data::Integer(1));
        assert!(group2.is_mutable());

        // 6c-3. Raw-bytecode `InitRecGroup` + `Closure` + dead/untaken second `Save 0` marks
        //       the RecGroup mutable statically during `Fiber::closure` even when only written
        //       once at runtime, so `Host::par_call` rejects the resulting closure.
        let mut raw_rec_child = Lambda::with_arity(1);
        raw_rec_child.captures.push(Captured::Local(0));
        raw_rec_child.emit(Opcode::Del);
        raw_rec_child.emit(Opcode::LoadCap);
        raw_rec_child.emit_u16(0);
        raw_rec_child.emit(Opcode::Del);
        let c_seven = raw_rec_child.index_data(Data::Integer(7)) as u16;
        raw_rec_child.emit(Opcode::Con);
        raw_rec_child.emit_u16(c_seven);
        raw_rec_child.emit(Opcode::Return);
        raw_rec_child.emit_u16(0);

        let mut raw_rec_parent = Lambda::empty();
        raw_rec_parent.decls = 1;
        let rc_idx = raw_rec_parent.index_data(Data::Lambda(Arc::new(raw_rec_child))) as u16;
        let false_idx = raw_rec_parent.index_data(Data::Boolean(false)) as u16;
        let int_idx = raw_rec_parent.index_data(Data::Integer(99)) as u16;
        raw_rec_parent.emit(Opcode::InitRecGroup);
        raw_rec_parent.emit_u16(1);
        raw_rec_parent.emit_u16(0);
        raw_rec_parent.emit(Opcode::Closure);
        raw_rec_parent.emit_u16(rc_idx);
        raw_rec_parent.emit(Opcode::Save);
        raw_rec_parent.emit_u16(0);
        raw_rec_parent.emit(Opcode::Load);
        raw_rec_parent.emit_u16(0);
        raw_rec_parent.emit(Opcode::Con);
        raw_rec_parent.emit_u16(false_idx);
        // JumpIfFalse over the untaken second Save 0 (Con 3 bytes + Save 3 bytes = 6 bytes).
        raw_rec_parent.emit(Opcode::JumpIfFalse);
        let skip_target = (raw_rec_parent.code.len() + 4 + 6) as u32;
        raw_rec_parent.emit_u32(skip_target);
        raw_rec_parent.emit(Opcode::Con);
        raw_rec_parent.emit_u16(int_idx);
        raw_rec_parent.emit(Opcode::Save);
        raw_rec_parent.emit_u16(0);
        raw_rec_parent.emit(Opcode::Copy);
        raw_rec_parent.emit(Opcode::Del);
        let static_tainted = Fiber::init(Closure::wrap(Arc::new(raw_rec_parent)))
            .with_step_budget(10_000)
            .eval()
            .expect("Must-Fix #6c-3: raw InitRecGroup bytecode must evaluate");
        assert!(
            host.par_call::<i64, i64>(&static_tainted, vec![1, 2]).is_err(),
            "Must-Fix #6c-3: statically mutated raw RecGroup closure must be rejected by Host::par_call"
        );

        // 6c-4. EffectTrace record + replay preserves `RecGroup::is_mutable()` via
        //       `get_or_alloc_group`, so a replayed mutable-RecGroup closure stays rejected.
        #[derive(Effect)]
        struct Fetch(());
        let reader_for_eff = reader_data.clone();
        let replay_src = "effect Fetch\nFetch ()";
        let (recorded_val, trace) = Host::sandbox(200_000)
            .on_effect_signal::<Fetch, _>(move |Fetch(()), _| {
                Ok(ResumeSignal::Value(reader_for_eff.clone()))
            })
            .eval_str_recorded(replay_src)
            .expect("Must-Fix #6c-4: recording mutable-RecGroup closure must succeed");
        let replayed_val = Host::sandbox(200_000)
            .replay_str(replay_src, &trace)
            .expect("Must-Fix #6c-4: replaying mutable-RecGroup closure must succeed");
        assert!(
            host.par_call::<i64, i64>(&recorded_val, vec![1, 2]).is_err()
                && host.par_call::<i64, i64>(&replayed_val, vec![1, 2]).is_err(),
            "Must-Fix #6c-4: EffectTrace replay must preserve RecGroup mutability flag"
        );
    }

    // --- Must-Fix #7: std.concurrency.scope abort cleanup ---
    {
        let (aborted, closed_rejected, leaked_scope): (bool, bool, Data) = Host::sandbox(500_000)
            .eval_str_as(
                r#"
use std.concurrency as c

effect Abort-Scope

mut leaked = None
aborted = handle do
    c.scope (s -> do
        leaked := Some s
        q = c.make-queue s 4
        t1 = c.fork s (-> do
            _sentinel = "ABORTED-SIG-WAITER-SENTINEL"
            _ = q.recv ()
            ()
        end)
        _t2 = c.fork s (-> do
            _sentinel = "ABORTED-TASK-WAITER-SENTINEL"
            _ = c.await s t1
            ()
        end)
        _t3 = c.fork s (-> do
            _sentinel = "ABORTED-READY-TASK-SENTINEL"
            c.yield s
            ()
        end)
        c.yield s
        c.yield s
        Abort-Scope ()
    end)
    false
end with do
    | Abort-Scope () -> true
end

closed-rejected = match leaked do
    | Some s -> handle do
        s.check ()
        false
    end with do
        | raise :std/scope-closed _ -> true
    end
    | None -> false
end

(aborted, closed-rejected, leaked)
"#,
            )
            .expect("Must-Fix #7 concurrency scope abort cleanup test must pass");
        assert_eq!((aborted, closed_rejected), (true, true));
        // Confirm leaked Scope-Handle retains no suspended continuations or aborted task sentinels.
        let mut stack = vec![leaked_scope];
        let mut visited_cells = std::collections::HashSet::new();
        while let Some(d) = stack.pop() {
            match d {
                Data::Continuation(_) => {
                    panic!("Must-Fix #7: leaked aborted Scope-Handle must not retain continuations");
                }
                Data::String(s) => {
                    assert!(
                        !s.contains("ABORTED-") || !s.contains("-SENTINEL"),
                        "Must-Fix #7: leaked aborted Scope-Handle retained task sentinel: {}",
                        s
                    );
                }
                Data::Record(rec) => {
                    for (_, v) in rec.iter() {
                        stack.push(v.clone());
                    }
                }
                Data::Label(lbl) => stack.push(lbl.1.clone()),
                Data::Tuple(xs) => stack.extend(xs.iter().cloned()),
                Data::List(xs) => stack.extend(xs.iter().cloned()),
                Data::Map(m) => {
                    for (k, v) in m.iter() {
                        stack.push(k.clone());
                        stack.push(v.clone());
                    }
                }
                Data::Closure(cl) => {
                    for up in &cl.captures {
                        let key = match up {
                            Upvalue::Strong(cell) => cell.id(),
                            Upvalue::WeakGroup { group_id, slot, .. } => {
                                group_id.wrapping_mul(31) ^ (*slot as u64)
                            }
                        };
                        if visited_cells.insert(key) {
                            if let Some(v) = up.load() {
                                stack.push(v);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

#[test]
fn wave13a2_audit_round1_remediation_regressions() {
    use kikkoscript::{
        common::{
            lambda::{Captured, Lambda},
            opcode::Opcode,
            Closure, Data, Upvalue, UpvalueCell,
        },
        Fiber, Host, VM_SLOT_SIZE,
    };
    use std::sync::Arc;

    // --- R1-B-C1: Forward-referenced nested `Pattern::Typed` must check every inner layer ---
    let c1_nested_mismatch = r#"
type Non-Empty-Str = String where (s -> str-len s > 0)
read-x = () -> x
x :: Int
x :: Non-Empty-Str = 1
read-x ()
"#;
    assert!(
        Host::sandbox(100_000).eval_str(c1_nested_mismatch).is_err(),
        "R1-B-C1: forward-referenced `x :: Int; x :: Non-Empty-Str = 1` must fail typechecking"
    );
    let c1_inline_nested = r#"
type Non-Empty-Str = String where (s -> str-len s > 0)
read-x = () -> x
(x :: Non-Empty-Str) :: Int = 1
read-x ()
"#;
    assert!(
        Host::sandbox(100_000).eval_str(c1_inline_nested).is_err(),
        "R1-B-C1: forward-referenced `(x :: Non-Empty-Str) :: Int = 1` must fail typechecking"
    );

    // --- R1-B-C2: `:use-value` must fail closed for narrowed types and mixed prefixes ---
    let c2_singleton_alias_exploit = r#"
type Big = Int where (n -> n > 10)
f :: 1 -> 1 can Condition
f = ((x :: Big) as a) -> a
handle (f 1) with k do
    | raise _ -> k.restart :use-value 99
end
"#;
    let c2_err = Host::sandbox(100_000)
        .eval_str(c2_singleton_alias_exploit)
        .expect_err("R1-B-C2: `:use-value 99` must NOT be offered when alias `a` has singleton type `1`");
    assert!(
        c2_err.to_string().contains("use-value")
            || c2_err.to_string().contains("restart")
            || c2_err.to_string().contains("contract-failed"),
        "unexpected R1-B-C2 error: {}",
        c2_err
    );

    let c2_mixed_prefix = r#"
type Lit-One = 1 where (n -> n == 1)
type Big = Int where (n -> n > 10)
f :: 1 -> Int can Condition
f = ((x :: Big) :: Lit-One) -> x
handle (f 1) with k do
    | raise _ -> k.restart :use-value 99
end
"#;
    assert!(
        Host::sandbox(100_000).eval_str(c2_mixed_prefix).is_err(),
        "R1-B-C2: mixed `[Lit-One(None), Big(Some(Int))]` prefix must fail closed without `:use-value`"
    );

    let c2_narrow_mut_reassign = r#"
type Big = Int where (n -> n > 10)
mut x :: 1 = 1
handle do
    (x :: Big) := 1
end with k do
    | raise _ -> k.restart :use-value 99
end
x
"#;
    assert!(
        Host::sandbox(100_000).eval_str(c2_narrow_mut_reassign).is_err(),
        "R1-B-C2: `(x :: Big) := 1` on `mut x :: 1` must fail closed without `:use-value`"
    );

    // Positive control: plain unrefined ground scalar contract still supports `:use-value`.
    let c2_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Pos = Int where (n -> n > 0)
handle do
    x :: Pos = -1
    x
end with k do
    | raise _ -> k.restart :use-value 42
end
"#,
        )
        .expect("R1-B-C2 control: ground scalar `Pos` must still support `:use-value`");
    assert_eq!(c2_ok, 42);

    // --- R1-B-H1 + R1-A-H1: Forward `mut` contracts across `TypeUse` and compound patterns ---
    let h1_type_use = r#"
m = module do
    @pub { Port }
    type Port = Int where (n -> n > 0)
end
use m.{ Port }
read-x = () -> x
mut x :: Port = 8080
x := -1
read-x ()
"#;
    let h1_err = Host::sandbox(100_000)
        .eval_str(h1_type_use)
        .expect_err("R1-B-H1: `use m.{ Port }` before forward `mut x :: Port` must enforce `Port`");
    assert!(
        h1_err.to_string().contains("contract-failed"),
        "expected :std/contract-failed for R1-B-H1 TypeUse repro, got: {}",
        h1_err
    );

    let h1_type_use_compound = r#"
m = module do
    @pub { Port }
    type Port = Int where (n -> n > 0)
end
use m.{ Port }
read-x = () -> x
mut (x :: Port) as y = 8080
x := -1
read-x ()
"#;
    let h1_comp_err = Host::sandbox(100_000)
        .eval_str(h1_type_use_compound)
        .expect_err("R1-B-H1: `use m.{ Port }` before forward `mut (x :: Port) as y` must enforce `Port`");
    assert!(
        h1_comp_err.to_string().contains("contract-failed"),
        "expected :std/contract-failed for R1-B-H1 compound TypeUse repro, got: {}",
        h1_comp_err
    );

    let h1_before_type_use = r#"
m = module do
    @pub { Port }
    type Port = Int where (n -> n > 0)
end
corrupt = () -> do
    x := -1
end
use m.{ Port }
mut x :: Port = 8080
corrupt ()
"#;
    assert!(
        Host::sandbox(100_000).eval_str(h1_before_type_use).is_err(),
        "R1-B-H1: reassignment before `use m.{{ Port }}` must fail closed statically"
    );

    for (label, code) in [
        (
            "mut (x :: Pos) as y",
            r#"
type Pos = Int where (n -> n > 0)
read-x = () -> x
mut (x :: Pos) as y = 1
x := -5
read-x ()
"#,
        ),
        (
            "mut (x as y) :: Pos",
            r#"
type Pos = Int where (n -> n > 0)
read-x = () -> x
mut (x as y) :: Pos = 1
x := -5
read-x ()
"#,
        ),
        (
            "mut (x :: Pos, y)",
            r#"
type Pos = Int where (n -> n > 0)
read-x = () -> x
mut (x :: Pos, y) = (1, 2)
x := -5
read-x ()
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(code)
            .expect_err(&format!(
                "R1-A-H1: forward compound `{}` must raise :std/contract-failed on `x := -5`",
                label
            ));
        assert!(
            err.to_string().contains("contract-failed"),
            "expected :std/contract-failed for `{}`, got: {}",
            label,
            err
        );
    }

    // Bonus soundness guard: reassigning an outer `mut` inside a nested block must never
    // clobber `scopes.env[x]` with a fresh type variable.
    let nested_outer_mut_err = r#"
mut x = 1
read = () -> x + 1
do
    _ = x
    x := "oops"
end
read ()
"#;
    assert!(
        Host::sandbox(100_000).eval_str(nested_outer_mut_err).is_err(),
        "nested-block reassignment of outer `mut x` with incompatible type must fail typechecking"
    );

    // --- R1-B-H2: Deduplicated `as`-alias contract checks + outer `as` compound guard ---
    let h2_dedup: ((i64, i64, i64), (i64, i64, i64), (i64, i64, i64), (i64, i64, i64)) =
        Host::sandbox(100_000)
            .eval_str_as(
                r#"
mut calls = 0
type Pos = Int where (n -> do
    calls := calls + 1
    n > 0
end)

r1 = do
    calls := 0
    (a, b) = handle do
        (x :: Pos) as y = -5
        (x, y)
    end with k do
        | raise _ -> k.restart :use-value 42
    end
    (a, b, calls)
end

r2 = do
    calls := 0
    (a, b) = handle do
        (x as y) :: Pos = -5
        (x, y)
    end with k do
        | raise _ -> k.restart :use-value 42
    end
    (a, b, calls)
end

f-inline = ((x :: Pos) as y) -> (x, y)
r3 = do
    calls := 0
    (a, b) = handle (f-inline (-5)) with k do
        | raise _ -> k.restart :use-value 42
    end
    (a, b, calls)
end

f-sig :: Pos -> (Int, Int) can Condition
f-sig = (x as y) -> (x, y)
r4 = do
    calls := 0
    (a, b) = handle (f-sig (-5)) with k do
        | raise _ -> k.restart :use-value 42
    end
    (a, b, calls)
end

(r1, r2, r3, r4)
"#,
            )
            .expect("R1-B-H2 deduplicated as-alias `:use-value` checks must succeed");
    // Each case checks predicate once on `-5` (calls == 1) and once on `:use-value 42`
    // re-verification (calls == 2), NEVER twice on `-5`, and yields `x == y == 42`.
    assert_eq!(h2_dedup.0, (42, 42, 2));
    assert_eq!(h2_dedup.1, (42, 42, 2));
    assert_eq!(h2_dedup.2, (42, 42, 2));
    assert_eq!(h2_dedup.3, (42, 42, 2));

    let h2_outer_as_assign = r#"
type Pos = Int where (n -> n > 0)
handle do
    ((x :: Pos), z) as pair = (-1, 2)
    (pair, x, z)
end with k do
    | raise _ -> k.restart :use-value 42
end
"#;
    assert!(
        Host::sandbox(100_000).eval_str(h2_outer_as_assign).is_err(),
        "R1-B-H2: `((x :: Pos), z) as pair` must not offer `:use-value` on inner `x`"
    );

    let h2_outer_as_lambda = r#"
type Pos = Int where (n -> n > 0)
f = (((x :: Pos), z) as pair) -> (pair, x, z)
handle (f (-1, 2)) with k do
    | raise _ -> k.restart :use-value 42
end
"#;
    assert!(
        Host::sandbox(100_000).eval_str(h2_outer_as_lambda).is_err(),
        "R1-B-H2: lambda `(((x :: Pos), z) as pair)` must not offer `:use-value` on inner `x`"
    );

    // --- R1-B-M1: Positive container narrowing on any pure negation / neg intersection ---
    let m1_res: Vec<String> = Host::sandbox(100_000)
        .eval_str_as(
            r#"
record Pair = { a :: Int, b :: Int }
record One = { a :: Int }

classify :: not Never -> String
classify = x -> if is-int x do
    "int"
else if is-record x do
    "rec:" ~ to-string (map-count (record-to-map x))
else if is-list x do
    "list:" ~ to-string (count x)
else if is-map x do
    "map:" ~ to-string (map-count x)
else if is-set x do
    "set:" ~ to-string (set-count x)
else
    "other"
end

classify-inter :: Int -> String
classify-inter :: (not Int) -> String
classify-inter = x -> if is-int x do
    "int"
else if is-list x do
    "list:" ~ to-string (count x)
else if is-record x do
    "rec:" ~ to-string (map-count (record-to-map x))
else
    "other"
end

[
    classify 1,
    classify (Pair { a = 1, b = 2 }),
    classify [10, 20, 30],
    classify (map-from [("k", 1)]),
    classify (set-from [1, 2]),
    classify "hi",
    classify-inter [1, 2],
    classify-inter (One { a = 1 }),
]
"#,
        )
        .expect("R1-B-M1: pure-negation container narrowing must compile and run cleanly");
    assert_eq!(
        m1_res,
        vec![
            "int", "rec:2", "list:3", "map:1", "set:2", "other", "list:2", "rec:1",
        ]
    );

    // --- R1-B-M2: Unresolved named `TypeUse` pre-inference must fail closed on ctors ---
    let m2_ctor_shadow = r#"
type Outer = | Mk Int
f = () -> do
    m = module do
        @pub { Boxed }
        type Pos = Int where (n -> n > 0)
        type Boxed = | Mk Pos
    end
    use m.{ Boxed }
    Mk (-1)
end
f ()
"#;
    let m2_err = Host::sandbox(100_000)
        .eval_str(m2_ctor_shadow)
        .expect_err("R1-B-M2: named `TypeUse` shadowing outer contract-free ctor must still enforce contract");
    assert!(
        m2_err.to_string().contains("contract-failed"),
        "expected :std/contract-failed for R1-B-M2, got: {}",
        m2_err
    );

    // --- R1-B-M3: Pure curried function with contracted parameter works in `std.par` ---
    let m3_res: (Vec<i64>, Vec<i64>, Vec<i64>) = Host::sandbox(200_000)
        .with_par()
        .eval_str_as(
            r#"
use std.par as par
type Pos = Int where (n -> n > 0)
make-adder = (x :: Pos) -> (y -> x + y)
make-alias-adder = ((x :: Pos) as a) -> (y -> x + a + y)
with-base = base -> do
    _ = 1
    par.map (x -> x + base) [1, 2, 3]
end
(
    par.map (make-adder 5) [1, 2, 3],
    par.map (make-alias-adder 5) [1, 2, 3],
    with-base 10,
)
"#,
        )
        .expect("R1-B-M3: curried contracted parameter and plain parameter captures must succeed in std.par");
    assert_eq!(m3_res, (vec![6, 7, 8], vec![11, 12, 13], vec![11, 12, 13]));

    // R1-A-M1 defense-in-depth: an uninitialized `UpvalueCell(None)` captured before
    // any `Save` must be rejected by `Host::par_call` as `SharedMutOrCont`.
    let mut uninit_lam = Lambda::with_arity(1);
    uninit_lam.decls = 1;
    uninit_lam.captures.push(Captured::Local(0));
    uninit_lam.emit(Opcode::Save);
    uninit_lam.emit_u16(0);
    uninit_lam.emit(Opcode::Load);
    uninit_lam.emit_u16(0);
    uninit_lam.emit(Opcode::Return);
    uninit_lam.emit_u16(1);
    let mut uninit_clo = Closure::wrap(Arc::new(uninit_lam));
    uninit_clo
        .captures
        .push(Upvalue::Strong(UpvalueCell::new(None)));
    assert!(
        Host::sandbox(100_000)
            .with_par()
            .par_call::<i64, i64>(&Data::Closure(Box::new(uninit_clo)), vec![1, 2])
            .is_err(),
        "uninitialized UpvalueCell(None) must be rejected by Host::par_call"
    );

    // --- R1-A-M2: Transient byte budget on VM Fiber capture analysis + AllMut cache ---
    let mut child_empty = Lambda::with_arity(1);
    child_empty.captures.push(Captured::Local(0));
    child_empty.emit(Opcode::LoadCap);
    child_empty.emit_u16(0);
    child_empty.emit(Opcode::Return);
    child_empty.emit_u16(0);

    let mut big_parent = Lambda::empty();
    big_parent.decls = 4096;
    big_parent.constants.push(Data::Integer(1));
    big_parent.constants.push(Data::Lambda(Arc::new(child_empty)));
    big_parent.emit(Opcode::Con);
    big_parent.emit_u16(0);
    big_parent.emit(Opcode::Save);
    big_parent.emit_u16(0);
    big_parent.emit(Opcode::Con);
    big_parent.emit_u16(0);
    big_parent.emit(Opcode::Save);
    big_parent.emit_u16(0);
    big_parent.emit(Opcode::Capture);
    big_parent.emit_u16(0);
    big_parent.emit(Opcode::Con);
    big_parent.emit_u16(0);
    // Allow root frame decls (4096 * size_of::<Slot>()) + small headroom, but starve
    // transient `mutated_locals_budgeted_with_mem` buffers.
    let frame_bytes = 4096 * VM_SLOT_SIZE;
    let mem_err = Fiber::init(Closure::wrap(Arc::new(big_parent.clone())))
        .with_memory_budget(frame_bytes + 512)
        .eval()
        .expect_err("R1-A-M2: tight memory_budget must fail during transient mutability scan");
    assert!(
        mem_err.to_string().contains("Memory budget exceeded")
            || mem_err.to_string().contains("Resource"),
        "expected Memory budget exceeded error, got: {}",
        mem_err
    );

    // Unbudgeted fiber hitting `UNBUDGETED_SCAN_CAP` caches `AllMut` so looping `Capture`
    // 200 times finishes fast instead of re-burning 250k ops per iteration.
    let mut huge_const_parent = Lambda::empty();
    huge_const_parent.decls = 2;
    huge_const_parent.constants.push(Data::Integer(0));
    huge_const_parent.constants.push(Data::Integer(200));
    huge_const_parent.constants.push(Data::Integer(1));
    // Populate > 250k distinct constant visits (300 distinct 1000-element tuples)
    // so the first mutability scan exceeds `UNBUDGETED_SCAN_CAP` (250_000).
    for i in 0..300i64 {
        huge_const_parent
            .constants
            .push(Data::tuple(vec![Data::Integer(i); 1000]));
    }
    // local 0 = 0; local 1 = counter = 0; loop while counter < 200: Capture 0; counter += 1
    huge_const_parent.emit(Opcode::Con);
    huge_const_parent.emit_u16(0);
    huge_const_parent.emit(Opcode::Save);
    huge_const_parent.emit_u16(0);
    huge_const_parent.emit(Opcode::Con);
    huge_const_parent.emit_u16(0);
    huge_const_parent.emit(Opcode::Save);
    huge_const_parent.emit_u16(1);
    let loop_pc = huge_const_parent.code.len();
    huge_const_parent.emit(Opcode::Load);
    huge_const_parent.emit_u16(1);
    huge_const_parent.emit(Opcode::Con);
    huge_const_parent.emit_u16(1);
    huge_const_parent.emit(Opcode::Less);
    let j_done = huge_const_parent.emit_jump(Opcode::JumpIfFalse);
    huge_const_parent.emit(Opcode::Capture);
    huge_const_parent.emit_u16(0);
    huge_const_parent.emit(Opcode::Load);
    huge_const_parent.emit_u16(1);
    huge_const_parent.emit(Opcode::Con);
    huge_const_parent.emit_u16(2);
    huge_const_parent.emit(Opcode::Add);
    huge_const_parent.emit(Opcode::Save);
    huge_const_parent.emit_u16(1);
    huge_const_parent.emit(Opcode::Jump);
    huge_const_parent.emit_u32(loop_pc as u32);
    huge_const_parent.patch_jump(j_done).unwrap();
    huge_const_parent.emit(Opcode::Load);
    huge_const_parent.emit_u16(1);
    let loop_val = Fiber::init(Closure::wrap(Arc::new(huge_const_parent)))
        .eval()
        .expect("R1-A-M2: unbudgeted fiber must cache AllMut and complete loop cleanly");
    assert_eq!(loop_val, Data::Integer(200));

    // --- R1-A-M3: Refutable literal patterns in `Base::Assign` / lambda params rejected ---
    for (label, code) in [
        (
            "assign unit from not Never",
            "f :: not Never -> ()\nf = x -> do () = x\n () end",
        ),
        (
            "assign int lit from not Never",
            "f :: not Never -> Int\nf = x -> do 1 = x\n 1 end",
        ),
        (
            "lambda unit param from not Never",
            "f :: not Never -> Int\nf = () -> 1",
        ),
    ] {
        assert!(
            Host::sandbox(100_000).eval_str(code).is_err(),
            "R1-A-M3: `{}` must be rejected statically",
            label
        );
    }

    // Control: refutable literal patterns inside `match` on `not Never` still work.
    let m3_match_ok: Vec<i64> = Host::sandbox(100_000)
        .eval_str_as(
            r#"
f :: not Never -> Int
f = x -> match x do
    | () -> 1
    | 1 -> 2
    | _ -> 3
end
[f (), f 1, f "other"]
"#,
        )
        .expect("R1-A-M3 control: literal patterns in `match` on `not Never` must still succeed");
    assert_eq!(m3_match_ok, vec![1, 2, 3]);
}

#[test]
fn wave13a2_audit_round2_remediation_regressions() {
    use kikkoscript::common::{
        lambda::{Captured, Lambda},
        opcode::Opcode,
        sync::lock_unpoisoned,
        Closure, Data, RecGroup,
    };
    use kikkoscript::Host;
    use std::sync::Arc;

    // --- R2-B-C1: Duplicate mutable targets in compound `:=` patterns rejected ---
    for (label, code) in [
        (
            "duplicate alias and tuple target",
            r#"
type Pos = Int where (n -> n > 0)
mut x :: Pos = 1
mut y = 2
((x as y), y) := (1, -5)
(x, y)
"#,
        ),
        (
            "duplicate tuple target",
            r#"
mut y = 0
(y, y) := (1, 2)
y
"#,
        ),
        (
            "self-alias target",
            r#"
mut y = 0
y as y := 2
y
"#,
        ),
        (
            "duplicate record field target",
            r#"
record Pair = { a :: Int, b :: Int }
mut y = 0
Pair { a = y, b = y } := Pair { a = 1, b = 2 }
y
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(code)
            .expect_err(&format!(
                "R2-B-C1: `{}` must be rejected statically",
                label
            ));
        assert!(
            err.to_string().contains("Duplicate target variable"),
            "R2-B-C1: expected duplicate target diagnostic for `{}`, got: {}",
            label,
            err
        );
    }

    // Control: distinct mutable targets in compound `:=` still enforce contracts cleanly.
    let c1_ok: (i64, i64, i64) = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Pos = Int where (n -> n > 0)
mut x :: Pos = 1
mut y = 1
mut z = 1
((x as y), z) := (7, 9)
(x, y, z)
"#,
        )
        .expect("R2-B-C1 control: distinct mutable targets must succeed");
    assert_eq!(c1_ok, (7, 7, 9));

    // --- R2-B-C2: Mixed-order `[Some(Int), None]` param chain must never offer `:use-value` ---
    let c2_mixed_no_restart: bool = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Small = Int where (n -> n < 0)
type Big = (1 | 2) where (n -> n > 0)
f :: Big -> Int can Condition
f = (x :: Small) -> x
handle do
    _ = f 1
    false
end with k do
    | raise :std/contract-failed _ -> not (k.has-restart :use-value)
end
"#,
        )
        .expect("R2-B-C2 mixed-order param chain check must run cleanly");
    assert!(
        c2_mixed_no_restart,
        "R2-B-C2: mixed-order [Some(Int), None] param chain must not offer :use-value"
    );

    let c2_refined_outer_no_restart: bool = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Small = Int where (n -> n < 0)
f :: (1 | 2) -> Int can Condition
f = (x :: Small) -> x
handle do
    _ = f 1
    false
end with k do
    | raise :std/contract-failed _ -> not (k.has-restart :use-value)
end
"#,
        )
        .expect("R2-B-C2 refined outer annotation without outer contract must run cleanly");
    assert!(
        c2_refined_outer_no_restart,
        "R2-B-C2: refined outer parameter type (1 | 2) must strip :use-value from inline param contract"
    );

    // --- R2-A-C1 Repro A: Stacked `() -> Big` over `() -> 1` must not offer `:use-value` ---
    for (label, code) in [
        (
            "forward stacked return Big over 1",
            r#"
type Big = Int where (n -> n > 10)
call-f = () -> f ()
(f :: (() -> Big can Condition)) :: (() -> 1 can Condition) = () -> 1
handle do
    _ = call-f ()
    false
end with k do
    | raise :std/contract-failed _ -> not (k.has-restart :use-value)
end
"#,
        ),
        (
            "non-forward stacked return Big over 1",
            r#"
type Big = Int where (n -> n > 10)
(f :: (() -> Big can Condition)) :: (() -> 1 can Condition) = () -> 1
handle do
    _ = f ()
    false
end with k do
    | raise :std/contract-failed _ -> not (k.has-restart :use-value)
end
"#,
        ),
        (
            "curried stacked return Big over 1",
            r#"
type Big = Int where (n -> n > 10)
(f :: (Int -> () -> Big can Condition)) :: (Int -> () -> 1 can Condition) = _ -> () -> 1
handle do
    _ = (f 0) ()
    false
end with k do
    | raise :std/contract-failed _ -> not (k.has-restart :use-value)
end
"#,
        ),
    ] {
        let no_restart: bool = Host::sandbox(100_000)
            .eval_str_as(code)
            .unwrap_or_else(|e| panic!("R2-A-C1a `{}` must execute cleanly: {}", label, e));
        assert!(
            no_restart,
            "R2-A-C1a `{}` must fail Big without offering :use-value",
            label
        );
    }

    // Pure outer stacked over contracted inner must be rejected statically.
    assert!(
        Host::sandbox(100_000)
            .eval_str(
                r#"
type Big = Int where (n -> n > 10)
(f :: (() -> Big can Condition)) :: (() -> 1 can ()) = () -> 1
f ()
"#,
            )
            .is_err(),
        "R2-A-C1a: pure outer `can ()` stacked over contracted inner must fail statically"
    );

    // --- R2-A-C1 Repro B: Stacked return contracts merge instead of overwriting ---
    for (label, code) in [
        (
            "forward stacked Even + Pos",
            r#"
type Pos = Int where (n -> n > 0)
type Even = Int where (n -> n mod 2 == 0)
call-f = n -> f n
(f :: (Int -> Even can Condition)) :: (Int -> Pos can Condition) = x -> x
neg-even-fails = handle do
    _ = call-f (-2)
    false
end with do
    | raise :std/contract-failed _ -> true
end
pos-odd-fails = handle do
    _ = call-f 3
    false
end with do
    | raise :std/contract-failed _ -> true
end
pos-even-ok = call-f 4 == 4
[neg-even-fails, pos-odd-fails, pos-even-ok]
"#,
        ),
        (
            "non-forward stacked Even + Pos",
            r#"
type Pos = Int where (n -> n > 0)
type Even = Int where (n -> n mod 2 == 0)
(f :: (Int -> Even can Condition)) :: (Int -> Pos can Condition) = x -> x
neg-even-fails = handle do
    _ = f (-2)
    false
end with do
    | raise :std/contract-failed _ -> true
end
pos-odd-fails = handle do
    _ = f 3
    false
end with do
    | raise :std/contract-failed _ -> true
end
pos-even-ok = f 4 == 4
[neg-even-fails, pos-odd-fails, pos-even-ok]
"#,
        ),
    ] {
        let checks: Vec<bool> = Host::sandbox(100_000)
            .eval_str_as(code)
            .unwrap_or_else(|e| panic!("R2-A-C1b `{}` must succeed: {}", label, e));
        assert_eq!(checks, vec![true, true, true], "R2-A-C1b `{}` failed", label);
    }

    // Panel A Note 1: non-forward stacked `(f :: (Pos -> Pos can Condition)) :: (Int -> Int can Condition)`
    let note1_res: Vec<bool> = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Pos = Int where (n -> n > 0)
(f :: (Pos -> Pos can Condition)) :: (Int -> Int can Condition) = x -> x
bad-rejected = handle do
    _ = f (-5)
    false
end with do
    | raise :std/contract-failed _ -> true
end
[bad-rejected, f 5 == 5]
"#,
        )
        .expect("Panel A Note 1 non-forward stacked fn annotation must run cleanly");
    assert_eq!(note1_res, vec![true, true]);

    // --- R2-A-H1: `mut` declared inside `do ... end` and reassigned in enclosing block ---
    for (label, code) in [
        (
            "7-line do-block mut simple",
            r#"
type Pos = Int where (n -> n > 0)
do
    mut x :: Pos = 1
    _ = x
end
x := -5
x
"#,
        ),
        (
            "do-block mut compound",
            r#"
type Pos = Int where (n -> n > 0)
do
    mut (x :: Pos, y) = (1, 2)
    _ = x
end
x := -5
x
"#,
        ),
        (
            "rhs-nested do-block mut",
            r#"
type Pos = Int where (n -> n > 0)
y = do
    mut x :: Pos = 1
    x
end
x := -5
(x, y)
"#,
        ),
        (
            "forward-referenced do-block mut",
            r#"
type Pos = Int where (n -> n > 0)
read-x = () -> x
do
    mut x :: Pos = 1
    _ = x
end
x := -5
read-x ()
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(code)
            .expect_err(&format!(
                "R2-A-H1 `{}` must raise :std/contract-failed",
                label
            ));
        assert!(
            err.to_string().contains("contract-failed"),
            "R2-A-H1 `{}` expected :std/contract-failed, got: {}",
            label,
            err
        );
    }

    let h1_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Pos = Int where (n -> n > 0)
do
    mut x :: Pos = 1
    _ = x
end
x := 42
x
"#,
        )
        .expect("R2-A-H1 control: valid reassignment after do-block mut must succeed");
    assert_eq!(h1_ok, 42);

    // --- R2-A-H2: `resolve_pending_forward_mut_contracts` scope_key & shadowed-type guards ---
    for (label, code) in [
        (
            "Repro A1: private mod Extra symbol leak via do-block mut",
            r#"
do
    mut x = 1
    _ = x
end
corrupt = module do
    @pub { run }
    type Extra = Int where (n -> n > 0)
    run = () -> do x := -5 end
end
x :: Extra := 1
corrupt.run ()
"#,
        ),
        (
            "Repro A2: inner mod Extra before outer mut x :: Extra",
            r#"
m = module do
    @pub { Extra }
    type Extra = Int where (n -> n > 0)
end
corrupt = module do
    @pub { run }
    type Extra = Int
    run = () -> do x := -5 end
end
use m.{ Extra }
mut x :: Extra = 1
corrupt.run ()
"#,
        ),
        (
            "Repro B: outer uncontracted Port shadowed by later use m.{ Port }",
            r#"
type Port = Int
m = module do
    @pub { Port }
    type Port = Int where (n -> n > 0)
end
corrupt = () -> do x := -1 end
use m.{ Port }
mut x :: Port = 8080
corrupt ()
x
"#,
        ),
    ] {
        assert!(
            Host::sandbox(100_000).eval_str(code).is_err(),
            "R2-A-H2 `{}` must fail closed statically",
            label
        );
    }

    // Surface control: outer uncontracted `type Port = Int` shadowed by `use m.{ Port }`
    // before forward-read `mut x :: Port = 8080` must enforce `m.Port` on `x := -1`.
    let h2_shadow_after_use_err = Host::sandbox(100_000)
        .eval_str(
            r#"
type Port = Int
m = module do
    @pub { Port }
    type Port = Int where (n -> n > 0)
end
read-x = () -> x
use m.{ Port }
mut x :: Port = 8080
x := -1
read-x ()
"#,
        )
        .expect_err("R2-A-H2 control: shadowed Port imported before mut x :: Port must enforce m.Port");
    assert!(
        h2_shadow_after_use_err
            .to_string()
            .contains("contract-failed"),
        "R2-A-H2 shadow control expected :std/contract-failed, got: {}",
        h2_shadow_after_use_err
    );

    // Control: `use m.{ Port }` BEFORE `read-x` and `mut x :: Port = 8080` still enforces `Port`.
    let h2_legit_err = Host::sandbox(100_000)
        .eval_str(
            r#"
m = module do
    @pub { Port }
    type Port = Int where (n -> n > 0)
end
use m.{ Port }
read-x = () -> x
mut x :: Port = 8080
x := -1
read-x ()
"#,
        )
        .expect_err("R2-A-H2 control: use before forward mut must raise :std/contract-failed");
    assert!(
        h2_legit_err.to_string().contains("contract-failed"),
        "R2-A-H2 control expected :std/contract-failed, got: {}",
        h2_legit_err
    );

    // --- R2-B-M1: `is_non_expansive_inner` clears stale local env on unknown wildcard/ctors ---
    assert!(
        Host::sandbox(100_000)
            .eval_str(
                r#"
x = do
    type Alias[a] = Option[a]
    m = module do
        @pub { Alias }
        type Alias[a] = Option[a] where _ -> true
    end
    use m.{..}
    None :: Alias[_]
end
(x :: Option[Int], x :: Option[String])
"#,
            )
            .is_err(),
        "R2-B-M1a: unknown wildcard import must clear stale local type decls in is_non_expansive"
    );

    assert!(
        Host::sandbox(100_000)
            .eval_str(
                r#"
x = do
    type Local[a] = | Mk (Option[a])
    m = module do
        @pub { Boxed }
        type Any-Opt[a] = Option[a] where _ -> true
        type Boxed[a] = | Mk (Any-Opt[a])
    end
    use m.{ Boxed }
    _ = Mk None
    None
end
(x :: Option[Int], x :: Option[String])
"#,
            )
            .is_err(),
        "R2-B-M1b: unknown named import must clear stale local ctors in is_non_expansive"
    );

    // --- R2-B-M2: `narrow_ty_by_pred` on negated container types and double negations ---
    let m2_res: (Vec<bool>, (i64, String), Vec<i64>, i64) = Host::sandbox(100_000)
        .eval_str_as(
            r#"
record Rec-B = { b :: String }

keep-not-int-list :: (not List[Int]) -> (not List[Int])
keep-not-int-list = x -> if is-list x do x else x end

keep-not-rec :: (not { a :: Int }) -> (not { a :: Int })
keep-not-rec = x -> if is-record x do x else x end

split-list :: List[not Never] -> Int
split-list :: (not List[not Never]) -> String
split-list = x -> if is-list x do count x else "not-a-list" end

double-neg-list :: (not (not List[Int])) -> List[Int]
double-neg-list = x -> if is-list x do x else [] end

disjoint-neg :: (not Int) -> Int
disjoint-neg = x -> if is-list x do count x else 0 end

v1 = keep-not-int-list "hi"
v2 = keep-not-int-list 42
v3 = keep-not-rec (Rec-B { b = "ok" })
v4 = keep-not-rec 7
r1 = [
    if is-string v1 do v1 == "hi" else false end,
    if is-int v2 do v2 == 42 else false end,
    is-record v3,
    if is-int v4 do v4 == 7 else false end,
]
r2 = (split-list [1, 2, 3], split-list 42)
r3 = double-neg-list [10, 20]
r4 = disjoint-neg [1, 2, 3, 4]
(r1, r2, r3, r4)
"#,
        )
        .expect("R2-B-M2 negated container and double negation narrowing must succeed");
    assert_eq!(m2_res.0, vec![true, true, true, true]);
    assert_eq!(m2_res.1, (3, "not-a-list".to_string()));
    assert_eq!(m2_res.2, vec![10, 20]);
    assert_eq!(m2_res.3, 4);

    // --- R2-B-L2: End-to-end `Host::par_call` rejects `None` rec_group slot and respects memory budget ---
    let mut pure_lam = Lambda::with_arity(1);
    pure_lam.constants.push(Data::Integer(1));
    pure_lam.emit(Opcode::Del);
    pure_lam.emit(Opcode::Con);
    pure_lam.emit_u16(0);
    pure_lam.emit(Opcode::Return);
    pure_lam.emit_u16(0);
    let pure_arc = Arc::new(pure_lam);

    let uninit_grp = RecGroup::new(2);
    {
        let mut slots = lock_unpoisoned(&uninit_grp.slots);
        slots[0] = Some(Data::Integer(1));
    }
    let mut uninit_rec_clo = Closure::wrap(pure_arc.clone());
    uninit_rec_clo.rec_groups.push(uninit_grp);
    let uninit_rec_err = Host::sandbox(100_000)
        .with_par()
        .par_call::<i64, i64>(&Data::Closure(Box::new(uninit_rec_clo)), vec![1])
        .expect_err("R2-B-L2: Host::par_call must reject Closure with None slot in rec_groups");
    assert!(
        uninit_rec_err.to_string().contains("Concurrency"),
        "R2-B-L2 expected Concurrency error for None rec_group slot, got: {}",
        uninit_rec_err
    );

    let mut big_cap_lam = Lambda::with_arity(1);
    big_cap_lam.constants.push(Data::Integer(1));
    big_cap_lam.captures = vec![Captured::Local(0); 2048];
    big_cap_lam.emit(Opcode::Del);
    big_cap_lam.emit(Opcode::Con);
    big_cap_lam.emit_u16(0);
    big_cap_lam.emit(Opcode::Return);
    big_cap_lam.emit_u16(0);
    let mut big_cap_clo = Closure::wrap(Arc::new(big_cap_lam));
    for _ in 0..2048 {
        big_cap_clo
            .captures
            .push(kikkoscript::common::Upvalue::Strong(
                kikkoscript::common::UpvalueCell::new(Some(Data::Integer(0))),
            ));
    }
    let mem_err = Host::sandbox(100_000)
        .with_memory_budget(64)
        .with_par()
        .par_call::<i64, i64>(&Data::Closure(Box::new(big_cap_clo)), vec![1])
        .expect_err("R2-B-L2: Host::par_call with tiny memory_budget must fail closure scan");
    assert!(
        mem_err.to_string().contains("Resource")
            || mem_err.to_string().contains("memory budget"),
        "R2-B-L2 expected Resource/memory budget error, got: {}",
        mem_err
    );
}

#[test]
fn wave13a2_audit_round3_remediation_regressions() {
    // --- R3-C1 / R3-B-C1: `not { .. }` and `not ?v` (RecordConstraint) must NOT narrow to Never ---
    for (label, code) in [
        (
            "4-line open record negation narrow to Never",
            r#"
record Rec-A = { a :: Int }
f :: (not { .. }) -> Int
f = x -> if is-record x do x + 1 else 0 end
f (Rec-A { a = 1 })
"#,
        ),
        (
            "open record negation coercion to String",
            r#"
record Rec-A = { a :: Int }
f :: (not { .. }) -> String
f = x -> if is-record x do x else "ok" end
f (Rec-A { a = 1 })
"#,
        ),
        (
            "6-line unbound RecordConstraint type var negation",
            r#"
record Rec-A = { a :: Int }
record Rec-B = { b :: String }
f :: (not a, a) -> Int
f = (x, r) -> do
    _ = record-keys r
    if is-record x do x + 1 else 0 end
end
f (Rec-B { b = "hi" }, Rec-A { a = 1 })
"#,
        ),
        (
            "6-line RecordConstraint var coercion to String",
            r#"
record Rec-A = { a :: Int }
record Rec-B = { b :: Int }
f :: (not a, a) -> String
f = (x, r) -> do
    _ = record-keys r
    if is-record x do x else "ok" end
end
f (Rec-B { b = 123 }, Rec-A { a = 1 })
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(code)
            .expect_err(&format!("R3-C1 `{}` must be rejected statically", label));
        let msg = err.to_string();
        assert!(
            !msg.contains("Expected `key value`"),
            "R3-C1 `{}` hit parse error instead of type error: {}",
            label,
            msg
        );
    }

    // --- R3-A-C2: stacked `where` contracts over intersection function types must fail closed ---
    for (label, code) in [
        (
            "return contract stacked on pure intersection",
            r#"
type Pos = Int where (n -> n > 0)
type Pure-Inter = (Int -> Int can ()) & (String -> String can ())
(f :: (Int -> Pos can Condition)) :: Pure-Inter = x -> x
f "boom"
"#,
        ),
        (
            "return contract stacked on pure intersection (can () escape)",
            r#"
type Pos = Int where (n -> n > 0)
type Pure-Inter = (Int -> Int can ()) & (String -> String can ())
(f :: (Int -> Pos can Condition)) :: Pure-Inter = x -> x
f (-1)
"#,
        ),
        (
            "param contract stacked on pure intersection",
            r#"
type Pos = Int where (n -> n > 0)
type Pure-Inter = (Int -> Int can ()) & (String -> String can ())
(f :: (Pos -> Int can Condition)) :: Pure-Inter = x -> x
f "boom"
"#,
        ),
        (
            "forward-referenced return contract stacked on pure intersection",
            r#"
type Pos = Int where (n -> n > 0)
type Pure-Inter = (Int -> Int can ()) & (String -> String can ())
get-f = () -> f
(f :: (Int -> Pos can Condition)) :: Pure-Inter = x -> x
(get-f ()) "boom"
"#,
        ),
        (
            "curried outer intersection with inner return contract",
            r#"
type Pos = Int where (n -> n > 0)
type Curried-Inter = (Int -> Int -> Int can ()) & (String -> String -> String can ())
(f :: (Int -> Int -> Pos can Condition)) :: Curried-Inter = _ -> x -> x
f "a" "b"
"#,
        ),
        (
            "curried inner intersection with inner return contract",
            r#"
type Pos = Int where (n -> n > 0)
(f :: (Int -> (Int -> Pos can Condition))) :: (Int -> ((Int -> Int can ()) & (String -> String can ()))) = _ -> x -> x
(f 1) "b"
"#,
        ),
        (
            "destructured tuple param contract stacked on intersection",
            r#"
type Pos = Int where (n -> n > 0)
type Tup-Inter = ((Int, Int) -> Int can ()) & ((String, Int) -> Int can ())
(f :: ((Pos, Int) -> Int can Condition)) :: Tup-Inter = (x, y) -> y
f ("boom", 1)
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(code)
            .expect_err(&format!("R3-A-C2 `{}` must fail closed at compile time", label));
        assert!(
            err.to_string().contains("intersection")
                || err.to_string().contains("contract")
                || err.to_string().contains("Type"),
            "R3-A-C2 `{}` unexpected error: {}",
            label,
            err
        );
    }

    // Positive control: pure non-contracted annotation stacked on an intersection still works.
    let c2_control: (i64, String) = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Pure-Inter = (Int -> Int can ()) & (String -> String can ())
(f :: (Int -> Int can ())) :: Pure-Inter = x -> x
(f 42, f "ok")
"#,
        )
        .expect("R3-A-C2 control: non-contracted stacked annotation on intersection must succeed");
    assert_eq!(c2_control, (42, "ok".to_string()));

    // --- R3-A-H1: TOCTOU `resolve_type_expr` vs `contract_chain_for_type_expr` across RHS ---
    let h1_mut_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Port = Int
m = module do
    @pub { Port }
    type Port = String where (s -> str-len s > 0)
end
mut x = 0
(x :: Port) := do
    use m.{ Port }
    1
end
x
"#,
        )
        .expect("R3-A-H1a: mut reassign with post-RHS Port shadow must not attach String contract to Int");
    assert_eq!(h1_mut_ok, 1);

    let h1_mut_bypass_err = Host::sandbox(100_000)
        .eval_str(
            r#"
type Port = Int where (n -> n > 0)
m = module do
    @pub { Port }
    type Port = Int
end
mut x = 1
(x :: Port) := do
    use m.{ Port }
    -1
end
x
"#,
        )
        .expect_err("R3-A-H1b: mut reassign must still enforce pre-RHS Port contract despite post-RHS shadow");
    assert!(
        h1_mut_bypass_err.to_string().contains("contract-failed"),
        "R3-A-H1b expected :std/contract-failed, got: {}",
        h1_mut_bypass_err
    );

    let h1_fwd_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Port = Int
m = module do
    @pub { Port }
    type Port = String where (s -> str-len s > 0)
end
read-x = () -> x
x :: Port = do
    use m.{ Port }
    1
end
read-x ()
"#,
        )
        .expect("R3-A-H1c: forward binding with post-RHS Port shadow must not attach String contract to Int");
    assert_eq!(h1_fwd_ok, 1);

    let h1_fwd_bypass_err = Host::sandbox(100_000)
        .eval_str(
            r#"
type Port = Int where (n -> n > 0)
m = module do
    @pub { Port }
    type Port = Int
end
read-x = () -> x
x :: Port = do
    use m.{ Port }
    -1
end
read-x ()
"#,
        )
        .expect_err("R3-A-H1d: forward binding must still enforce pre-RHS Port contract despite post-RHS shadow");
    assert!(
        h1_fwd_bypass_err.to_string().contains("contract-failed"),
        "R3-A-H1d expected :std/contract-failed, got: {}",
        h1_fwd_bypass_err
    );

    // --- R3-B-H1: `NonExpLocalEnv` isolation inside `Base::TypeDecl` predicates and `Base::Impl` ---
    for (label, code) in [
        (
            "TypeDecl contract predicate leak",
            r#"
x = do
    type Any-Opt[a] = Option[a] where _ -> true
    type Dummy = Int where do
        type Any-Opt[a] = Option[a]
        _ -> true
    end
    None :: Any-Opt[_]
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "TypeDecl record contract predicate leak",
            r#"
x = do
    type Any-Opt[a] = Option[a] where _ -> true
    record Dummy-Rec = { n :: Int } where do
        type Any-Opt[a] = Option[a]
        _ -> true
    end
    None :: Any-Opt[_]
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "Impl method body leak",
            r#"
trait Show-Tag a = { show-tag :: a -> Int }
record Local-Tag = { v :: Int }
x = do
    type Any-Opt[a] = Option[a] where _ -> true
    impl Show-Tag Local-Tag = {
        show-tag = do
            type Any-Opt[a] = Option[a]
            _ -> 1
        end
    }
    None :: Any-Opt[_]
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
    ] {
        assert!(
            Host::sandbox(100_000).eval_str(code).is_err(),
            "R3-B-H1 `{}` must fail closed and not generalize expansive binding",
            label
        );
    }

    // --- R3-A-M1: Monotonic shadowing in `NonExpLocalEnv` (all 3 repros + outer shadow) ---
    for (label, code) in [
        (
            "nested do-block alias shadowing",
            r#"
x = do
    type Inner[a] = Option[a] where _ -> true
    type Alias[a] = Inner[a]
    do
        type Inner[a] = Option[a]
        None :: Alias[_]
    end
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "nested do-block ADT ctor alias shadowing",
            r#"
x = do
    type Inner[a] = Option[a] where _ -> true
    type Wrap[a] = | Mk (Inner[a])
    do
        type Inner[a] = Option[a]
        _ = Mk None
        None
    end
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "lowered use m.{ Inner, dummy } block shadowing",
            r#"
m = module do
    @pub { Inner, dummy }
    type Inner[a] = Option[a]
    dummy = ()
end
x = do
    type Inner[a] = Option[a] where _ -> true
    type Alias[a] = Inner[a]
    use m.{ Inner, dummy }
    None :: Alias[_]
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "outer-scope contracted Inner shadowed inside nested block after local Alias",
            r#"
type Inner[a] = Option[a] where _ -> true
x = do
    type Alias[a] = Inner[a]
    do
        type Inner[a] = Option[a]
        None :: Alias[_]
    end
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
    ] {
        assert!(
            Host::sandbox(100_000).eval_str(code).is_err(),
            "R3-A-M1 `{}` must fail closed and not generalize expansive binding",
            label
        );
    }

    // --- R3-B-H2: Surface deep container negation check terminates cleanly ---
    let h2_ok: i64 = Host::sandbox(200_000)
        .eval_str_as(
            r#"
f :: (not Int & not String & not Bool & not Float & not Keyword & not Bytes) -> Int
f = x -> if is-list x do count x else 0 end
f [1, 2, 3]
"#,
        )
        .expect("R3-B-H2 multi-arm pure negation narrowing must succeed");
    assert_eq!(h2_ok, 3);

    // --- R3-B-H3 / R3-A-M2: Large flat forward-mut block completes linearly within budget ---
    let mut big_block = String::from(
        "m = module do\n    @pub { Pos }\n    type Pos = Int where (n -> n > 0)\nend\n",
    );
    let list_elems = (0..250)
        .map(|i| format!("x{}", i))
        .collect::<Vec<_>>()
        .join(", ");
    big_block.push_str(&format!(
        "read-all = () -> do\n    _ = [{}]\n    x0 + x249\nend\n",
        list_elems
    ));
    for i in 0..150 {
        big_block.push_str(&format!("pad{} = {}\n", i, i));
    }
    big_block.push_str("use m.{ Pos }\n");
    for i in 0..250 {
        big_block.push_str(&format!("mut x{} :: Pos = 1\n", i));
    }
    big_block.push_str("x0 := 10\nx249 := 20\nread-all ()\n");
    let big_res: i64 = Host::sandbox(500_000)
        .eval_str_as(&big_block)
        .expect("R3-B-H3/R3-A-M2 large flat forward-mut block must complete cleanly");
    assert_eq!(big_res, 30);

    // Verify contract enforcement on the large block too.
    let mut big_fail = big_block.replace("x0 := 10", "x0 := -5");
    big_fail.push('\n');
    let big_err = Host::sandbox(500_000)
        .eval_str(&big_fail)
        .expect_err("R3-B-H3/R3-A-M2 large block must still enforce Pos on reassignment");
    assert!(
        big_err.to_string().contains("contract-failed"),
        "R3-B-H3 expected :std/contract-failed, got: {}",
        big_err
    );

    // --- R3-A-L1: User `type Json = List[Int]` must not be misclassified as disjoint from List ---
    let l1_res: (bool, bool) = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Json = List[Int]
f :: (not Json) -> (not Json)
f = x -> if is-list x do x else x end
v1 = f "hi"
v2 = f 42
(
    if is-string v1 do v1 == "hi" else false end,
    if is-int v2 do v2 == 42 else false end,
)
"#,
        )
        .expect("R3-A-L1 user type Json = List[Int] must preserve partial list negation");
    assert_eq!(l1_res, (true, true));
    assert!(
        Host::sandbox(100_000)
            .eval_str(
                r#"
type Json = List[Int]
f :: (not Json) -> Int
f = x -> if is-list x do count x else 0 end
f "hi"
"#,
            )
            .is_err(),
        "R3-A-L1: user type Json = List[Int] must not widen `not Json` to `List[not Never]` under `is-list`"
    );

    // --- R3-B-L1: Extra field in open `TypeExpr::Record` must sanitize existing param contracts ---
    let l1_open_rec_as: bool = Host::sandbox(100_000)
        .eval_str_as(
            r#"
record Pair = { a :: Int, b :: Int }
type Small = Int where (n -> n < 0)
f :: { a :: Int, .. } -> Int can Condition
f = ((Pair { a, b = (x :: Small) }) as r) -> do
    _ = (a, r)
    x
end
handle do
    _ = f (Pair { a = 1, b = 2 })
    false
end with k do
    | raise :std/contract-failed _ -> not (k.has-restart :use-value)
end
"#,
        )
        .expect("R3-B-L1 open record with enclosing as-alias must execute cleanly");
    assert!(
        l1_open_rec_as,
        "R3-B-L1: extra field in open TypeExpr::Record inside as-alias must not offer :use-value"
    );

    let l1_open_rec_refined: bool = Host::sandbox(100_000)
        .eval_str_as(
            r#"
record Pair = { a :: Int, b :: 1 | 2 }
type Small = Int where (n -> n < 0)
(f :: ({ a :: Int, .. } -> Int can Condition)) :: (Pair -> Int can Condition) = (Pair { a, b = (x :: Small) }) -> do
    _ = a
    x
end
handle do
    _ = f (Pair { a = 1, b = 1 })
    false
end with k do
    | raise :std/contract-failed _ -> not (k.has-restart :use-value)
end
"#,
        )
        .expect("R3-B-L1 stacked open record over refined extra field must execute cleanly");
    assert!(
        l1_open_rec_refined,
        "R3-B-L1: extra field in open TypeExpr::Record over refined binding field must not offer :use-value"
    );
}

#[test]
fn wave13a2_r4_remediation_regressions() {
    // --- R4-C1 Exploit 1 (runtime type confusion) ---
    // Direct compound forward `mut` (`mut (x :: T, y) = rhs` and `mut (x :: T) as y = rhs`)
    // must treat any `TypeDecl` or `TypeUse` inside `rhs` as a pre-binding rebind so Pass 1
    // never eagerly attaches outer `T = Int where (n -> n > 0)` onto `x :: String` / `y :: String`.
    for (label, code) in [
        (
            "R4-C1 Exploit 1a: tuple compound mut with RHS TypeDecl shadow to String",
            r#"
type T = Int where (n -> n > 0)
read-x = () -> x
mut (x :: T, y) = do
    type T = String
    ("ok", 1)
end
x := "next"
_ = y
read-x ()
"#,
        ),
        (
            "R4-C1 Exploit 1b: as-alias compound mut with RHS TypeDecl shadow to String",
            r#"
type T = Int where (n -> n > 0)
read-y = () -> y
mut (x :: T) as y = do
    type T = String
    "ok"
end
y := "next"
_ = x
read-y ()
"#,
        ),
        (
            "R4-C1 Exploit 1c: tuple compound mut with RHS TypeUse shadow to String",
            r#"
type T = Int where (n -> n > 0)
m = module do
    @pub { T }
    type T = String
end
read-x = () -> x
mut (x :: T, y) = do
    use m.{ T }
    ("ok", 1)
end
x := "next"
_ = y
read-x ()
"#,
        ),
        (
            "R4-C1 Exploit 1d: as-alias compound mut with RHS TypeUse shadow to String",
            r#"
type T = Int where (n -> n > 0)
m = module do
    @pub { T }
    type T = String
end
read-y = () -> y
mut (x :: T) as y = do
    use m.{ T }
    "ok"
end
y := "next"
_ = x
read-y ()
"#,
        ),
    ] {
        let res: String = Host::sandbox(100_000)
            .eval_str_as(code)
            .unwrap_or_else(|e| panic!("{}: must not attach stale Int contract to String: {}", label, e));
        assert_eq!(res, "next", "{}", label);
    }

    // --- R4-C1 Exploit 2 (RHS-rebound contract enforcement and stale-contract avoidance) ---
    // 2a: Outer contracted `T` shadowed to uncontracted `Int` inside RHS must not attach stale contract.
    for (label, code) in [
        (
            "R4-C1 Exploit 2a-tuple: outer contract shadowed to Int in RHS",
            r#"
type T = Int where (n -> n > 0)
read-x = () -> x
mut (x :: T, y) = do
    type T = Int
    (-5, 1)
end
x := -10
_ = y
read-x ()
"#,
        ),
        (
            "R4-C1 Exploit 2a-as: outer contract shadowed to Int in RHS",
            r#"
type T = Int where (n -> n > 0)
read-y = () -> y
mut (x :: T) as y = do
    type T = Int
    -5
end
y := -10
_ = x
read-y ()
"#,
        ),
    ] {
        let res: i64 = Host::sandbox(100_000)
            .eval_str_as(code)
            .unwrap_or_else(|e| panic!("{}: must not run stale outer contract: {}", label, e));
        assert_eq!(res, -10, "{}", label);
    }

    // 2b: Outer uncontracted `T = Int` shadowed to contracted `T = Int where (n -> n > 0)` in RHS
    // must enforce the new contract on both initialization and reassignment.
    for (label, code) in [
        (
            "R4-C1 Exploit 2b-tuple-reassign: RHS TypeDecl introduces contract",
            r#"
type T = Int
read-x = () -> x
mut (x :: T, y) = do
    type T = Int where (n -> n > 0)
    (1, 2)
end
x := -5
_ = y
read-x ()
"#,
        ),
        (
            "R4-C1 Exploit 2b-as-reassign: RHS TypeDecl introduces contract",
            r#"
type T = Int
read-y = () -> y
mut (x :: T) as y = do
    type T = Int where (n -> n > 0)
    1
end
y := -5
_ = x
read-y ()
"#,
        ),
        (
            "R4-C1 Exploit 2b-tuple-use: RHS TypeUse introduces contract",
            r#"
type T = Int
m = module do
    @pub { T }
    type T = Int where (n -> n > 0)
end
read-x = () -> x
mut (x :: T, y) = do
    use m.{ T }
    (1, 2)
end
x := -5
_ = y
read-x ()
"#,
        ),
        (
            "R4-C1 Exploit 2b-as-use: RHS TypeUse introduces contract",
            r#"
type T = Int
m = module do
    @pub { T }
    type T = Int where (n -> n > 0)
end
read-y = () -> y
mut (x :: T) as y = do
    use m.{ T }
    1
end
y := -5
_ = x
read-y ()
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(code)
            .expect_err(&format!("{} must raise :std/contract-failed", label));
        assert!(
            err.to_string().contains("contract-failed"),
            "{}: expected :std/contract-failed, got: {}",
            label,
            err
        );
    }

    // R4-C1 Positive control: direct compound forward `mut` with no RHS rebind still works
    // and enforces contracts on subsequent reassignments.
    let c1_pos_ok: (i64, i64) = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type Pos = Int where (n -> n > 0)
read-x = () -> x
read-y = () -> y
mut (x :: Pos, z) = (1, 2)
mut (w :: Pos) as y = 3
x := 7
y := 9
_ = (z, w)
(read-x (), read-y ())
"#,
        )
        .expect("R4-C1 positive control with valid reassignments must succeed");
    assert_eq!(c1_pos_ok, (7, 9));

    for (label, code) in [
        (
            "R4-C1 positive control tuple contract enforcement",
            r#"
type Pos = Int where (n -> n > 0)
read-x = () -> x
mut (x :: Pos, z) = (1, 2)
_ = z
x := -5
read-x ()
"#,
        ),
        (
            "R4-C1 positive control as-alias contract enforcement",
            r#"
type Pos = Int where (n -> n > 0)
read-y = () -> y
mut (w :: Pos) as y = 3
_ = w
y := -5
read-y ()
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(code)
            .expect_err(&format!("{} must raise :std/contract-failed", label));
        assert!(
            err.to_string().contains("contract-failed"),
            "{}: expected :std/contract-failed, got: {}",
            label,
            err
        );
    }

    // --- R4-H1: `infer_assign_compound_pat` `is_forward_init` must add Condition effect ---
    let h1_pure_opaque_code = r#"
opaque record Boxed-Pos = { n :: Int } where (r -> r.n > 0)
f :: Boxed-Pos -> Boxed-Pos can ()
f = r -> do
    read-x = () -> x
    mut (x :: Boxed-Pos, _) = (r, 0)
    read-x ()
end
f (Boxed-Pos { n = 1 })
"#;
    let h1_opaque_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(h1_pure_opaque_code))
        .expect_err("R4-H1: pure `can ()` function executing compound forward_init opaque contract check must be rejected");
    assert!(
        h1_opaque_err.to_string().contains("Condition")
            || h1_opaque_err.to_string().contains("effect"),
        "R4-H1 opaque pure test expected effect/Condition error, got: {}",
        h1_opaque_err
    );

    let h1_pure_contract_code = r#"
type Pos = Int where (n -> n > 0)
f :: Int -> Int can ()
f = n -> do
    read-x = () -> x
    mut (x :: Pos, _) = (n, 0)
    read-x ()
end
f 1
"#;
    let h1_contract_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(h1_pure_contract_code))
        .expect_err("R4-H1: pure `can ()` function executing compound forward_init contract check must be rejected");
    assert!(
        h1_contract_err.to_string().contains("Condition")
            || h1_contract_err.to_string().contains("effect"),
        "R4-H1 contract pure test expected effect/Condition error, got: {}",
        h1_contract_err
    );

    let h1_cond_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
opaque record Boxed-Pos = { n :: Int } where (r -> r.n > 0)
f :: Boxed-Pos -> Boxed-Pos can Condition
f = r -> do
    read-x = () -> x
    mut (x :: Boxed-Pos, _) = (r, 0)
    read-x ()
end
(f (Boxed-Pos { n = 42 })).n
"#,
        )
        .expect("R4-H1 positive control with `can Condition` must succeed");
    assert_eq!(h1_cond_ok, 42);

    // --- R4-H2: `is_non_expansive_inner` evaluation-order inversion across all 5 contract forms ---
    for (label, code) in [
        (
            "1. TypeAscribe outer contract shadowed inside ascribed subexpression",
            r#"
type Any-Opt[a] = Option[a] where _ -> true
x = (do
    type Any-Opt[a] = Option[a]
    None
end) :: Any-Opt[_]
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "2. NominalRecord outer contract shadowed inside field subexpression",
            r#"
record Box = { v :: Int } where (b -> b.v > 0)
x = do
    _ = Box { v = do
        record Box = { v :: Int }
        1
    end }
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "3. NominalRecordUpdate outer contract shadowed inside updated field subexpression",
            r#"
record Box = { v :: Int } where (b -> b.v > 0)
b0 = Box { v = 1 }
x = do
    _ = Box { ..b0, v = do
        record Box = { v :: Int }
        1
    end }
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "4. Label constructor outer payload contract shadowed inside arg subexpression",
            r#"
type Pos = Int where (n -> n > 0)
type Wrap = | Mk Pos
x = do
    _ = Mk (do
        type Wrap = | Mk Int
        1
    end)
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "5a. Block Assign single-sym outer contract shadowed inside RHS",
            r#"
type Pos = Int where (n -> n > 0)
x = do
    y :: Pos = do
        type Pos = Int
        1
    end
    _ = y
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "5b. Block Assign compound pattern contract introduced inside RHS",
            r#"
type Pos = Int
x = do
    (y :: Pos, z) = do
        type Pos = Int where (n -> n > 0)
        (1, 2)
    end
    _ = (y, z)
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "5c. Block Assign compound pattern outer contract shadowed inside RHS",
            r#"
type Pos = Int where (n -> n > 0)
x = do
    (y :: Pos, z) = do
        type Pos = Int
        (1, 2)
    end
    _ = (y, z)
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!(
                "R4-H2 `{}` must stay expansive and refuse polymorphic generalization",
                label
            ));
        let msg = err.to_string();
        assert!(
            msg.contains("Int") && msg.contains("String"),
            "R4-H2 `{}` expected monomorphic Int/String unification failure, got: {}",
            label,
            msg
        );
    }

    // --- R4-B-L2: Inline `module do ... end` contract/alias exposure with forward `mut` ---
    // (Direct `type_exports: None` / `expose_types_to_outer: true` coverage lives in
    // `infer.rs::w13a2_r4_b_l2_inline_mod_exposure_refreshes_pending_forward_mut`.)
    let l2_inline_contract_err = Host::sandbox(100_000)
        .eval_str(
            r#"
m = module do
    @pub { Pos }
    type Pos = Int where (n -> n > 0)
end
use m.{ Pos }
read-x = () -> x
mut x :: Pos = 1
x := -5
read-x ()
"#,
        )
        .expect_err("R4-B-L2a: inline mod contract export must enforce Pos on forward mut");
    assert!(
        l2_inline_contract_err.to_string().contains("contract-failed"),
        "R4-B-L2a expected :std/contract-failed, got: {}",
        l2_inline_contract_err
    );

    let l2_inline_contract_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
m = module do
    @pub { Pos }
    type Pos = Int where (n -> n > 0)
end
use m.{ Pos }
read-x = () -> x
mut x :: Pos = 1
x := 11
read-x ()
"#,
        )
        .expect("R4-B-L2a positive control must succeed");
    assert_eq!(l2_inline_contract_ok, 11);

    let l2_inline_alias_err = Host::sandbox(100_000)
        .eval_str(
            r#"
type Pos = Int where (n -> n > 0)
m = module do
    @pub { My-Pos }
    type My-Pos = Pos
end
use m.{ My-Pos }
read-x = () -> x
mut x :: My-Pos = 1
x := -5
read-x ()
"#,
        )
        .expect_err("R4-B-L2b: inline mod alias export must enforce aliased Pos contract on forward mut");
    assert!(
        l2_inline_alias_err.to_string().contains("contract-failed"),
        "R4-B-L2b expected :std/contract-failed, got: {}",
        l2_inline_alias_err
    );

    let l2_rhs_inline_mod_err = Host::sandbox(100_000)
        .eval_str(
            r#"
type Pos = Int
read-x = () -> x
mut (x :: Pos, y) = do
    m = module do
        @pub { Pos }
        type Pos = Int where (n -> n > 0)
    end
    use m.{ Pos }
    (1, 2)
end
_ = y
x := -5
read-x ()
"#,
        )
        .expect_err("R4-C1/R4-B-L2: inline mod imported inside compound forward mut RHS must enforce Pos");
    assert!(
        l2_rhs_inline_mod_err.to_string().contains("contract-failed"),
        "R4-C1/R4-B-L2 expected :std/contract-failed, got: {}",
        l2_rhs_inline_mod_err
    );
}

#[test]
fn w13a2_round5_audit_remediation_regressions() {
    use kikkoscript::{compile_module_with_prelude_cache, Module, ModuleCache};

    // --- R5-C1: Nested `Base::Block` Pass-1 `TypeDecl` hoisting bypass & reverse stale contract ---
    // 1a. Outer contracted `T = Int where (n -> n > 0)` shadowed to `String` by a
    //     trailing `TypeDecl` hoisted in nested block Pass 1 must not attach a
    //     stale `Int` contract onto `x :: String` (prevents runtime type confusion).
    let r5_c1_type_confusion_safe: String = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type T = Int where (n -> n > 0)
read-x = () -> x
do
    mut x :: T = "ok"
    type T = String
end
x := "next"
read-x ()
"#,
        )
        .expect("R5-C1: hoisted nested-block TypeDecl to String must not attach stale Int contract");
    assert_eq!(r5_c1_type_confusion_safe, "next");

    // 1b. Outer uncontracted `T = Int` shadowed to contracted `Pos` by a trailing
    //     `TypeDecl` hoisted in nested block Pass 1 must enforce the contract on
    //     reassignment.
    let r5_c1_after_reassign = r#"
type Pos = Int where (n -> n > 0)
type T = Int
read-x = () -> x
do
    mut x :: T = 1
    type T = Pos
end
x := -5
read-x ()
"#;
    let err = Host::sandbox(100_000)
        .eval_str(r5_c1_after_reassign)
        .expect_err("R5-C1: nested block hoisted contract must fire on subsequent reassignment");
    assert!(
        err.to_string().contains("contract-failed"),
        "R5-C1 after-reassign expected :std/contract-failed, got: {}",
        err
    );

    // 1c. Reverse stale contract: outer contracted `T` shadowed to uncontracted `Int`
    //     by a trailing `TypeDecl` hoisted in nested block Pass 1 must not run outer contract.
    let r5_c1_reverse_stale: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type T = Int where (n -> n > 0)
read-x = () -> x
do
    mut x :: T = -1
    type T = Int
end
x := -10
read-x ()
"#,
        )
        .expect("R5-C1 reverse stale-contract case must not run outer Pos contract");
    assert_eq!(r5_c1_reverse_stale, -10);

    // --- R5-C2: `check_expr_record_update` and `std.map.update-in` intra-statement rebind bypasses ---
    // 2a. `std.map.update-in` infers `coll` before `transform`, while hoisting walks
    //     `transform` (`mut x :: T = 1`) before `coll` (`type T = ...; x := -5`).
    //     Because `BlockTypeRebindIndex` blocks at `usize::MAX` for any same-statement
    //     rebind, the pre-initialization reassignment in `coll` is rejected statically
    //     instead of bypassing `T`'s contract.
    let r5_c2_update_in_bypass = r#"
type T = Int
read-x = () -> x
_ = update-in [:a] 0 (do
    mut x :: T = 1
    n -> n
end) (do
    type T = Int where (n -> n > 0)
    x := -5
    { :a 1 }
end)
read-x ()
"#;
    let err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(r5_c2_update_in_bypass))
        .expect_err("R5-C2: std.map.update-in coll reassign before transform init must be rejected");
    assert!(
        err.to_string().contains("Cannot reassign forward-referenced"),
        "R5-C2 update-in expected forward-reassign rejection, got: {}",
        err
    );

    // 2b. `std.map.update-in` outer contracted `Int` shadowed to `String` inside `coll`
    //     must not attach a stale `Int` contract onto `x :: String` declared in `transform`.
    let r5_c2_update_in_string: String = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type T = Int where (n -> n > 0)
read-x = () -> x
_ = update-in [:a] 0 (do
    mut x :: T = "ok"
    n -> n
end) (do
    type T = String
    { :a 1 }
end)
x := "next"
read-x ()
"#,
        )
        .expect("R5-C2: update-in coll rebind to String must not attach stale Int contract");
    assert_eq!(r5_c2_update_in_string, "next");

    for (label, code) in [
        (
            "R5-C2c: NominalRecordUpdate base rebind enforces contract on field mut",
            r#"
record Rec = { a :: Int }
type Pos = Int where (n -> n > 0)
type T = Int
read-x = () -> x
_ = (Rec {
    ..(do
        type T = Pos
        Rec { a = 1 }
    end),
    a = do
        mut x :: T = 1
        2
    end
}) :: Rec
x := -5
read-x ()
"#,
        ),
        (
            "R5-C2d: std.map.update-in coll rebind enforces contract on transform mut",
            r#"
type Pos = Int where (n -> n > 0)
type T = Int
read-x = () -> x
_ = update-in [:a] 0 (do
    mut x :: T = 1
    n -> n
end) (do
    type T = Pos
    { :a 1 }
end)
x := -5
read-x ()
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .eval_str(code)
            .expect_err(&format!("{} must raise :std/contract-failed", label));
        assert!(
            err.to_string().contains("contract-failed"),
            "{}: expected :std/contract-failed, got: {}",
            label,
            err
        );
    }

    let r5_c2_record_update_string: String = Host::sandbox(100_000)
        .eval_str_as(
            r#"
record Rec = { a :: Int }
type T = Int where (n -> n > 0)
read-x = () -> x
_ = (Rec {
    ..(do
        type T = String
        Rec { a = 1 }
    end),
    a = do
        mut x :: T = "ok"
        2
    end
}) :: Rec
x := "next"
read-x ()
"#,
        )
        .expect("R5-C2: NominalRecordUpdate base rebind to String must not attach stale Int contract");
    assert_eq!(r5_c2_record_update_string, "next");

    let r5_c2_update_in_reverse: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
type T = Int where (n -> n > 0)
read-x = () -> x
_ = update-in [:a] 0 (do
    mut x :: T = -1
    n -> n
end) (do
    type T = Int
    { :a 1 }
end)
x := -10
read-x ()
"#,
        )
        .expect("R5-C2 reverse stale-contract update-in case must not run stale outer contract");
    assert_eq!(r5_c2_update_in_reverse, -10);

    // --- R5-H1: All 3 post-inference `is_non_expansive` call sites ---
    // Site 1 (`infer_block_forward_assign`) and Site 2 (`infer_block_clamp_forward_stmt`):
    for (label, code) in [
        (
            "R5-H1 site 1a: infer_block_forward_assign contract shadowed via use",
            r#"
clean-dep = module do
    @pub { Any-Opt }
    type Any-Opt[a] = Option[a]
end
type Any-Opt[a] = Option[a] where _ -> true
use-x = () -> x
x = do
    _ = None :: Any-Opt[_]
    use clean-dep.{ Any-Opt }
    None
end
_ = use-x
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "R5-H1 site 1b: infer_block_forward_assign refutable Some shadowed via use",
            r#"
clean-dep = module do
    @pub { Only }
    type Only = | Some Int
end
use-x = () -> x
x = do
    Some _ = None
    use clean-dep.{ Only }
    None
end
_ = use-x
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "R5-H1 site 2a: infer_block_clamp_forward_stmt contract shadowed via use",
            r#"
clean-dep = module do
    @pub { Any-Opt }
    type Any-Opt[a] = Option[a]
end
type Any-Opt[a] = Option[a] where _ -> true
use-z = () -> z
y = do
    _ = None :: Any-Opt[_]
    use clean-dep.{ Any-Opt }
    None
end
z = 1
_ = use-z
(y :: Option[Int], y :: Option[String])
"#,
        ),
        (
            "R5-H1 site 2b: infer_block_clamp_forward_stmt refutable Some shadowed via use",
            r#"
clean-dep = module do
    @pub { Only }
    type Only = | Some Int
end
use-z = () -> z
y = do
    Some _ = None
    use clean-dep.{ Only }
    None
end
z = 1
_ = use-z
(y :: Option[Int], y :: Option[String])
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!(
                "{} must remain expansive and refuse polymorphic generalization",
                label
            ));
        let msg = err.to_string();
        assert!(
            !msg.contains("Unknown type") && msg.contains("Int") && msg.contains("String"),
            "{}: expected monomorphic Int/String error, got: {}",
            label,
            msg
        );
    }

    // Site 3 (`infer_module_detailed` + `prune_unused_pure_deps`):
    {
        let clean_dep = Module::from_parts(
            Source::named("@pub { Only }\ntype Only = | Some Int\n", "clean_dep.kk"),
            Vec::new(),
        )
        .with_name("clean_dep");
        let bad_dep = Module::from_parts(
            Source::named(
                "@pub { ok }\nSome _ = None\nuse clean_dep.{ Only }\nok = 1\n",
                "bad_dep.kk",
            ),
            vec![clean_dep],
        )
        .with_name("bad_dep");
        let root = Module::from_parts(
            Source::named("use bad_dep\n42\n", "main.kk"),
            vec![bad_dep],
        );

        let mut cache = ModuleCache::new();
        compile_module_with_prelude_cache(&root, &mut cache)
            .expect("R5-H1 site 3 separate-compilation graph must compile");
        let bad_iface = cache
            .values()
            .find(|m| m.interface.canonical_name == "bad_dep")
            .expect("bad_dep cached");
        assert!(
            !bad_iface.interface.is_pure_init,
            "R5-H1 site 3: bad_dep with `Some _ = None; use clean_dep.{{ Only }}` must have is_pure_init == false"
        );

        let mut host = Host::sandbox(300_000);
        let bc = host
            .compile_module_bytecode(&root)
            .expect("R5-H1 site 3 root must compile");
        let err = host
            .run_bytecode(bc)
            .expect_err("R5-H1 site 3: prune_unused_pure_deps must NOT prune bad_dep");
        match err {
            HostError::Runtime(trace) => {
                assert!(
                    trace.to_string().contains("Pattern Matching Error"),
                    "R5-H1 site 3 expected Runtime Pattern Matching Error, got: {}",
                    trace
                );
            }
            other => panic!(
                "R5-H1 site 3 expected runtime pattern matching error, got: {:?}",
                other
            ),
        }
    }

    // --- R5-H2: `check_expr_record_update` and `NominalRecordUpdate` infer `base` before `fields` ---
    // (Direct `SST::Base(Base::RecordUpdate)` coverage against `check_expr_record_update`
    // lives in `infer.rs::w13a2_r5_rebind_index_shadowed_adt_and_expr_type_decl`.)
    let r5_h2_grammar_record_update_err = Host::sandbox(100_000)
        .eval_str(
            r#"
type Pos = Int where (n -> n > 0)
base-g = grammar do
    rule a { 'a' }
end
_ = (grammar do
    ..(do
        _ = (-1) :: Pos
        base-g
    end)
    rule b { 'b' }
end) :: { a :: Regex, b :: Regex }
1
"#,
        )
        .expect_err("R5-H2: bidirectional grammar Base::RecordUpdate must infer base before fields");
    assert!(
        r5_h2_grammar_record_update_err
            .to_string()
            .contains("contract-failed"),
        "R5-H2 grammar Base::RecordUpdate expected :std/contract-failed, got: {}",
        r5_h2_grammar_record_update_err
    );

    let r5_h2_base_contract_err = Host::sandbox(100_000)
        .eval_str(
            r#"
record Rec = { a :: Int }
type Pos = Int where (n -> n > 0)
(Rec {
    ..(do
        _ = (-1) :: Pos
        Rec { a = 1 }
    end),
    a = do
        type Pos = Int
        2
    end
}) :: Rec
"#,
        )
        .expect_err("R5-H2: base contract must run before fields shadow Pos");
    assert!(
        r5_h2_base_contract_err.to_string().contains("contract-failed"),
        "R5-H2 base contract expected :std/contract-failed, got: {}",
        r5_h2_base_contract_err
    );

    let r5_h2_field_sees_base_decl_err = Host::sandbox(100_000)
        .eval_str(
            r#"
record Rec = { a :: Int }
type Pos = Int where (n -> n > 0)
type T = Int
(Rec {
    ..(do
        type T = Pos
        Rec { a = 1 }
    end),
    a = (-1) :: T
}) :: Rec
"#,
        )
        .expect_err("R5-H2: fields must observe TypeDecl evaluated in base");
    assert!(
        r5_h2_field_sees_base_decl_err
            .to_string()
            .contains("contract-failed"),
        "R5-H2 field seeing base TypeDecl expected :std/contract-failed, got: {}",
        r5_h2_field_sees_base_decl_err
    );

    // --- R5-H3: Zero-dependency trailing `TypeDecl` inside `(do ... end) :: (() | String)` ---
    for (label, code) in [
        (
            "R5-H3a: trailing TypeDecl shadowing contracted alias under check_expr_block",
            r#"
type Any-Opt[a] = Option[a] where _ -> true
x = do
    _ = (do
        _ = None :: Any-Opt[_]
        type Any-Opt[a] = Option[a]
    end) :: (() | String)
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "R5-H3b: trailing TypeDecl shadowing multi-variant Some under check_expr_block",
            r#"
x = do
    _ = (do
        Some _ = None
        type Only = | Some Int
    end) :: (() | String)
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!(
                "{} must fail closed and refuse generalization",
                label
            ));
        let msg = err.to_string();
        assert!(
            !msg.contains("Unknown type") && msg.contains("Int") && msg.contains("String"),
            "{}: expected monomorphic Int/String error, got: {}",
            label,
            msg
        );
    }

    // Zero-dep separate-compilation `prune_unused_pure_deps` check for R5-H3b:
    {
        let bad_trailing = Module::from_parts(
            Source::named(
                "@pub { ok }\n_ = (do\n    Some _ = None\n    type Only = | Some Int\nend) :: (() | String)\nok = 1\n",
                "bad_trailing.kk",
            ),
            Vec::new(),
        )
        .with_name("bad_trailing");
        let root = Module::from_parts(
            Source::named("use bad_trailing\n42\n", "main.kk"),
            vec![bad_trailing],
        );
        let mut cache = ModuleCache::new();
        compile_module_with_prelude_cache(&root, &mut cache)
            .expect("R5-H3b separate-compilation graph must compile");
        let iface = cache
            .values()
            .find(|m| m.interface.canonical_name == "bad_trailing")
            .expect("bad_trailing cached");
        assert!(
            !iface.interface.is_pure_init,
            "R5-H3b: zero-dep module with failing trailing TypeDecl block must have is_pure_init == false"
        );
        let mut host = Host::sandbox(300_000);
        let bc = host
            .compile_module_bytecode(&root)
            .expect("R5-H3b root must compile");
        let err = host
            .run_bytecode(bc)
            .expect_err("R5-H3b: prune_unused_pure_deps must NOT prune bad_trailing");
        assert!(
            err.to_string().contains("Pattern Matching Error"),
            "R5-H3b expected Runtime Pattern Matching Error, got: {}",
            err
        );
    }

    // --- R5-M1: `infer_assign_compound_pat` checks `is_pattern_non_expansive` pre and post RHS ---
    for (label, code) in [
        (
            "R5-M1a: top-level refutable ADT destructuring `(Some _, x) = (Some 1, None)`",
            r#"
(Some _, x) = (Some 1, None)
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "R5-M1b: top-level refutable literal destructuring `(1, x) = (1, None)`",
            r#"
(1, x) = (1, None)
(x :: Option[Int], x :: Option[String])
"#,
        ),
        (
            "R5-M1c: compound destructuring whose RHS shadows single-variant ctor to multi-variant",
            r#"
type Only = | Tag Int
(Tag _, x) = do
    type Multi = | Tag Int | Other
    (Tag 1, None)
end
(x :: Option[Int], x :: Option[String])
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!(
                "{} must stay monomorphic and refuse generalization",
                label
            ));
        let msg = err.to_string();
        assert!(
            !msg.contains("Unknown type") && msg.contains("Int") && msg.contains("String"),
            "{}: expected monomorphic Int/String error, got: {}",
            label,
            msg
        );
    }

    // R5-M1 positive control: irrefutable single-variant compound destructuring still generalizes.
    Host::sandbox(100_000)
        .eval_str(
            r#"
type Only = | Tag Int
(Tag _, x) = (Tag 1, None)
(x :: Option[Int], x :: Option[String])
"#,
        )
        .expect("R5-M1 positive control: irrefutable single-variant destructuring must generalize");

    // --- R5-A-L1: Shadowed ADT missing constructor fails closed in `is_non_expansive` ---
    // (Direct `label_ctor_may_have_contract` and `is_pattern_non_expansive` unit coverage
    // against a shadowed ADT missing the tag lives in
    // `infer.rs::w13a2_r5_rebind_index_shadowed_adt_and_expr_type_decl`.)
    let r5_a_l1_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(
            r#"
type Pos = Int where (n -> n > 0)
type Wrap = | Tag Pos
type Wrap = | Other Int
x = do
    _ = do
        _ = Tag 1
        type Later = | Tag Pos
    end
    None
end
(x :: Option[Int], x :: Option[String])
"#,
        ))
        .expect_err("R5-A-L1: shadowed ADT missing Tag must fail closed and refuse generalization");
    assert!(
        !r5_a_l1_err.to_string().contains("Unknown type")
            && !r5_a_l1_err.to_string().contains("Unknown constructor")
            && r5_a_l1_err.to_string().contains("Int")
            && r5_a_l1_err.to_string().contains("String"),
        "R5-A-L1 expected monomorphic Int/String error, got: {}",
        r5_a_l1_err
    );

    // --- R5-B-L1: Expression-position `TypeDecl` refreshes pending forward `mut` contracts ---
    let r5_b_l1_err = Host::sandbox(100_000)
        .eval_str(
            r#"
read-x = () -> x
_ = (do
    _ = 1
    type Pos = Int where (n -> n > 0)
end) :: (() | String)
mut x :: Pos = 1
x := -5
read-x ()
"#,
        )
        .expect_err("R5-B-L1: expression-position TypeDecl must enforce Pos on forward mut");
    assert!(
        r5_b_l1_err.to_string().contains("contract-failed"),
        "R5-B-L1 expected :std/contract-failed, got: {}",
        r5_b_l1_err
    );

    let r5_b_l1_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
read-x = () -> x
_ = (do
    _ = 1
    type Pos = Int where (n -> n > 0)
end) :: (() | String)
mut x :: Pos = 1
x := 17
read-x ()
"#,
        )
        .expect("R5-B-L1 positive control must succeed");
    assert_eq!(r5_b_l1_ok, 17);
}

#[test]
fn wave13a2_audit_round7_remediation_regressions() {
    use kikkoscript::{Host, HostError, Source};

    // --- R7-C1: Deferred trait constraints and non-scoped RHS bindings in single-sym assign ---
    // Both `Boom` (`k "not an int"`) and `Same` (`Obj.magic`: `forged = (magic 42) :: String`)
    // must fail cleanly at compile time, both with and without `use-g` / `use-later`.
    for (label, code) in [
        (
            "R7-C1 Boom with use-g (deferred constraint + non-scoped RHS binding)",
            r#"
trait Boom[a] = do
    boom :: a -> Int
end
impl Boom for Int do
    boom = x -> x + 1
end
outer = do
    (f, _) = (x -> boom x, 0)
    g = x -> f x
    ()
end
k = x -> g x
use-g = g 1
k "not an int"
"#,
        ),
        (
            "R7-C1 Boom without use-g (deferred constraint + non-scoped RHS binding)",
            r#"
trait Boom[a] = do
    boom :: a -> Int
end
impl Boom for Int do
    boom = x -> x + 1
end
outer = do
    (f, _) = (x -> boom x, 0)
    g = x -> f x
    ()
end
k = x -> g x
k "not an int"
"#,
        ),
        (
            "R7-C1 Boom direct leak returning f (rhs_bound clamped before generalize_checked)",
            r#"
trait Boom[a] = do
    boom :: a -> Int
end
impl Boom for Int do
    boom = x -> x + 1
end
k = do
    (f, _) = (x -> boom x, 0)
    f
end
use-g = k 1
f "not an int"
"#,
        ),
        (
            "R7-C1 Same[Int, Int] Obj.magic with use-later",
            r#"
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Int, Int] do
    cast = x -> x
end
outer = do
    (f, _) = (x -> cast x, 0)
    ()
end
magic = x -> f x
use-later = (f 1) :: Int
forged = (magic 42) :: String
forged
"#,
        ),
        (
            "R7-C1 Same[Int, Int] Obj.magic without use-later",
            r#"
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Int, Int] do
    cast = x -> x
end
outer = do
    (f, _) = (x -> cast x, 0)
    ()
end
magic = x -> f x
forged = (magic 42) :: String
forged
"#,
        ),
        (
            "R7-C1 Same[Wrap[a], Wrap[a]] Obj.magic without use-later",
            r#"
record Wrap[a] = { v :: a }
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Wrap[a], Wrap[a]] do
    cast = x -> x
end
outer = do
    (f, _) = (x -> (cast (Wrap { v = x })).v, 0)
    ()
end
magic = x -> f x
forged = (magic 42) :: String
forged
"#,
        ),
        (
            "R7-C1 Same[Wrap[a], Wrap[a]] Obj.magic with use-later",
            r#"
record Wrap[a] = { v :: a }
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Wrap[a], Wrap[a]] do
    cast = x -> x
end
outer = do
    (f, _) = (x -> (cast (Wrap { v = x })).v, 0)
    ()
end
magic = x -> f x
use-later = (f 1) :: Int
forged = (magic 42) :: String
forged
"#,
        ),
        (
            "R7-C1 Same[Wrap[a], Wrap[a]] Obj.magic via magic bound inside outer block",
            r#"
record Wrap[a] = { v :: a }
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Wrap[a], Wrap[a]] do
    cast = x -> x
end
outer = do
    (f, _) = (x -> (cast (Wrap { v = x })).v, 0)
    magic = x -> f x
    ()
end
forged = (magic 42) :: String
forged
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!("{} must fail at compile time", label));
        let msg = err.to_string();
        assert!(
            matches!(err, HostError::Syntax(_))
                && (msg.contains("Type mismatch")
                    || msg.contains("No `impl` of trait")
                    || msg.contains("Ambiguous type")
                    || (msg.contains("Int") && msg.contains("String"))),
            "{}: expected static type/trait error (not parse error), got: {}",
            label,
            msg
        );
    }

    // R7-C1 positive controls: consistent monomorphic calls for both `Boom` and `Same` succeed.
    let r7_c1_boom_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
trait Boom[a] = do
    boom :: a -> Int
end
impl Boom for Int do
    boom = x -> x + 1
end
outer = do
    (f, _) = (x -> boom x, 0)
    g = x -> f x
    ()
end
k = x -> g x
k 41
"#,
        )
        .expect("R7-C1 Boom positive control: consistent Int call must succeed");
    assert_eq!(r7_c1_boom_ok, 42);

    let r7_c1_same_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
record Wrap[a] = { v :: a }
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Wrap[a], Wrap[a]] do
    cast = x -> x
end
outer = do
    (f, _) = (x -> (cast (Wrap { v = x })).v, 0)
    ()
end
magic = x -> f x
(magic 42) :: Int
"#,
        )
        .expect("R7-C1 Same positive control: consistent Int -> Int call must succeed");
    assert_eq!(r7_c1_same_ok, 42);

    // R7-C1 effect-row clamping on deferred wanted constraints (`wc.effect`):
    // a deferred effect-parameterized trait constraint must clamp its effect row var
    // down to the enclosing scope so a sibling wrapper cannot strip `Tick`.
    let r7_c1_eff_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(
            r#"
effect Tick
trait Eff-Boom[a] can e = do
    eff-boom :: a -> Int can e
end
impl Eff-Boom for Int can Tick do
    eff-boom = x -> do
        Tick ()
        x + 1
    end
end
outer = do
    (f, _) = (x -> eff-boom x, 0)
    ()
end
k = x -> f x
use-f = () -> f 1
pure-k :: Int -> Int
pure-k = x -> k x
pure-k 41
"#,
        ))
        .expect_err("R7-C1 Eff-Boom: deferred effect row var must stay clamped and reject pure Int -> Int");
    let r7_c1_eff_msg = r7_c1_eff_err.to_string();
    assert!(
        matches!(r7_c1_eff_err, HostError::Syntax(_))
            && (r7_c1_eff_msg.contains("Tick") || r7_c1_eff_msg.contains("Effect")),
        "R7-C1 Eff-Boom: expected effect/Tick error, got: {}",
        r7_c1_eff_msg
    );

    // --- R7-H1 / R7-M1: Nominal record / struct-variant non-expansive checks ---
    // Variant A (inline wildcard module introducing contracted record Foo + imported
    // ADT struct variant Foo, plus outer contracted record Foo) and Variant B
    // (inline wildcard module introducing contracted record Foo + local ADT struct
    // variant Foo) must stay expansive and refuse generalization.
    for (label, code) in [
        (
            "R7-H1 Variant A: inline wildcard use + imported struct variant Foo",
            r#"
m-adt = module do
    @pub { SomeAdt }
    type SomeAdt = | Foo { x :: Int }
end
y = do
    m-local = module do
        @pub { Foo }
        record Foo = { x :: Int } where r -> r.x > 0
    end
    use m-local.{ .. }
    use m-adt.{ SomeAdt }
    _ = Foo { x = 1 }
    None
end
(y :: Option[Int], y :: Option[String])
"#,
        ),
        (
            "R7-H1 Variant A (outer): outer contracted record Foo vs imported struct variant Foo",
            r#"
record Foo = { x :: Int } where r -> r.x > 0
m-adt = module do
    @pub { SomeAdt }
    type SomeAdt = | Foo { x :: Int }
end
y = do
    use m-adt.{ SomeAdt }
    _ = Foo { x = 1 }
    None
end
(y :: Option[Int], y :: Option[String])
"#,
        ),
        (
            "R7-H1 Variant B: inline wildcard use before nested local ADT struct variant Foo",
            r#"
y = do
    m-local = module do
        @pub { Foo }
        record Foo = { x :: Int } where r -> r.x > 0
    end
    use m-local.{ .. }
    _ = do
        type T = | Foo { x :: Int }
        Foo { x = 1 }
    end
    None
end
(y :: Option[Int], y :: Option[String])
"#,
        ),
        (
            "R7-M1 Variant B (Pattern::Record): inline wildcard use introducing multi-variant Foo before local single-variant Foo",
            r#"
y = do
    m-local = module do
        @pub { Multi }
        type Multi = | Foo { x :: Int } | Other
    end
    use m-local.{ .. }
    _ = do
        type T = | Foo { x :: Int }
        Foo { x = _ } = Foo { x = 1 }
        ()
    end
    None
end
(y :: Option[Int], y :: Option[String])
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!(
                "{} must stay expansive and refuse generalization",
                label
            ));
        let msg = err.to_string();
        assert!(
            matches!(err, HostError::Syntax(_))
                && !msg.contains("Unknown type")
                && !msg.contains("Unknown constructor")
                && msg.contains("Int")
                && msg.contains("String"),
            "{}: expected static monomorphic Int/String error, got: {}",
            label,
            msg
        );
    }

    // --- R7-B-L1: Arm-scoped assignments inside `impl` / `type ... where ...` ---
    // An assignment inside a contract predicate or impl method body must not shadow
    // the enclosing block's real forward-referenced definition site.
    let r7_b_l1_ok: i64 = Host::sandbox(100_000)
        .eval_str_as(
            r#"
read-x = () -> x
type Pos = Int where (n -> do
    y = 1
    n + y > 0
end)
trait Tag[a] = do
    tag-val :: a -> Int
end
impl Tag for Int do
    tag-val = n -> do
        z = 2
        n + z
    end
end
mut x :: Pos = 10
x := 40
tag-val (read-x ())
"#,
        )
        .expect("R7-B-L1: arm-scoped assignments in TypeDecl/Impl must not disrupt forward mut");
    assert_eq!(r7_b_l1_ok, 42);
}

#[test]
fn w13a2_round8_audit_remediation_regressions() {
    // --- R8-B-C1: Deferred `WantedConstraint` must never leak `gen_row_set` ---
    // (1a) 18-line `Eff-Boom` `Tick` pure-call exploit: `inner = () -> eff-boom x`
    //      must abstract `Eff-Boom[?a] can ?e_inner` rather than deferring it with
    //      an orphaned `?e_inner` while leaving `inner` unconstrained.
    let r8_b_c1_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(
            r#"
effect Tick
trait Eff-Boom[a] can e = do
    eff-boom :: a -> Int can e
end
impl Eff-Boom for Int can Tick do
    eff-boom = x -> do
        Tick ()
        x + 1
    end
end
outer = x -> do
    inner = () -> eff-boom x
    pure-inner :: () -> Int = () -> inner ()
    pure-inner ()
end
outer 41
"#,
        ))
        .expect_err("R8-B-C1: pure-inner calling inner must reject unhandled Tick at compile time");
    let r8_b_c1_msg = r8_b_c1_err.to_string();
    assert!(
        matches!(r8_b_c1_err, HostError::Syntax(_))
            && (r8_b_c1_msg.contains("Tick") || r8_b_c1_msg.contains("Effect")),
        "R8-B-C1: expected Effect/Tick error, got: {}",
        r8_b_c1_msg
    );

    // (1b) Same `Eff-Boom` pure-call exploit inside an explicitly annotated
    //      `outer :: Eff-Boom[a] can e => a -> Int can e` (verifies local
    //      `GivenDict` unification cannot leave an outer-level row var quantified
    //      in `inner`'s scheme).
    let r8_b_c1_given_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(
            r#"
effect Tick
trait Eff-Boom[a] can e = do
    eff-boom :: a -> Int can e
end
impl Eff-Boom for Int can Tick do
    eff-boom = x -> do
        Tick ()
        x + 1
    end
end
outer :: Eff-Boom[a] can e => a -> Int can e = x -> do
    inner = () -> eff-boom x
    pure-inner :: () -> Int = () -> inner ()
    pure-inner ()
end
outer 41
"#,
        ))
        .expect_err("R8-B-C1 (explicit outer GivenDict): pure-inner must fail statically");
    let r8_b_c1_given_msg = r8_b_c1_given_err.to_string();
    assert!(
        matches!(r8_b_c1_given_err, HostError::Syntax(_))
            && (r8_b_c1_given_msg.contains("specialized")
                || r8_b_c1_given_msg.contains("Effect")
                || r8_b_c1_given_msg.contains("Tick")),
        "R8-B-C1 (explicit outer): expected specialized-effect or Effect error, got: {}",
        r8_b_c1_given_msg
    );

    // (1c) Explicit annotation on `inner` omitting the `Eff-Boom` constraint must
    //      reject with a missing trait constraint diagnostic.
    let r8_b_c1_ann_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(
            r#"
effect Tick
trait Eff-Boom[a] can e = do
    eff-boom :: a -> Int can e
end
impl Eff-Boom for Int can Tick do
    eff-boom = x -> do
        Tick ()
        x + 1
    end
end
outer = x -> do
    inner :: () -> Int can e = () -> eff-boom x
    inner ()
end
outer 41
"#,
        ))
        .expect_err("R8-B-C1 (explicit inner missing bound): must fail statically");
    let r8_b_c1_ann_msg = r8_b_c1_ann_err.to_string();
    assert!(
        matches!(r8_b_c1_ann_err, HostError::Syntax(_))
            && r8_b_c1_ann_msg.contains("Missing trait constraint"),
        "R8-B-C1 (explicit inner): expected Missing trait constraint error, got: {}",
        r8_b_c1_ann_msg
    );

    // (1d) Positive effectful controls: calling `inner` from an open-row helper
    //      propagates `Tick` into `outer`, which executes cleanly under `handle`.
    for (label, code) in [
        (
            "R8-B-C1 positive control (inferred outer)",
            r#"
effect Tick
trait Eff-Boom[a] can e = do
    eff-boom :: a -> Int can e
end
impl Eff-Boom for Int can Tick do
    eff-boom = x -> do
        Tick ()
        x + 1
    end
end
outer = x -> do
    inner = () -> eff-boom x
    eff-inner = () -> inner ()
    eff-inner ()
end
handle do
    outer 41
end with k do
    | Tick () -> k.resume ()
end
"#,
        ),
        (
            "R8-B-C1 positive control (explicit outer)",
            r#"
effect Tick
trait Eff-Boom[a] can e = do
    eff-boom :: a -> Int can e
end
impl Eff-Boom for Int can Tick do
    eff-boom = x -> do
        Tick ()
        x + 1
    end
end
outer :: Eff-Boom[a] can e => a -> Int can e = x -> do
    inner = () -> eff-boom x
    eff-inner = () -> inner ()
    eff-inner ()
end
handle do
    outer 41
end with k do
    | Tick () -> k.resume ()
end
"#,
        ),
    ] {
        let got: i64 = Host::sandbox(100_000)
            .eval_str_as(code)
            .unwrap_or_else(|e| panic!("{label}: expected Ok(42), got: {e}"));
        assert_eq!(got, 42, "{label}: expected 42");
    }

    // --- R8-B-C2 + R8-A-C1: Clamped `ModuleExports.schemes` & non-dict `ScopedModule` ---
    // (2a) Panel B Bypass A: `__StdMapPathModule` (`@pub use std.map.{ assoc-in }`) + `Same`
    //      both directly at top level and inside a non-expansive `do ... end` RHS.
    for (label, code) in [
        (
            "R8-B-C2 Bypass A (direct __StdMapPathModule + Same)",
            r#"
record Wrap[a] = { v :: a }
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Wrap[a], Wrap[a]] do
    cast = x -> x
end
m = module do
    @pub { f }
    @pub use std.map.{ assoc-in }
    (f, _) = (x -> (cast (Wrap { v = x })).v, 0)
end
magic = x -> m.f x
forged = (magic 42) :: String
forged
"#,
        ),
        (
            "R8-B-C2 Bypass A (nested block __StdMapPathModule + Same)",
            r#"
record Wrap[a] = { v :: a }
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Wrap[a], Wrap[a]] do
    cast = x -> x
end
outer = do
    m = module do
        @pub { f }
        @pub use std.map.{ assoc-in }
        (f, _) = (x -> (cast (Wrap { v = x })).v, 0)
    end
    ()
end
magic = x -> m.f x
forged = (magic 42) :: String
forged
"#,
        ),
        (
            "R8-B-C2 / R8-A-C1 Bypass B / Repro 1 (BadCast inside mod)",
            r#"
trait BadCast[a, b] = do
    bcast :: a -> b
end
impl BadCast for [Int, Int] do
    bcast = x -> x
end
m = module do
    @pub { f }
    (f, _) = (x -> bcast x, 0)
end
magic = x -> m.f x
forged = (magic 42) :: String
forged
"#,
        ),
        (
            "R8-A-C1 Repro 2 (mutual recursion inside mod rejecting String)",
            r#"
trait Boom[a] = do
    boom :: a -> Int
end
impl Boom for Int do
    boom = x -> x + 1
end
m = module do
    @pub { f }
    f = x -> g x
    g = x -> boom x
end
k = x -> m.f x
k "not an int"
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!("{label}: must be rejected at compile time"));
        let msg = err.to_string();
        assert!(
            matches!(err, HostError::Syntax(_))
                && (msg.contains("No `impl` of trait")
                    || msg.contains("Type mismatch")
                    || msg.contains("Ambiguous type")
                    || (msg.contains("Int") && msg.contains("String"))),
            "{label}: expected static type/trait error, got: {msg}"
        );
    }

    // (2b) Panel A Repro 3: `Eff-Boom` `Tick` inside `mod` rejected by pure `Int -> Int`.
    let r8_a_c1_repro3_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(
            r#"
effect Tick
trait Eff-Boom[a] can e = do
    eff-boom :: a -> Int can e
end
impl Eff-Boom for Int can Tick do
    eff-boom = x -> do
        Tick ()
        x + 1
    end
end
m = module do
    @pub { f }
    (f, _) = (x -> eff-boom x, 0)
end
pure-k :: Int -> Int = x -> m.f x
pure-k 41
"#,
        ))
        .expect_err("R8-A-C1 Repro 3: pure-k calling m.f must reject Tick at compile time");
    let r8_a_c1_repro3_msg = r8_a_c1_repro3_err.to_string();
    assert!(
        matches!(r8_a_c1_repro3_err, HostError::Syntax(_))
            && (r8_a_c1_repro3_msg.contains("Tick") || r8_a_c1_repro3_msg.contains("Effect")),
        "R8-A-C1 Repro 3: expected Effect/Tick error, got: {}",
        r8_a_c1_repro3_msg
    );

    // (2c) Annotated `ScopedModule` without explicit trait bounds must reject
    //      missing trait constraints rather than silently deferring quantified vars.
    let r8_ann_mod_err = Host::sandbox(100_000)
        .compile_bytecode(Source::source(
            r#"
trait Boom[a] = do
    boom :: a -> Int
end
impl Boom for Int do
    boom = x -> x + 1
end
m :: { f :: a -> Int } = module do
    @pub { f }
    (f, _) = (x -> boom x, 0)
end
m.f 41
"#,
        ))
        .expect_err("R8-B-C2: annotated ScopedModule missing Boom constraint must fail statically");
    assert!(
        matches!(r8_ann_mod_err, HostError::Syntax(_))
            && r8_ann_mod_err.to_string().contains("Missing trait constraint"),
        "R8-B-C2: expected Missing trait constraint error, got: {}",
        r8_ann_mod_err
    );

    // (2d) Runtime positive controls for R8-B-C2 / R8-A-C1:
    //      no dictionary-closure wrapping on `ScopedModule` (`m.f 41 == 42`),
    //      mutual recursion inside `mod` (`m.f 41 == 42`),
    //      `__StdMapPathModule` + `Same` consistent `Int`,
    //      effectful `Eff-Boom` inside `mod` under `handle`,
    //      and first-class polymorphic `m = module do @pub { x }; x = None end`.
    for (label, code) in [
        (
            "R8-A-C1 Repro 1 positive runtime control (destructuring inside mod)",
            r#"
trait Boom[a] = do
    boom :: a -> Int
end
impl Boom for Int do
    boom = x -> x + 1
end
m = module do
    @pub { f }
    (f, _) = (x -> boom x, 0)
end
m.f 41
"#,
        ),
        (
            "R8-A-C1 Repro 2 positive runtime control (mutual recursion inside mod)",
            r#"
trait Boom[a] = do
    boom :: a -> Int
end
impl Boom for Int do
    boom = x -> x + 1
end
m = module do
    @pub { f }
    f = x -> g x
    g = x -> boom x
end
m.f 41
"#,
        ),
        (
            "R8-B-C2 Bypass A positive runtime control (__StdMapPathModule + Same Int)",
            r#"
record Wrap[a] = { v :: a }
trait Same[a, b] = do
    cast :: a -> b
end
impl Same for [Wrap[a], Wrap[a]] do
    cast = x -> x
end
m = module do
    @pub { f }
    @pub use std.map.{ assoc-in }
    (f, _) = (x -> (cast (Wrap { v = x })).v, 0)
end
magic = x -> m.f x
(magic 42) :: Int
"#,
        ),
        (
            "R8-A-C1 Repro 3 positive runtime control (Eff-Boom inside mod under handle)",
            r#"
effect Tick
trait Eff-Boom[a] can e = do
    eff-boom :: a -> Int can e
end
impl Eff-Boom for Int can Tick do
    eff-boom = x -> do
        Tick ()
        x + 1
    end
end
m = module do
    @pub { f }
    (f, _) = (x -> eff-boom x, 0)
end
handle do
    m.f 41
end with k do
    | Tick () -> k.resume ()
end
"#,
        ),
        (
            "R8-B-C2 positive control (first-class polymorphic module record)",
            r#"
m = module do
    @pub { x }
    x = None
end
get-x = r -> r.x
pair-a = (m.x :: Option[Int], m.x :: Option[String])
pair-b = ((get-x m) :: Option[Int], (get-x m) :: Option[String])
match (pair-a, pair-b) do
    | ((None, None), (None, None)) -> 42
    | _ -> 0
end
"#,
        ),
    ] {
        let got: i64 = Host::sandbox(100_000)
            .eval_str_as(code)
            .unwrap_or_else(|e| panic!("{label}: expected Ok(42), got: {e}"));
        assert_eq!(got, 42, "{label}: expected 42");
    }
}

#[test]
fn w13a2_round9_audit_remediation_regressions() {
    use kikkoscript::{compile_module_with_prelude_cache, Module, ModuleCache};

    // --- R9-C1: Restore `TraitBound.ty_vars ⊆ scheme.ty_vars` + fixpoint demotion ---
    // (1a) Path A (separate compilation, effectful trait unified via `mut cell` / `box`):
    //      `pure-k :: () -> Int = () -> a.f ()` must fail with unhandled `Secret`,
    //      while calling `a.f ()` under a `Secret` handler returns `42` (never a `Function`).
    {
        let mod_a_cell = Module::from_parts(
            Source::named(
                r#"
@pub { Secret, f }
effect Secret
trait Doer[a] can e = do
    do-it :: a -> Int can e
end
impl Doer for Int can Secret do
    do-it = x -> do
        Secret ()
        x + 1
    end
end
mut cell = None
f = () -> match cell do
    | Some x -> do-it x
    | None -> 0
end
cell := Some 41
"#,
                "r9_c1_a_cell.kk",
            ),
            Vec::new(),
        )
        .with_name("r9_c1_a_cell");

        let mod_b_pure = Module::from_parts(
            Source::named(
                r#"
use r9_c1_a_cell
pure-k :: () -> Int = () -> r9_c1_a_cell.f ()
pure-k ()
"#,
                "r9_c1_b_pure.kk",
            ),
            vec![mod_a_cell.clone()],
        );
        let pure_err = Host::sandbox(200_000)
            .compile_module_bytecode(&mod_b_pure)
            .expect_err("R9-C1 Path A: pure caller of a.f must reject unhandled Secret");
        let pure_msg = pure_err.to_string();
        assert!(
            matches!(pure_err, HostError::Syntax(_))
                && (pure_msg.contains("Secret") || pure_msg.contains("Effect")),
            "R9-C1 Path A: expected Effect/Secret error, got: {}",
            pure_msg
        );

        let mod_b_handled = Module::from_parts(
            Source::named(
                r#"
use r9_c1_a_cell.{ Secret, f }
handle do
    f ()
end with k do
    | Secret () -> k.resume ()
end
"#,
                "r9_c1_b_handled.kk",
            ),
            vec![mod_a_cell],
        );
        let mut host = Host::sandbox(200_000);
        let bc = host
            .compile_module_bytecode(&mod_b_handled)
            .expect("R9-C1 Path A: handled caller must compile cleanly");
        let val = host
            .run_bytecode(bc)
            .expect("R9-C1 Path A: handled caller must evaluate cleanly");
        assert_eq!(
            val,
            Data::Integer(42),
            "R9-C1 Path A: expected 42 (not a Closure/Function), got: {:?}",
            val
        );
    }

    // (1b) Path A with expansive empty list `box = (x -> x) []` unified later.
    {
        let mod_a_box = Module::from_parts(
            Source::named(
                r#"
@pub { Secret, f }
effect Secret
trait Doer[a] can e = do
    do-it :: a -> Int can e
end
impl Doer for Int can Secret do
    do-it = x -> do
        Secret ()
        x + 1
    end
end
box = (x -> x) []
f = () -> match box do
    | [x, ..] -> do-it x
    | [] -> 0
end
_ = [41, ..box]
"#,
                "r9_c1_a_box.kk",
            ),
            Vec::new(),
        )
        .with_name("r9_c1_a_box");

        let mod_b_pure = Module::from_parts(
            Source::named(
                r#"
use r9_c1_a_box
pure-k :: () -> Int = () -> r9_c1_a_box.f ()
pure-k ()
"#,
                "r9_c1_b_box_pure.kk",
            ),
            vec![mod_a_box.clone()],
        );
        let pure_err = Host::sandbox(200_000)
            .compile_module_bytecode(&mod_b_pure)
            .expect_err("R9-C1 Path A (box): pure caller must reject unhandled Secret");
        assert!(
            matches!(pure_err, HostError::Syntax(_))
                && (pure_err.to_string().contains("Secret")
                    || pure_err.to_string().contains("Effect")),
            "R9-C1 Path A (box): expected Effect/Secret error, got: {}",
            pure_err
        );

        let mod_b_ok = Module::from_parts(
            Source::named(
                r#"
use r9_c1_a_box.{ Secret, f }
handle do
    f ()
end with k do
    | Secret () -> k.resume ()
end
"#,
                "r9_c1_b_box_ok.kk",
            ),
            vec![mod_a_box],
        );
        let mut host = Host::sandbox(200_000);
        let bc = host
            .compile_module_bytecode(&mod_b_ok)
            .expect("R9-C1 Path A (box): handled caller must compile cleanly");
        let val = host
            .run_bytecode(bc)
            .expect("R9-C1 Path A (box): handled caller must run cleanly");
        assert_eq!(
            val,
            Data::Integer(0),
            "R9-C1 Path A (box): expected 0, got: {:?}",
            val
        );
    }

    // (1c) Path B (separate compilation, ununified outer var): module `a` must fail
    //      closed with an unresolved trait error rather than exporting `trait_bounds: []`.
    {
        let mod_a_free = Module::from_parts(
            Source::named(
                r#"
@pub { f }
effect Secret
trait Doer[a] can e = do
    do-it :: a -> Int can e
end
impl Doer for Int can Secret do
    do-it = x -> do
        Secret ()
        x + 1
    end
end
box = (x -> x) []
f = () -> match box do
    | [x, ..] -> do-it x
    | [] -> 0
end
"#,
                "r9_c1_a_free.kk",
            ),
            Vec::new(),
        )
        .with_name("r9_c1_a_free");

        let mut cache = ModuleCache::new();
        let err = compile_module_with_prelude_cache(&mod_a_free, &mut cache)
            .expect_err("R9-C1 Path B: ununified outer var must fail closed at compile time");
        let msg = err.to_string();
        assert!(
            msg.contains("Doer") && (msg.contains("Ambiguous") || msg.contains("No `impl`")),
            "R9-C1 Path B: expected unresolved Doer trait error, got: {}",
            msg
        );
    }

    // (1d) Multi-parameter pure trait (`trait Pair[a, b]`) with outer `cell`/`box` and inner `y`:
    //      Path A resolves cleanly and evaluates to `42`; Path B fails closed at compile time.
    {
        let mod_a_pair_ok = Module::from_parts(
            Source::named(
                r#"
@pub { f }
trait Pair[a, b] = do
    pair-val :: a -> b -> Int
end
impl Pair for [Int, String] do
    pair-val = x -> _ -> x + 1
end
mut cell = None
f = y -> match cell do
    | Some x -> pair-val x y
    | None -> 0
end
cell := Some 41
"#,
                "r9_c1_pair_ok.kk",
            ),
            Vec::new(),
        )
        .with_name("r9_c1_pair_ok");

        let mod_b_pair_ok = Module::from_parts(
            Source::named(
                r#"
use r9_c1_pair_ok
r9_c1_pair_ok.f "hi"
"#,
                "r9_c1_pair_b.kk",
            ),
            vec![mod_a_pair_ok],
        );
        let mut host = Host::sandbox(200_000);
        let bc = host
            .compile_module_bytecode(&mod_b_pair_ok)
            .expect("R9-C1 multi-param Path A must compile cleanly");
        let val = host
            .run_bytecode(bc)
            .expect("R9-C1 multi-param Path A must evaluate cleanly");
        assert_eq!(
            val,
            Data::Integer(42),
            "R9-C1 multi-param Path A: expected 42, got: {:?}",
            val
        );

        let mod_a_pair_free = Module::from_parts(
            Source::named(
                r#"
@pub { f }
trait Pair[a, b] = do
    pair-val :: a -> b -> Int
end
impl Pair for [Int, String] do
    pair-val = x -> _ -> x + 1
end
box = (x -> x) []
f = y -> match box do
    | [x, ..] -> pair-val x y
    | [] -> 0
end
"#,
                "r9_c1_pair_free.kk",
            ),
            Vec::new(),
        )
        .with_name("r9_c1_pair_free");

        let mut cache = ModuleCache::new();
        let err = compile_module_with_prelude_cache(&mod_a_pair_free, &mut cache)
            .expect_err("R9-C1 multi-param Path B must fail closed at compile time");
        let msg = err.to_string();
        assert!(
            msg.contains("Pair") && (msg.contains("Ambiguous") || msg.contains("No `impl`")),
            "R9-C1 multi-param Path B: expected unresolved Pair error, got: {}",
            msg
        );
    }

    // (1e) Cascading fixpoint demotion: inner function has BOTH an initially-abstractable
    //      `To-String[y]` bound AND an unabstractable `Pair[(x, y)]` bound mentioning outer `x`;
    //      demoting `y` must also demote `To-String[y]` rather than leaving an orphaned bound.
    {
        let mod_a_cascade = Module::from_parts(
            Source::named(
                r#"
@pub { f }
trait Pair[a, b] = do
    pair-val :: a -> b -> Int
end
impl Pair for [Int, String] do
    pair-val = x -> s -> x + (str-len s)
end
mut cell = None
f = y -> do
    _ = to-string y
    match cell do
        | Some x -> pair-val x y
        | None -> 0
    end
end
cell := Some 40
"#,
                "r9_c1_cascade.kk",
            ),
            Vec::new(),
        )
        .with_name("r9_c1_cascade");

        let mod_b_cascade = Module::from_parts(
            Source::named(
                r#"
use r9_c1_cascade
r9_c1_cascade.f "hi"
"#,
                "r9_c1_cascade_b.kk",
            ),
            vec![mod_a_cascade],
        );
        let mut host = Host::sandbox(200_000);
        let bc = host
            .compile_module_bytecode(&mod_b_cascade)
            .expect("R9-C1 cascading fixpoint demotion must compile cleanly");
        let val = host
            .run_bytecode(bc)
            .expect("R9-C1 cascading fixpoint demotion must evaluate cleanly");
        assert_eq!(val, Data::Integer(42), "R9-C1 cascading demotion: expected 42");
    }

    // (1f) Positive control: `outer = x -> do f = () -> do-it x; f () end` generalizes cleanly.
    {
        let got: i64 = Host::sandbox(100_000)
            .eval_str_as(
                r#"
effect Secret
trait Doer[a] can e = do
    do-it :: a -> Int can e
end
impl Doer for Int can Secret do
    do-it = x -> do
        Secret ()
        x + 1
    end
end
outer = x -> do
    f = () -> do-it x
    f ()
end
handle do
    outer 41
end with k do
    | Secret () -> k.resume ()
end
"#,
            )
            .expect("R9-C1 positive control must generalize Doer[x] can ..e on outer");
        assert_eq!(got, 42);
    }

    // --- R9-B-C2: Prevent structural `Ty::Record` erasure of dict-ABI / trait-method exports ---
    for (label, code) in [
        (
            "R9-B-C2 mut mod constrained fn",
            r#"
mut m = module do
    @pub { f }
    f = x -> to-string x
end
m.f 1
"#,
        ),
        (
            "R9-B-C2 mut mod effect-polymorphic trait fn into pure fn",
            r#"
effect Boom-Eff
trait Boom[a] can e = do
    boom :: a -> Int can e
end
impl Boom for Int can Boom-Eff do
    boom = x -> do
        Boom-Eff ()
        x
    end
end
mut m = module do
    @pub { f }
    f = x -> boom x
end
pure-k :: Int -> Int = x -> m.f x
pure-k 1
"#,
        ),
        (
            "R9-B-C2 mut mod exported trait method",
            r#"
mut m = module do
    @pub { Foo, foo }
    trait Foo[a] = do
        foo :: a -> String
    end
    impl Foo for Int do
        foo = _ -> "ok"
    end
end
m.foo 1
"#,
        ),
        (
            "R9-B-C2 identity-function projection on constrained mod",
            r#"
m = module do
    @pub { f }
    f = x -> to-string x
end
id = x -> x
(id m).f 1
"#,
        ),
        (
            "R9-B-C2 tuple-projected constrained mod",
            r#"
m = module do
    @pub { f }
    f = x -> to-string x
end
(m, 0).0.f 1
"#,
        ),
        (
            "R9-B-C2 record-to-map on constrained mod",
            r#"
m = module do
    @pub { f }
    f = x -> to-string x
end
record-to-map m
"#,
        ),
        (
            "R9-B-C2 mut outer mod with nested constrained submod",
            r#"
mut m = module do
    @pub { sub }
    sub = module do
        @pub { f }
        f = x -> to-string x
    end
end
m.sub.f 1
"#,
        ),
        (
            "R9-B-C2 mut alias of nested constrained submod",
            r#"
m = module do
    @pub { sub }
    sub = module do
        @pub { f }
        f = x -> to-string x
    end
end
mut s = m.sub
s.f 1
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!("{label}: must be rejected statically"));
        assert!(
            matches!(err, HostError::Syntax(_)),
            "{label}: expected static Syntax error, got: {:?}",
            err
        );
    }

    // Separate-compilation `R9-B-C2`: imported module with constrained export must also
    // receive an opaque nominal value type for first-class uses while direct `a.f 1` succeeds.
    {
        let mod_a_dict = Module::from_parts(
            Source::named(
                r#"
@pub { f }
f = x -> to-string x
"#,
                "r9_b_c2_a.kk",
            ),
            Vec::new(),
        )
        .with_name("r9_b_c2_a");

        for (label, b_src) in [
            (
                "R9-B-C2 imported mod mut alias",
                "use r9_b_c2_a\nmut x = r9_b_c2_a\nx.f 1\n",
            ),
            (
                "R9-B-C2 imported mod id projection",
                "use r9_b_c2_a\nid = x -> x\n(id r9_b_c2_a).f 1\n",
            ),
            (
                "R9-B-C2 imported mod record-to-map",
                "use r9_b_c2_a\nrecord-to-map r9_b_c2_a\n",
            ),
        ] {
            let mod_b = Module::from_parts(
                Source::named(b_src, "r9_b_c2_b.kk"),
                vec![mod_a_dict.clone()],
            );
            let err = Host::sandbox(200_000)
                .compile_module_bytecode(&mod_b)
                .expect_err(&format!("{label}: must be rejected statically"));
            assert!(
                matches!(err, HostError::Syntax(_)),
                "{label}: expected static Syntax error, got: {:?}",
                err
            );
        }

        let mod_b_ok = Module::from_parts(
            Source::named("use r9_b_c2_a\nr9_b_c2_a.f 1\n", "r9_b_c2_b_ok.kk"),
            vec![mod_a_dict],
        );
        let mut host = Host::sandbox(200_000);
        let bc = host
            .compile_module_bytecode(&mod_b_ok)
            .expect("R9-B-C2 imported static projection must compile");
        let val = host
            .run_bytecode(bc)
            .expect("R9-B-C2 imported static projection must run");
        assert_eq!(val, Data::String("1".into()));
    }

    // Positive controls for `R9-B-C2`:
    {
        let got_str: String = Host::sandbox(100_000)
            .eval_str_as(
                r#"
m = module do
    @pub { f }
    f = x -> to-string x
end
m.f 1
"#,
            )
            .expect("R9-B-C2 positive control: immutable constrained mod must succeed");
        assert_eq!(got_str, "1");

        let got_int: i64 = Host::sandbox(100_000)
            .eval_str_as(
                r#"
mut m = module do
    @pub { g }
    g = x -> x + 1
end
m.g 1
"#,
            )
            .expect("R9-B-C2 positive control: mut plain unconstrained mod must succeed");
        assert_eq!(got_int, 2);
    }

    // --- R9-A-H1 / R10-M1: Thread `NonExpLocalEnv` into `portable_type_expr_has_contract_budgeted` ---
    // Uses non-expansive literal `0` (not unary `-1`, which is itself expansive)
    // so only contract detection causes monomorphization.
    for (label, code) in [
        (
            "R10-M1 forward outer alias to contracted Pos",
            r#"
type Alias = Pos
x = do
    _ = 0 :: Alias
    []
end
type Pos = Int where (n -> n > 0)
_ = [1, ..x]
_ = ["a", ..x]
0
"#,
        ),
        (
            "R10-M1 block-local forward alias to block-local contract Pos",
            r#"
x = do
    type Alias = Pos
    _ = 0 :: Alias
    type Pos = Int where (n -> n > 0)
    []
end
_ = [1, ..x]
_ = ["a", ..x]
0
"#,
        ),
        (
            "R10-M1 imported ADT payload referencing contracted Pos",
            r#"
m = module do
    @pub { Wrap }
    type Wrap = | Mk Pos
    type Pos = Int where (n -> n > 0)
end
x = do
    use m.{ Wrap }
    _ = Mk 0
    []
end
_ = [1, ..x]
_ = ["a", ..x]
0
"#,
        ),
    ] {
        let err = Host::sandbox(100_000)
            .compile_bytecode(Source::source(code))
            .expect_err(&format!(
                "{label}: expansive block must be monomorphic and reject Int vs String"
            ));
        let msg = err.to_string();
        assert!(
            matches!(err, HostError::Syntax(_))
                && !msg.contains("Unknown type")
                && msg.contains("Int")
                && msg.contains("String"),
            "{label}: expected monomorphic Int/String unification error, got: {}",
            msg
        );
    }

    // R10-M1 positive control: non-expansive `0 :: PlainAlias` generalizes cleanly.
    {
        let got: i64 = Host::sandbox(100_000)
            .eval_str_as(
                r#"
type PlainAlias = PlainPos
x = do
    type PlainPos = Int
    _ = 0 :: PlainAlias
    []
end
type PlainPos = Int
a = [1, ..x]
b = ["a", ..x]
if (a == [1]) and (b == ["a"]) do 1 else 0 end
"#,
            )
            .expect("R10-M1 positive control: 0 :: PlainAlias must generalize");
        assert_eq!(got, 1);
    }
}

#[test]
fn w13a2_round10_audit_remediation_regressions() {
    use kikkoscript::{Module, Session, SessionError};

    // --- R10-C1: Rebuild live arena constraints in `sync_scheme_after_resolve`
    //             and `resolve_scheme_for_export` ---
    {
        // (1a) Merged `record_constraints`: unifying `x` (has `a`) and `y` (has `b`)
        //      via unique multi-param impl must keep BOTH fields on the unified var.
        let rc_prefix = r#"
record OnlyA = { a :: Int }
record OnlyB = { b :: Int }
record BothAB = { a :: Int, b :: Int }
trait Same[a, b] = do
    same :: a -> b -> ()
end
impl Same for [List[a], List[a]] do
    same = _ -> _ -> ()
end
f = (x, y) -> do
    _ = x.a
    _ = y.b
    _ = same [x] [y]
    (x, y)
end
"#;
        for (label, call, expected_field) in [
            ("R10-C1 missing b", "f (OnlyA { a = 1 }, OnlyA { a = 1 })", "b"),
            ("R10-C1 missing a", "f (OnlyB { b = 1 }, OnlyB { b = 1 })", "a"),
        ] {
            let code = format!("{rc_prefix}{call}\n");
            let err = Host::sandbox(100_000)
                .compile_bytecode(Source::source(&code))
                .expect_err(&format!("{label}: must be rejected statically"));
            let msg = err.to_string();
            assert!(
                matches!(err, HostError::Syntax(_))
                    && msg.contains(expected_field)
                    && !msg.contains("Unknown type"),
                "{label}: expected missing-field `{expected_field}` Syntax error, got: {msg}"
            );
        }
        let ok_code = format!(
            "{rc_prefix}res = f (BothAB {{ a = 1, b = 2 }}, BothAB {{ a = 3, b = 4 }})\nres.0.a + res.1.b\n"
        );
        let got: i64 = Host::sandbox(100_000)
            .eval_str_as(&ok_code)
            .expect("R10-C1 valid call with both a and b must succeed");
        assert_eq!(got, 5);

        // (1b) Merged `homogeneous_rows`: unifying row vars `r1` (homogeneous `Int`
        //      via `record-to-map`) and `r2` (unconstrained) must preserve the live
        //      homogeneous element type on the unified row var.
        let hom_prefix = r#"
record AddA = { a :: Int }
record AddB = { b :: Int }
trait Same[a, b] = do
    same :: a -> b -> ()
end
impl Same for [List[a], List[a]] do
    same = _ -> _ -> ()
end
g = (r1, r2, u) -> do
    e1 = record-merge (AddA { a = 1 }) r1
    e2 = record-merge (AddB { b = 2 }) r2
    m1 = record-to-map e1
    _ = same [(r1, u)] [(r2, u)]
    (m1, e2)
end
"#;
        let hom_bad = format!(
            r#"{hom_prefix}
bad = module do
    @pub {{ z }}
    z = "not-int"
end
g (bad, bad, 0)
"#
        );
        let err_hom = Host::sandbox(100_000)
            .compile_bytecode(Source::source(&hom_bad))
            .expect_err("R10-C1 merged homogeneous row must reject String field");
        let msg_hom = err_hom.to_string();
        assert!(
            matches!(err_hom, HostError::Syntax(_))
                && msg_hom.contains("Int")
                && msg_hom.contains("String"),
            "R10-C1 merged homogeneous row: expected Int/String mismatch error, got: {msg_hom}"
        );
        let hom_ok = format!(
            r#"{hom_prefix}
ok1 = module do
    @pub {{ c }}
    c = 10
end
ok2 = module do
    @pub {{ c }}
    c = 20
end
res = g (ok1, ok2, 0)
res.1.b + res.1.c
"#
        );
        let got_hom: i64 = Host::sandbox(100_000)
            .eval_str_as(&hom_ok)
            .expect("R10-C1 valid homogeneous call must succeed");
        assert_eq!(got_hom, 22);

        // (1c) Separate-compilation export (`resolve_scheme_for_export`):
        //      exported `f` and `g` preserve merged record and homogeneous row constraints.
        let mod_a = Module::from_parts(
            Source::named(
                r#"
@pub { f, g }
record AddA = { a :: Int }
record AddB = { b :: Int }
trait Same[a, b] = do
    same :: a -> b -> ()
end
impl Same for [List[a], List[a]] do
    same = _ -> _ -> ()
end
f = (x, y) -> do
    _ = x.a
    _ = y.b
    _ = same [x] [y]
    (x, y)
end
g = (r1, r2, u) -> do
    e1 = record-merge (AddA { a = 1 }) r1
    e2 = record-merge (AddB { b = 2 }) r2
    m1 = record-to-map e1
    _ = same [(r1, u)] [(r2, u)]
    (m1, e2)
end
"#,
                "r10_c1_a.kk",
            ),
            Vec::new(),
        )
        .with_name("r10_c1_a");

        for (label, b_src) in [
            (
                "R10-C1 exported f missing b",
                "use r10_c1_a\nrecord OnlyA = { a :: Int }\nr10_c1_a.f (OnlyA { a = 1 }, OnlyA { a = 1 })\n",
            ),
            (
                "R10-C1 exported g homogeneous mismatch",
                "use r10_c1_a\nbad = module do\n    @pub { z }\n    z = \"bad\"\nend\nr10_c1_a.g (bad, bad, 0)\n",
            ),
        ] {
            let mod_b = Module::from_parts(Source::named(b_src, "r10_c1_b.kk"), vec![mod_a.clone()]);
            let err = Host::sandbox(200_000)
                .compile_module_bytecode(&mod_b)
                .expect_err(&format!("{label}: must be rejected statically"));
            assert!(
                matches!(err, HostError::Syntax(_)),
                "{label}: expected static Syntax error, got: {:?}",
                err
            );
        }
        let mod_b_ok = Module::from_parts(
            Source::named(
                r#"
use r10_c1_a
record BothAB = { a :: Int, b :: Int }
ok1 = module do
    @pub { c }
    c = 10
end
ok2 = module do
    @pub { c }
    c = 20
end
r1 = r10_c1_a.f (BothAB { a = 1, b = 2 }, BothAB { a = 3, b = 4 })
r2 = r10_c1_a.g (ok1, ok2, 0)
r1.0.b + r2.1.c
"#,
                "r10_c1_b_ok.kk",
            ),
            vec![mod_a],
        );
        let mut host = Host::sandbox(200_000);
        let bc = host
            .compile_module_bytecode(&mod_b_ok)
            .expect("R10-C1 exported valid call must compile");
        let val = host
            .run_bytecode(bc)
            .expect("R10-C1 exported valid call must run");
        assert_eq!(val, Data::Integer(22));
    }

    // --- R10-H1 / F-2: Always refresh generalized row sets after abstracted
    //                   effect-row unification across 3 distinct effect rows ---
    {
        let render_prefix = r#"
effect E1
effect E2
effect E3
effect E4
trait Render[a] can e = do
    render :: a -> String can e
end
impl Render for Int do
    render = _ -> "int"
end
impl Render for String can E4 do
    render = s -> do
        E4 ()
        s
    end
end
f = x -> (
    () -> do
        E1 ()
        render x
    end,
    () -> do
        E2 ()
        render x
    end,
    () -> do
        E3 ()
        render x
    end
)
"#;
        // (2a) Positive: `f` preserves `bound.eff_var` (accepts effectful `Render String can E4`)
        //      AND quantifies `e_fresh` cleanly so pure `run-pure-three :: () -> String` calling
        //      `f 1` does not inherit `E4` from `f "ok"`.
        let ok_code = format!(
            r#"{render_prefix}
run-pure-three :: () -> String = () -> handle do
    (a, b, c) = f 1
    a () ~ "-" ~ b () ~ "-" ~ c ()
end with k do
    | E1 () -> k.resume ()
    | E2 () -> k.resume ()
    | E3 () -> k.resume ()
end
run-with-e4 :: () -> String = () -> handle do
    (a, b, c) = f "ok"
    a () ~ "-" ~ b () ~ "-" ~ c ()
end with k do
    | E1 () -> k.resume ()
    | E2 () -> k.resume ()
    | E3 () -> k.resume ()
    | E4 () -> k.resume ()
end
run-pure-three () ~ "|" ~ run-with-e4 ()
"#
        );
        let got: String = Host::sandbox(200_000)
            .eval_str_as(&ok_code)
            .expect("R10-H1: effect-polymorphic Render across 3 distinct rows must preserve eff_var and stay polymorphic");
        assert_eq!(got, "int-int-int|ok-ok-ok");

        // (2b) Negative: calling `f "ok"` inside a pure `() -> String` without handling `E4`
        //      must be rejected statically with an unhandled `E4` error.
        let missing_e4 = format!(
            r#"{render_prefix}
bad :: () -> String = () -> handle do
    (a, _, _) = f "ok"
    a ()
end with k do
    | E1 () -> k.resume ()
    | E2 () -> k.resume ()
    | E3 () -> k.resume ()
end
bad ()
"#
        );
        let err = Host::sandbox(200_000)
            .compile_bytecode(Source::source(&missing_e4))
            .expect_err("R10-H1: unhandled E4 from effectful Render impl must be rejected");
        assert!(
            matches!(err, HostError::Syntax(_)) && err.to_string().contains("E4"),
            "R10-H1: expected unhandled E4 error, got: {}",
            err
        );
    }

    // --- F-1: Shared tuple DAG (`d0..d14`) + cascading deferred constraints in
    //          `resolve_wanted_for_scope` fail cleanly under metered `unify_steps` ---
    {
        let mut dag_big = String::from(
            r#"
trait Ping[a] = do
    ping :: a -> Int
end
impl Ping for Int do
    ping = x -> x
end
outer = u -> do
    d0 = (u, u)
"#,
        );
        for i in 1..=14 {
            dag_big.push_str(&format!("    d{i} = (d{prev}, d{prev})\n", prev = i - 1));
        }
        dag_big.push_str(
            r#"    f = () -> do
        _ = ping d14
        _ = ping d14
        0
    end
    f ()
end
outer 1
"#,
        );
        let err = Host::sandbox(200_000)
            .compile_bytecode(Source::source(&dag_big))
            .expect_err("F-1: d0..d14 DAG trait resolution must fail closed on complexity limit");
        let msg = err.to_string();
        assert!(
            matches!(err, HostError::Syntax(_)) && msg.contains("complexity limit"),
            "F-1: expected complexity limit error on d0..d14 DAG, got: {}",
            msg
        );

        // Cascading deferred constraints over a moderate DAG (`d0..d12` < 20,000 nodes each)
        // must also be caught cumulatively by metered `unify_steps`.
        let mut dag_cascade = String::from(
            r#"
trait Ping[a] = do
    ping :: a -> Int
end
impl Ping for Int do
    ping = x -> x
end
outer = (u0, u1, u2, u3, u4, u5, u6, u7, u8, u9) -> do
    d0 = (u0, u1)
"#,
        );
        for i in 1..=12 {
            dag_cascade.push_str(&format!("    d{i} = (d{prev}, d{prev})\n", prev = i - 1));
        }
        dag_cascade.push_str("    f = a -> do\n");
        for _ in 0..25 {
            dag_cascade.push_str("        _ = ping a\n");
        }
        for i in 0..10 {
            dag_cascade.push_str(&format!("        _ = ping (d12, u{i})\n"));
        }
        dag_cascade.push_str("        0\n    end\n    f 1\nend\nouter (1, 1, 1, 1, 1, 1, 1, 1, 1, 1)\n");
        let err2 = Host::sandbox(200_000)
            .compile_bytecode(Source::source(&dag_cascade))
            .expect_err("F-1: cascading deferred constraints over d0..d12 DAG must fail closed");
        let msg2 = err2.to_string();
        assert!(
            matches!(err2, HostError::Syntax(_)) && msg2.contains("complexity limit"),
            "F-1: expected complexity limit error on cascading DAG, got: {}",
            msg2
        );
    }

    // --- R10-H2: Close opaque `std` / `infer_assign_try_mod_field_rebind` bypass in
    //             `Session::with_prelude()` ---
    {
        for (label, code) in [
            (
                "R10-H2 mut std record-merge",
                "record Patch = { y :: Int }\nmut s = std\nrecord-merge (Patch { y = 1 }) s",
            ),
            (
                "R10-H2 mut std spec record-to-map",
                "mut s = std\nrecord-to-map s.spec",
            ),
            ("R10-H2 record-to-map std", "record-to-map std"),
            (
                "R10-H2 mut std.map record-to-map",
                "mut sm = std.map\nrecord-to-map sm",
            ),
        ] {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(code)
                .expect_err(&format!("{label}: must be rejected statically in Session"));
            let msg = err.to_string();
            assert!(
                matches!(err, SessionError::Syntax(_))
                    && !msg.contains("Anonymous record literals"),
                "{label}: expected static opaque-module Syntax error, got: {msg}"
            );
        }

        // Positive control: static `std.map` and `std.spec` calls continue to work in Session.
        let mut sess = Session::with_prelude().expect("prelude session");
        let map_val = sess
            .eval_str("std.map.get-in [:a] { :a 42 }")
            .expect("R10-H2 positive control: std.map.get-in must work in Session");
        assert_eq!(map_val.to_string(), "Some 42");
        let spec_val = sess
            .eval_str("std.spec.is-valid (std.spec.pred :pos \"pos\" (x -> x > 0)) 42")
            .expect("R10-H2 positive control: std.spec.is-valid must work in Session");
        assert_eq!(spec_val, Data::Boolean(true));
    }

    // --- F-3: Collect freshly exposed unbound vars inside linked `RowVarState::LinkField`
    //          in `refresh_gen_sets` ---
    {
        let got: (i64, String) = Host::sandbox(100_000)
            .eval_str_as(
                r#"
record AddY = { y :: Int }
type Box[c] = { x :: c, y :: Int }
trait Tag[a, b] = do
    tag :: a -> b -> ()
end
impl Tag for [Box[c], List[a]] do
    tag = _ -> _ -> ()
end
f = (r, xs) -> do
    r2 = record-merge (AddY { y = 1 }) r
    _ = tag r2 xs
    r2
end
m1 = module do
    @pub { x }
    x = 1
end
m2 = module do
    @pub { x }
    x = "hi"
end
a = f (m1, [1])
b = f (m2, [2])
(a.x, b.x)
"#,
            )
            .expect("F-3: freshly exposed c_fresh inside linked LinkField must generalize polymorphically");
        assert_eq!(got, (1, "hi".to_string()));
    }
}
