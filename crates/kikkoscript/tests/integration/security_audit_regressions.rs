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
math-mac = mod do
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
a :: ([&] ('monday' -> true) ('tuesday' -> false) ('wednesday' -> true)) = day -> match day do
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
a :: ([&] ('monday' -> true) ('tuesday' -> false) ('wednesday' -> true)) = day -> match day do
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
use std.par.{ par-map }
effect Write
defer (Write "must-not-run")
spin = n -> if n <= 0 do 1 else spin (n - 1) end
par-map (_ -> spin 4000) (range 0 200)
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
use std.par.{ par-map }
effect Write
defer (Write "must-not-run")
par-map (_ -> str-repeat 40000 "a") (range 0 40)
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
use std.par.{ par-map }
record Holder[a] = { p :: a }
m = Holder { p = Par-Map }
bad :: List[Int] = handle do
    par-map (x -> x + 1) [1]
end with k do
    | m.p (_, _) -> k.resume ["not an int"]
end
"#;
    assert!(
        typecheck_with_prelude(Source::source(bypass_field)).is_err(),
        "field-projected Par-Map handler must remain Skolem-rigid"
    );

    let bypass_expansive = r#"
use std.par.{ par-map }
p = (x -> x) Par-Map
bad :: List[Int] = handle do
    par-map (x -> x + 1) [1]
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
use std.par.{ par-map }
mut box = []
bad :: List[Int] = handle do
    _ = par-map (s -> s) ["boom"]
    par-map (n -> n) [1]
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
use std.par.{ par-map }
mut counter = 0
bump = () -> do
    counter := counter + 1
    counter
end
par-map (f -> f ()) [bump, bump, bump, bump]
"#,
        )
        .expect_err("shared mut closure inside items list must be rejected");
    assert!(
        mut_in_items_err.to_string().contains("Concurrency"),
        "expected Concurrency error, got: {}",
        mut_in_items_err
    );

    let cont_in_par_err = Host::sandbox(500_000)
        .with_par()
        .eval_str(
            r#"
use std.par.{ par-map }
effect Ask
handle do Ask () end with k do
    | Ask () -> do
        _ = par-map (x -> k.resume x) [1, 2]
        0
    end
end
"#,
        )
        .expect_err("closure capturing k.resume in par-map must be rejected");
    assert!(
        cont_in_par_err.to_string().contains("Concurrency"),
        "expected Concurrency error, got: {}",
        cont_in_par_err
    );

    // P1-5: `EffectTrace` record + replay succeeds deterministically on `Par-Map` with capturing closure.
    let par_src = "use std.par.{ par-map }\nk = 10\npar-map (x -> x + k) [1, 2, 3]";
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
            "use std.par.{ par-map }\nh = () -> handle do par-map (x -> x + 1) [1, 2] end with k do | Par-Map (f, xs) -> k.resume (map f xs) end\nh ()",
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
    use kikkoscript::{
        common::effect::EffectType,
        session::Session,
    };
    use std::task::{Context, Poll, Waker};

    struct NoopWake;
    impl std::task::Wake for NoopWake {
        fn wake(self: Arc<Self>) {}
    }
    fn drive_ready<F: std::future::Future>(fut: F) -> F::Output {
        let waker = Waker::from(Arc::new(NoopWake));
        let mut cx = Context::from_waker(&waker);
        let mut pinned = Box::pin(fut);
        match pinned.as_mut().poll(&mut cx) {
            Poll::Ready(out) => out,
            Poll::Pending => panic!("expected immediately ready future"),
        }
    }

    // R3-1 (P0): Failed Par-Map debits consumed steps back to parent, preventing
    // O(B^2) amplification through defer chains.
    let mut amp_host = Host::sandbox(20_000).with_par();
    let amp_err = amp_host
        .eval_str(
            r#"
use std.par.{ par-map }
spin = n -> if n <= 0 do (1 / 0) else spin (n - 1) end
loop-d = n -> if n > 0 do
    defer (loop-d (n - 1))
    _ = par-map (_ -> spin 400) [1]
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
use std.par.{ par-map }
effect Write
spin = n -> if n <= 0 do 0 else spin (n - 1) end
defer (Write "must-not-run")
par-map (_ -> spin 5000) [1, 2, 3, 4]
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
use std.par.{ par-map }
grammar g do
    rule:a TOP { <item>+ }
    token:a item { \w+ ','? }
end
big = str-join "," (map to-string (range 0 120))
res = par-map (txt -> match grammar-parse-result g "TOP" txt do | Ok _ -> true | Err _ -> false end) [big, big]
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
use std.par.{ par-map }
record A = { a :: Int }
leak = r -> do
    _ = record-merge (A { a = 1 }) r
    _ = handle (par-map (x -> x + 1) [1, 2]) with k do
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
    sess.eval_str("use std.par.{ par-map }\npar-map").unwrap();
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
m = mod do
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
std = mod do
    map = mod do
        map-get-in = p m -> 123
        map-assoc-in = p v m -> m
        map-update-in = p fb f m -> m
    end
end
x :: Option[Int] = std.map.map-get-in [:a] %{ :a => 1 }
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
    assert!(STD_CONCURRENCY_SOURCE.contains("std = mod do"));
    assert!(STD_JSON_SOURCE.contains("std = mod do"));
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
        "; mention std.os and `echo hi` in comment\n@pub { note }\nnote = \"std.os and grammar \"\n",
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
ok-cwd = is-ok (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], cwd = Some "{jail}" }}))
esc-cwd = is-err (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], cwd = Some "{outside}" }}))
sym-cwd = is-err (exec-proc (Proc-Req {{ ..default-proc, argv = ["{env}"], cwd = Some "{sym}" }}))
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
use std.os.{ dir-mkdir }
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
use std.os.{ dir-read-file }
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

; Surrogate pair `\uD83D\uDE00` -> U+1F600 grinning face + `\u0041` -> "A"
emoji-ok = match parse "\"\\u0041\\uD83D\\uDE00\"" do
    | Ok (Json-Str s) -> s == "A😀"
    | _ -> false
end

; Lone high/low surrogates, unescaped control char, leading zero rejected.
lone-hi-err = is-err (parse "\"\\uD83D\"")
lone-lo-err = is-err (parse "\"\\uDE00\"")
ctrl-err = is-err (parse "\"a\x01b\"")
lead-zero-err = is-err (parse "01")
trailing-comma-err = is-err (parse "[1, 2,]")

; Control chars below 0x20 serialized as valid RFC 8259 escapes and round-trip.
ctrl-rt = match parse (stringify (Json-Str "a\x01\x08\x0c\n\r\tb")) do
    | Ok (Json-Str s) -> s == "a\x01\x08\x0c\n\r\tb"
    | _ -> false
end

; Lossless 64-bit integer via `parse-exact` (precision beyond 2^53).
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
c1 = compare-float nan nan == 0
c2 = compare-float 999999.0 nan == -1
c3 = compare-float nan 999999.0 == 1
c4 = compare-num nan 0.0 == 1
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

; (a) `race` cancels losing branch AND all child tasks spawned by losing branch (LIFO defer).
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

; (b) `race-all` + `await-all` + `try-send`/`try-recv`.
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

; (c) Queue cancel no-lost-wakeup: Sender A parked & woken then cancelled must hand off to Sender B.
handoff = scope (s -> do
    q = make-queue s 1
    q.send 1
    sa = fork s (-> q.send 2)
    sb = fork s (-> q.send 3)
    yield s
    ; Both sa and sb are parked on full queue. Pop 1 -> wakes sa, then cancel sa before it runs.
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
use std.par.{ par-map }
evil = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaX"
par-map (s -> regex-match /(a+)+b/ s) [evil, evil, evil, evil]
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
    supervise, supervise-strict, default-supervisor-opts, child-spec,
}
use std.concurrency.{ yield }

; (a) One-For-One + Transient worker fails twice then succeeds on 3rd attempt.
mut tries-a = 0
mut b-starts = 0
rep1 = supervise default-supervisor-opts [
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

; (b) Rest-For-One: when child 1 fails, child 0 stays untouched while child 2 restarts.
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

; (c) Intensity breaker trips when Permanent/Transient child exceeds max-restarts in window.
rep3 = supervise (Supervisor-Opts { strategy = One-For-All, max-restarts = 2, window-ticks = 10 }) [
    child-spec "always-crash" Transient (s -> do
        yield s
        raise :worker/fatal "boom"
    end),
]
ok3 = rep3.intensity-exceeded and rep3.restarts == 2

; (d) `supervise-strict` raises `:std/supervisor-intensity-exceeded`.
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
use std.supervisor.{ supervise, default-supervisor-opts, child-spec }
r = supervise default-supervisor-opts [child-spec "one" Temporary (_ -> 7)]
map-get "one" r.results
"#,
        )
        .expect("Session must load std.supervisor cleanly after std.concurrency");
    assert_eq!(
        s_res,
        Data::label("Some", Data::label("Child-Ok", Data::Integer(7)))
    );
}
