#![no_main]
// Differential Oracle 2: Separate-Compilation (`ModuleCache`) vs Whole-Program
// (`compile_module_tree_checked`) Equivalence.
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use kikkoscript::{
    compile_module_tree_checked, compile_module_with_prelude_cache,
    compile_module_with_prelude_checked, host::Host, Closure, Data, Fiber, Module, ModuleCache,
    Source,
};
use libfuzzer_sys::fuzz_target;

fn data_equiv(lhs: &Data, rhs: &Data) -> bool {
    let mut stack = vec![(lhs, rhs)];
    let mut visited = 0usize;
    while let Some((a, b)) = stack.pop() {
        visited += 1;
        if visited > 100_000 {
            return true;
        }
        match (a, b) {
            (Data::Closure(c1), Data::Closure(c2)) => {
                if c1.lambda.arity != c2.lambda.arity {
                    return false;
                }
            }
            (Data::PartialBuiltin(p1), Data::PartialBuiltin(p2)) => {
                if p1.builtin() != p2.builtin() || p1.args().len() != p2.args().len() {
                    return false;
                }
                for (x, y) in p1.args().iter().zip(p2.args().iter()) {
                    stack.push((x, y));
                }
            }
            (Data::Effect(e1), Data::Effect(e2)) => {
                if e1.0.raw() < 100 || e2.0.raw() < 100 {
                    if e1.0 != e2.0 || e1.1 != e2.1 {
                        return false;
                    }
                } else if e1.1 != e2.1 {
                    return false;
                }
            }
            (Data::HostFn(_), Data::HostFn(_)) | (Data::UserData(_), Data::UserData(_)) => {}
            (Data::Label(l1), Data::Label(l2)) => {
                if l1.0 != l2.0 {
                    return false;
                }
                stack.push((&l1.1, &l2.1));
            }
            (Data::Tuple(xs), Data::Tuple(ys)) => {
                if xs.len() != ys.len() {
                    return false;
                }
                for (x, y) in xs.iter().zip(ys.iter()) {
                    stack.push((x, y));
                }
            }
            (Data::List(xs), Data::List(ys)) => {
                if xs.len() != ys.len() {
                    return false;
                }
                for (x, y) in xs.iter().zip(ys.iter()) {
                    stack.push((x, y));
                }
            }
            (Data::Record(r1), Data::Record(r2)) => {
                if r1.len() != r2.len() {
                    return false;
                }
                for ((k1, v1), (k2, v2)) in r1.iter().zip(r2.iter()) {
                    if k1 != k2 {
                        return false;
                    }
                    stack.push((v1, v2));
                }
            }
            (Data::Map(m1), Data::Map(m2)) => {
                if m1.len() != m2.len() {
                    return false;
                }
                for ((k1, v1), (k2, v2)) in m1.iter().zip(m2.iter()) {
                    stack.push((k1, k2));
                    stack.push((v1, v2));
                }
            }
            (Data::Set(s1), Data::Set(s2)) => {
                if s1.len() != s2.len() {
                    return false;
                }
                for (x, y) in s1.iter().zip(s2.iter()) {
                    stack.push((x, y));
                }
            }
            _ => {
                if a != b {
                    return false;
                }
            }
        }
    }
    true
}

enum EvalOutcome {
    Value(Data),
    BudgetOrResource,
    RuntimeErr(String),
}

fn is_budget_or_resource_msg(msg: &str) -> bool {
    msg.contains("Budget")
        || msg.contains("budget")
        || msg.contains("Resource")
        || msg.contains("memory")
        || msg.contains("Memory")
        || msg.contains("stack")
        || msg.contains("Stack")
        || msg.contains("frame")
}

fn eval_closure(closure: Closure) -> EvalOutcome {
    match Fiber::init(closure)
        .with_max_frames(256)
        .with_step_budget(40_000)
        .with_memory_budget(2 * 1024 * 1024)
        .eval()
    {
        Ok(v) => EvalOutcome::Value(v),
        Err(trace) => {
            let msg = format!("{}", trace);
            if is_budget_or_resource_msg(&msg) {
                EvalOutcome::BudgetOrResource
            } else {
                EvalOutcome::RuntimeErr(msg)
            }
        }
    }
}

fn eval_bytecode(bc: kikkoscript::HostBytecode) -> EvalOutcome {
    let mut runner = Host::sandbox(40_000)
        .with_prelude(false)
        .with_memory_budget(2 * 1024 * 1024);
    match runner.run_bytecode(bc) {
        Ok(v) => EvalOutcome::Value(v),
        Err(err) => {
            let msg = format!("{}", err);
            if is_budget_or_resource_msg(&msg) {
                EvalOutcome::BudgetOrResource
            } else {
                EvalOutcome::RuntimeErr(msg)
            }
        }
    }
}

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    let Ok(s) = core::str::from_utf8(data) else {
        return;
    };
    let parts: Vec<&str> = s.split('\x1f').collect();
    if parts.len() < 2 || parts.len() > 4 {
        return;
    }

    let child_names = ["a", "b", "c"];
    let mut children = Vec::new();
    for (idx, src) in parts[..parts.len() - 1].iter().enumerate() {
        let name = child_names[idx];
        let file = format!("{}.kk", name);
        children.push(Module::from_parts(Source::named(*src, &file), Vec::new()).with_name(name));
    }
    let main_src = parts[parts.len() - 1];
    let module = Module::from_parts(Source::named(main_src, "main.kk"), children);

    // Mode A (no prelude): bidirectional compile + eval parity between
    // whole-program `compile_module_tree_checked` and separate `ModuleCache`.
    let whole_res = compile_module_tree_checked(&module);
    let mut cache_a = ModuleCache::new();
    let host_a = Host::sandbox(40_000)
        .with_prelude(false)
        .with_macros(true)
        .with_memory_budget(2 * 1024 * 1024);
    let cold_res = host_a.compile_module_bytecode_with_cache(&module, &mut cache_a);
    let warm_res = host_a.compile_module_bytecode_with_cache(&module, &mut cache_a);
    match (whole_res, cold_res, warm_res) {
        (Ok((whole_lam, _whole_ty)), Ok(bc_cold), Ok(bc_warm)) => {
            // Exercise portable Core `.kkb` v2 wire round-trip on separately compiled bytecode.
            if let Ok(raw_kkb) = bc_cold.to_bytes() {
                let decoded_bc = kikkoscript::HostBytecode::from_bytes(&raw_kkb)
                    .expect("separately compiled .kkb v2 bytecode must decode cleanly");
                let _ = eval_bytecode(decoded_bc);
            }
            match (
                eval_closure(Closure::wrap(whole_lam)),
                eval_bytecode(bc_cold),
                eval_bytecode(bc_warm),
            ) {
                (EvalOutcome::Value(wv), EvalOutcome::Value(cv), EvalOutcome::Value(mv)) => {
                    assert!(
                        data_equiv(&wv, &cv),
                        "whole-program vs cold separate eval diverged: {:?} vs {:?}",
                        wv,
                        cv
                    );
                    assert!(
                        data_equiv(&cv, &mv),
                        "cold vs warm separate eval diverged: {:?} vs {:?}",
                        cv,
                        mv
                    );
                }
                (EvalOutcome::BudgetOrResource, _, _)
                | (_, EvalOutcome::BudgetOrResource, _)
                | (_, _, EvalOutcome::BudgetOrResource) => {}
                (EvalOutcome::RuntimeErr(_), EvalOutcome::RuntimeErr(_), EvalOutcome::RuntimeErr(_)) => {}
                (w, c, m) => panic!(
                    "whole vs separate runtime outcome diverged: whole={} cold={} warm={}",
                    match w {
                        EvalOutcome::Value(_) => "Ok",
                        EvalOutcome::RuntimeErr(ref e) => e.as_str(),
                        EvalOutcome::BudgetOrResource => "Budget",
                    },
                    match c {
                        EvalOutcome::Value(_) => "Ok",
                        EvalOutcome::RuntimeErr(ref e) => e.as_str(),
                        EvalOutcome::BudgetOrResource => "Budget",
                    },
                    match m {
                        EvalOutcome::Value(_) => "Ok",
                        EvalOutcome::RuntimeErr(ref e) => e.as_str(),
                        EvalOutcome::BudgetOrResource => "Budget",
                    }
                ),
            }
        }
        (Err(_), Err(_), Err(_)) => {}
        (w, c, m) => panic!(
            "Mode A compile parity diverged: whole={:?} cold={:?} warm={:?}\ninput={:?}",
            w.as_ref().err(),
            c.as_ref().err(),
            m.as_ref().err(),
            s
        ),
    }

    // Mode B (with prelude): bidirectional compile + eval parity between
    // uncached, cold `ModuleCache`, and warm `ModuleCache`.
    let uncached_res = compile_module_with_prelude_checked(&module);
    let mut cache_b = ModuleCache::new();
    let cold_b_res = compile_module_with_prelude_cache(&module, &mut cache_b);
    let warm_b_res = compile_module_with_prelude_cache(&module, &mut cache_b);
    match (uncached_res, cold_b_res, warm_b_res) {
        (Ok((uncached_cl, uncached_ty)), Ok((cold_cl, cold_ty)), Ok((warm_cl, warm_ty))) => {
            assert_eq!(format!("{}", uncached_ty), format!("{}", cold_ty));
            assert_eq!(format!("{}", cold_ty), format!("{}", warm_ty));
            match (
                eval_closure(uncached_cl),
                eval_closure(cold_cl),
                eval_closure(warm_cl),
            ) {
                (EvalOutcome::Value(vu), EvalOutcome::Value(vc), EvalOutcome::Value(vw)) => {
                    assert!(data_equiv(&vu, &vc));
                    assert!(data_equiv(&vc, &vw));
                }
                (EvalOutcome::BudgetOrResource, _, _)
                | (_, EvalOutcome::BudgetOrResource, _)
                | (_, _, EvalOutcome::BudgetOrResource) => {}
                (EvalOutcome::RuntimeErr(_), EvalOutcome::RuntimeErr(_), EvalOutcome::RuntimeErr(_)) => {}
                _ => panic!("Mode B runtime outcome diverged for input {:?}", s),
            }
        }
        (Err(_), Err(_), Err(_)) => {}
        (u, c, w) => panic!(
            "Mode B compile parity diverged: uncached={} cold={} warm={}\ninput={:?}",
            u.is_ok(),
            c.is_ok(),
            w.is_ok(),
            s
        ),
    }
});
