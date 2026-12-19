#![no_main]
// Differential Oracle 1: Formatter Semantic Equivalence (`eval(s) == eval(format(s))`).
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use kikkoscript::{format_source, host::Host, Data};
use libfuzzer_sys::fuzz_target;

fn data_semantically_equivalent(lhs: &Data, rhs: &Data) -> bool {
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
                // Built-in effects (< 100) must match exactly; generative user
                // effects (>= 100) allocate fresh IDs per compilation.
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

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    let Ok(src) = core::str::from_utf8(data) else {
        return;
    };
    let mut h1 = Host::sandbox(40_000).with_memory_budget(2 * 1024 * 1024);
    let Ok(val_orig) = h1.eval_str(src) else {
        return;
    };
    let formatted = format_source(src).unwrap_or_else(|e| {
        panic!(
            "format_source rejected a valid evaluating program: {}\n--- orig ---\n{}",
            e, src
        )
    });
    let second = format_source(&formatted)
        .expect("formatted output of valid program must format again");
    assert_eq!(formatted, second, "format_source must be idempotent");

    let mut h2 = Host::sandbox(40_000).with_memory_budget(2 * 1024 * 1024);
    let val_fmt = h2.eval_str(&formatted).unwrap_or_else(|e| {
        panic!(
            "formatter broke valid program evaluation: {}\n--- orig ---\n{}\n--- fmt ---\n{}",
            e, src, formatted
        )
    });
    assert!(
        data_semantically_equivalent(&val_orig, &val_fmt),
        "eval(s) != eval(format(s))\norig_val={:?}\nfmt_val={:?}\n--- orig ---\n{}\n--- fmt ---\n{}",
        val_orig,
        val_fmt,
        src,
        formatted
    );
});
