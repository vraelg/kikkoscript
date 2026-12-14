#![forbid(unsafe_code)]

//! Zero-dependency performance benchmark suite for the KikkoScript compiler
//! and bytecode VM.
//!
//! Run in release mode:
//! `cargo bench --bench vm_bench`

use std::{
    hint::black_box,
    mem::size_of,
    time::{Duration, Instant},
};

use kikkoscript::{
    common::Data,
    compile_with_prelude,
    prelude::typecheck_with_prelude,
    vm::slot::Slot,
    Host, Source,
};

struct BenchResult {
    name: &'static str,
    iters: u32,
    total: Duration,
    note: String,
}

impl BenchResult {
    fn per_iter_us(&self) -> f64 {
        (self.total.as_secs_f64() * 1_000_000.0) / (self.iters as f64)
    }

    fn ops_per_sec(&self) -> f64 {
        (self.iters as f64) / self.total.as_secs_f64().max(1e-12)
    }
}

fn bench<F: FnMut()>(name: &'static str, warmup: u32, iters: u32, note: impl Into<String>, mut f: F) -> BenchResult {
    for _ in 0..warmup {
        f();
    }
    let start = Instant::now();
    for _ in 0..iters {
        f();
    }
    let total = start.elapsed();
    BenchResult {
        name,
        iters,
        total,
        note: note.into(),
    }
}

fn main() {
    println!("KikkoScript Zero-Dependency Benchmark Suite");
    println!("===========================================");
    println!(
        "Memory layout: size_of::<Data>() = {} bytes (limit <= 24), size_of::<Slot>() = {} bytes (limit <= 32)",
        size_of::<Data>(),
        size_of::<Slot>()
    );
    assert!(size_of::<Data>() <= 24, "Data exceeded 24-byte layout budget");
    assert!(size_of::<Slot>() <= 32, "Slot exceeded 32-byte layout budget");

    let mut results = Vec::new();

    // 1. Cold first-touch prelude typecheck vs warm cached prelude typecheck.
    let cold_start = Instant::now();
    let _ = black_box(typecheck_with_prelude(Source::source("x = 1 + 2\nx")).unwrap());
    let cold_dur = cold_start.elapsed();
    results.push(BenchResult {
        name: "prelude_cold_typecheck",
        iters: 1,
        total: cold_dur,
        note: "first-touch prelude baseline init".to_string(),
    });

    results.push(bench(
        "prelude_warm_typecheck",
        5,
        100,
        "cached post-prelude Hoister+Unifier clone",
        || {
            let ty = typecheck_with_prelude(Source::source("f = x -> x * 2\nf 21")).unwrap();
            black_box(ty);
        },
    ));

    results.push(bench(
        "prelude_warm_compile",
        5,
        100,
        "cached prelude AST + compile to Closure",
        || {
            let cl = compile_with_prelude(Source::source("f = x -> x * 2\nf 21")).unwrap();
            black_box(cl);
        },
    ));

    // 2. Recursive arithmetic (fib 24) and tail-recursive loop (50,000 iterations).
    let mut host = Host::new().with_typecheck(true);
    let fib_bc = host
        .compile_bytecode(Source::source(
            r#"
fib = n -> if n <= 1 then n else fib (n - 1) + fib (n - 2)
fib 24
"#,
        ))
        .unwrap();
    results.push(bench(
        "vm_fib_24",
        2,
        10,
        "recursive fib(24) = 46368",
        || {
            let v = host.run_bytecode(fib_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(46368));
            black_box(v);
        },
    ));

    let tco_bc = host
        .compile_bytecode(Source::source(
            r#"
sum-to = (n, acc) -> if n <= 0 then acc else sum-to (n - 1, acc + n)
sum-to (50000, 0)
"#,
        ))
        .unwrap();
    results.push(bench(
        "vm_tco_sum_50k",
        2,
        20,
        "50,000 tail-recursive calls",
        || {
            let v = host.run_bytecode(tco_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(1_250_025_000));
            black_box(v);
        },
    ));

    // 3. Perceus FBIP CoW in-place mutation (unique owner vs. shared owner).
    let cow_unique_bc = host
        .compile_bytecode(Source::source(
            r#"
build = (n, xs) -> if n <= 0 then xs else build (n - 1, xs + [n])
count (build (5000, []))
"#,
        ))
        .unwrap();
    results.push(bench(
        "fbip_cow_list_push_5k_unique",
        2,
        30,
        "unique-owner in-place List::append via MovePlan",
        || {
            let v = host.run_bytecode(cow_unique_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(5000));
            black_box(v);
        },
    ));

    let cow_map_bc = host
        .compile_bytecode(Source::source(
            r#"
fill = (n, m) -> if n <= 0 then m else fill (n - 1, map-assoc n (n * 2) m)
map-count (fill (2000, map-empty ()))
"#,
        ))
        .unwrap();
    results.push(bench(
        "fbip_cow_map_assoc_2k_unique",
        2,
        20,
        "unique-owner in-place BTreeMap::insert via MovePlan",
        || {
            let v = host.run_bytecode(cow_map_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(2000));
            black_box(v);
        },
    ));

    // 4. Pure-KikkoScript std.json parse + stringify throughput.
    let json_bc = host
        .compile_bytecode(Source::source(
            r#"
payload = "{\"service\":\"kikko\",\"ports\":[80,443,8080],\"flags\":{\"tls\":true,\"ipv6\":false,\"retries\":3},\"tags\":[\"edge\",\"prod\",\"eu\"]}"
run-n = (n, acc) ->
    if n <= 0 then acc
    else do
        out = match std.json.parse payload do
            | Ok doc -> std.json.stringify doc
            | Err _ -> ""
        end
        run-n (n - 1, acc + str-len out)
    end
run-n (50, 0)
"#,
        ))
        .unwrap();
    results.push(bench(
        "std_json_roundtrip_50x",
        1,
        10,
        "50x parse + compact stringify (~118B object)",
        || {
            let v = host.run_bytecode(json_bc.clone()).unwrap();
            black_box(v);
        },
    ));

    // 5. Raku S05 regex + grammar throughput.
    let grammar_bc = host
        .compile_bytecode(Source::source(
            r#"
grammar G do
    regex top { ^ <key> '=' <val> (',' <key> '=' <val>)* $ }
    regex key { <[a..z_-]>+ }
    regex val { <[a..zA..Z0..9.:/-]>+ }
end
line = "host=10.0.0.1,port=8443,env=prod,region=eu-west-1"
run-n = (n, ok) ->
    if n <= 0 then ok
    else do
        m = grammar-parse G "top" line
        hit = match m do
            | Some _ -> 1
            | None -> 0
        end
        run-n (n - 1, ok + hit)
    end
run-n (200, 0)
"#,
        ))
        .unwrap();
    results.push(bench(
        "raku_grammar_parse_200x",
        2,
        20,
        "200x multi-rule grammar matches",
        || {
            let v = host.run_bytecode(grammar_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(200));
            black_box(v);
        },
    ));

    // 5b. Zero-copy `grammar-parse-spans` over a 250-attribute Nix-subset config
    //     with custom ASCII `<ws>`, `#` comments, `rule:a`, and `::` cuts.
    let mut nix_250 = String::from("# Kikko Nix config\n{\n");
    for i in 0..250 {
        nix_250.push_str(&format!("  opt_{} = \"val-{}\"; # comment {}\n", i, i, i));
    }
    nix_250.push_str("}\n");
    let nix_spans_src = format!(
        r###"
grammar Nix-Tokens do
    token:a ws {{ [ <[\ \t\n]> | '#' <-[\n\r]>* ]* }}
    token:a ident {{ <alpha + [_]> <alnum + [_ -]>* }}
end
grammar Nix-G do
    include Nix-Tokens
    token:a str {{ '"' <[\x20..\x7E] - ["\\$]>* '"' }}
    rule:a attr {{ $<k>=<ident> '=' :: $<v>=<str> ';' }}
    rule:a top {{ ^ '{{' :: <attr>* '}}' $ }}
end
doc = '''
{}'''
match grammar-parse-spans Nix-G "top" doc do
    | Ok (Span-Node info) -> count info.children
    | Err _ -> -1
end
"###,
        nix_250
    );
    let nix_spans_bc = host.compile_bytecode(Source::source(&nix_spans_src)).unwrap();
    results.push(bench(
        "kikko_nix_spans_250_attrs",
        2,
        20,
        "zero-copy Span-Node parse of 250-attr Nix file (custom ws + rule:a)",
        || {
            let v = host.run_bytecode(nix_spans_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(250));
            black_box(v);
        },
    ));

    // 6. std.concurrency cooperative task fan-out & bounded queue throughput.
    let conc_bc = host
        .compile_bytecode(Source::source(
            r#"
use std.concurrency.{ scope, fork, await, make-queue }

scope (s -> do
    q = make-queue s 16
    p = fork s (-> do
        loop-send = n ->
            if n <= 0 then q.close ()
            else do
                q.send n
                loop-send (n - 1)
            end
        loop-send 200
    end)
    c = fork s (-> do
        loop-recv = acc ->
            match q.recv () do
                | Some v -> loop-recv (acc + v)
                | None -> acc
            end
        loop-recv 0
    end)
    await s p
    await s c
end)
"#,
        ))
        .unwrap();
    results.push(bench(
        "std_concurrency_queue_200_msgs",
        2,
        20,
        "producer/consumer green tasks over bounded make-queue(16)",
        || {
            let v = host.run_bytecode(conc_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(20100));
            black_box(v);
        },
    ));

    println!();
    println!(
        "{:<34} {:>8} {:>12} {:>12}  {}",
        "Benchmark", "Iters", "us / iter", "iters / sec", "Notes"
    );
    println!("{}", "-".repeat(100));
    for r in &results {
        println!(
            "{:<34} {:>8} {:>12.1} {:>12.1}  {}",
            r.name,
            r.iters,
            r.per_iter_us(),
            r.ops_per_sec(),
            r.note
        );
    }
}
