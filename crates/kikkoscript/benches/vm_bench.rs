#![forbid(unsafe_code)]

//! Zero-dependency performance benchmark suite for the KikkoScript compiler
//! and bytecode VM.
//!
//! Run in release mode:
//! `cargo bench --bench vm_bench`

use std::{
    collections::BTreeMap,
    hint::black_box,
    mem::size_of,
    sync::Arc,
    time::{Duration, Instant},
};

use kikkoscript::{
    common::{
        regex::{scan_grammar_highlights_prechecked, SUBLINE_CHECKPOINT_STRIDE},
        Data,
    },
    compile_with_prelude, flatten_non_overlapping,
    inspect::{new_kk_highlighter, DEFAULT_HIGHLIGHT_STEP_BUDGET},
    parse_syntax,
    prelude::typecheck_with_prelude,
    typecheck_source, GrammarOptions, HighlightSpan, Host, IncrementalHighlighter, RuleId,
    SliceContext, Source, TransitionTarget, PRELUDE_SOURCE, VM_SLOT_SIZE,
};

struct BenchResult {
    name: &'static str,
    iters: u32,
    min_us: f64,
    median_us: f64,
    p95_us: f64,
    note: String,
}

impl BenchResult {
    fn from_samples(name: &'static str, mut samples: Vec<Duration>, note: impl Into<String>) -> Self {
        samples.sort_unstable();
        let n = samples.len().max(1);
        let us = |d: Duration| d.as_secs_f64() * 1_000_000.0;
        let min_us = us(samples[0]);
        let median_us = if n % 2 == 1 {
            us(samples[n / 2])
        } else {
            (us(samples[n / 2 - 1]) + us(samples[n / 2])) * 0.5
        };
        let p95_idx = ((n * 95).saturating_sub(1)) / 100;
        let p95_us = us(samples[p95_idx.min(n - 1)]);
        BenchResult {
            name,
            iters: samples.len() as u32,
            min_us,
            median_us,
            p95_us,
            note: note.into(),
        }
    }

    fn ops_per_sec(&self) -> f64 {
        1_000_000.0 / self.median_us.max(1e-6)
    }
}

fn bench<F: FnMut()>(
    name: &'static str,
    warmup: u32,
    iters: u32,
    note: impl Into<String>,
    mut f: F,
) -> BenchResult {
    for _ in 0..warmup {
        f();
    }
    let mut samples = Vec::with_capacity(iters as usize);
    for _ in 0..iters {
        let start = Instant::now();
        f();
        samples.push(start.elapsed());
    }
    BenchResult::from_samples(name, samples, note)
}

fn main() {
    println!("KikkoScript Zero-Dependency Benchmark Suite");
    println!("===========================================");
    println!(
        "Memory layout: size_of::<Data>() = {} bytes (limit <= 24), size_of::<Slot>() = {} bytes (limit <= 32)",
        size_of::<Data>(),
        VM_SLOT_SIZE
    );
    const _: () = assert!(size_of::<Data>() <= 24);
    const _: () = assert!(VM_SLOT_SIZE <= 32);

    let mut results = Vec::new();

    // 1. Cold first-touch prelude typecheck vs warm cached prelude typecheck.
    let cold_start = Instant::now();
    let _ = black_box(typecheck_with_prelude(Source::source("x = 1 + 2\nx")).unwrap());
    let cold_dur = cold_start.elapsed();
    results.push(BenchResult::from_samples(
        "prelude_cold_typecheck",
        vec![cold_dur],
        "first-touch prelude baseline init",
    ));

    // 1b. Pure frontend lex + read + parse on a 1,000-line module.
    let mut large_mod = String::with_capacity(32_000);
    for i in 0..250 {
        large_mod.push_str(&format!(
            "fn-{} :: (Int, Int) -> Int\nfn-{} = (a, b) -> if a > b do a + {} else b * 2 end\nval-{} = fn-{} ({}, {})\n\n",
            i,
            i,
            i,
            i,
            i,
            i + 1,
            i + 2
        ));
    }
    let large_src = Source::named(&large_mod, "bench_1k.kk");
    results.push(bench(
        "frontend_lex_read_parse_1k_lines",
        3,
        30,
        "lex + read + expand + parse (1,000 lines)",
        || {
            parse_syntax(large_src.clone()).unwrap();
        },
    ));

    // 1c. Complex Unifier type-checking benchmark (ADTs, traits, unions, effects).
    let complex_src = Source::named(
        r#"
type Shape = | Circle Float | Rect (Float, Float) | Point
record Config = { host :: String, port :: Int, retries :: Int }
effect Audit
trait Describe[a] = do describe :: a -> String end
impl Describe for Shape do
    describe = s -> match s do
        | Circle r -> "circle:" ~ to-string r
        | Rect (w, h) -> "rect:" ~ to-string w ~ "x" ~ to-string h
        | Point -> "point"
    end
end
inspect-val :: Int | String -> String
inspect-val = v -> if is-int v do to-string (v + 1) else v end
run-check :: Config -> String can Audit
run-check = cfg -> do
    Audit (cfg.host ~ ":" ~ to-string cfg.port)
    s = describe (Rect (3.0, 4.0))
    s ~ "/" ~ inspect-val cfg.retries
end
run-check (Config { host = "127.0.0.1", port = 8443, retries = 3 })
"#,
        "complex_unifier.kk",
    );
    results.push(bench(
        "unifier_complex_typed_module",
        5,
        50,
        "Hybrid-B Unifier (ADT + record + trait + union + effect)",
        || {
            let ty = typecheck_with_prelude(complex_src.clone()).unwrap();
            black_box(ty);
        },
    ));

    // 1d. Span formatting and Syntax diagnostic rendering on multi-byte UTF-8 source.
    let err_src = Source::named("αβγ = \"héllo\"\nδ = αβγ + 42\n", "utf8_err.kk");
    let sample_err = typecheck_source(err_src).unwrap_err();
    results.push(bench(
        "span_format_syntax_diagnostic",
        20,
        500,
        "Syntax Display + UTF-8 line/caret Span formatting",
        || {
            let rendered = sample_err.to_string();
            black_box(rendered);
        },
    ));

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
fib = n -> if n <= 1 do n else fib (n - 1) + fib (n - 2) end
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
sum-to = (n, acc) -> if n <= 0 do acc else sum-to (n - 1, acc + n) end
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
build = (n, xs) -> if n <= 0 do xs else build (n - 1, xs ++ [n]) end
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
fill = (n, m) -> if n <= 0 do m else fill (n - 1, map-assoc n (n * 2) m) end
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

    // 3b. Cross-construct & inter-procedural Vaporization (on-raise + TakeFieldAt +
    //     RecordUpdate + multi-clause match + helper call).
    let cross_fbip_bc = host
        .compile_bytecode(Source::source(
            r#"
record St = { xs :: List[Int] }
append-one = (xs, x) -> xs ++ [x]
step = (st, n) -> do
    on-raise do | _ -> St { xs = [] } end
    St { ..st, xs = append-one (st.xs, n) }
end
build = (st, n) -> match (st, n) do
    | (st, 0) -> st
    | (st, n) -> build (step (st, n), n - 1)
end
count ((build (St { xs = [] }, 2000)).xs)
"#,
        ))
        .unwrap();
    results.push(bench(
        "fbip_cross_construct_2k",
        2,
        20,
        "O(N) Vaporization across on-raise, TakeFieldAt, match & helper",
        || {
            let v = host.run_bytecode(cross_fbip_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(2000));
            black_box(v);
        },
    ));

    // 3c. Multi-version shared-collection benchmark (10 forked branches over a
    //     2,000-entry shared BTreeMap, monitoring Arc::make_mut vs HAMT trade-off).
    let shared_map_bc = host
        .compile_bytecode(Source::source(
            r#"
fill = (n, m) -> if n <= 0 do m else fill (n - 1, map-assoc n n m) end
patch = (n, base, m) -> if n <= 0 do m else patch (n - 1, base, map-assoc (base + n) n m) end
run-branches = (b, base-map, acc) ->
    if b <= 0 do
        acc
    else
        branch = patch (200, b * 10000, base-map)
        run-branches (b - 1, base-map, acc + map-count branch)
    end
base = fill (2000, map-empty ())
run-branches (10, base, 0)
"#,
        ))
        .unwrap();
    results.push(bench(
        "shared_map_10_branches_2k",
        2,
        15,
        "10 forked 200-update branches over shared 2,000-entry Map",
        || {
            let v = host.run_bytecode(shared_map_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(22000));
            black_box(v);
        },
    ));

    // 4. Pure-KikkoScript std.json parse + stringify throughput.
    let json_bc = host
        .compile_bytecode(Source::source(
            r#"
payload = "{\"service\":\"kikko\",\"ports\":[80,443,8080],\"flags\":{\"tls\":true,\"ipv6\":false,\"retries\":3},\"tags\":[\"edge\",\"prod\",\"eu\"]}"
run-n = (n, acc) ->
    if n <= 0 do
        acc
    else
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
    if n <= 0 do
        ok
    else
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
    //     with custom ASCII `<ws>`, `#` comments, `flags #{:a}`, and `::` cuts.
    let mut nix_250 = String::from("# Kikko Nix config\n{\n");
    for i in 0..250 {
        nix_250.push_str(&format!("  opt_{} = \"val-{}\"; # comment {}\n", i, i, i));
    }
    nix_250.push_str("}\n");
    let nix_spans_src = format!(
        r###"
grammar Nix-Tokens do
    flags #{{:a}}
    token ws {{ [ <[\ \t\n]> | '#' <-[\n\r]>* ]* }}
    token ident {{ <alpha + [_]> <alnum + [_ -]>* }}
end
grammar Nix-G do
    flags #{{:a}}
    ..Nix-Tokens
    token str {{ '"' <[\x20..\x7E] - ["\\$]>* '"' }}
    rule attr {{ $<k>=<ident> '=' :: $<v>=<str> ';' }}
    rule top {{ ^ '{{' :: <attr>* '}}' $ }}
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
        "zero-copy Span-Node parse of 250-attr Nix file (custom ws + flags #{:a})",
        || {
            let v = host.run_bytecode(nix_spans_bc.clone()).unwrap();
            assert_eq!(v, Data::Integer(250));
            black_box(v);
        },
    ));

    // 5c. Live Helix-style viewport highlighting (uncompiled vs. CompiledGrammar + LTM-DFA)
    //     and O(1) incremental single-line edit on a 5,000-line file.
    let hl_grammar_src = r#"
grammar Bench-Highlight do
    flags #{:a}
    token esc           { '\\' . }
    token ident-inner   { <alpha + [_]> <alnum + [_]>* }
    token interp        { '${' <ident-inner> '}' }

    proto token tok     { <*> }
    multi token tok:sym<fn>      { <sym> >> }
    multi token tok:sym<let>     { <sym> >> }
    multi token tok:sym<if>      { <sym> >> }
    multi token tok:sym<else>    { <sym> >> }
    multi token tok:sym<match>   { <sym> >> }
    multi token tok:sym<return>  { <sym> >> }
    multi token tok:sym<true>    { <sym> >> }
    multi token tok:sym<false>   { <sym> >> }
    multi token tok:sym<lcomm>   { '//' \N* }
    multi token tok:sym<bopen>   { '/*' }
    multi token tok:sym<str>     { '"' [ <esc> | <interp> | <-["\\\n]> ]*? '"' }
    multi token tok:sym<hex>     { '0x' <xdigit>+ }
    multi token tok:sym<num>     { <digit>+ [ '.' <digit>+ ]? }
    multi token tok:sym<ident>   { <alpha + [_]> <alnum + [_]>* }
    multi token tok:sym<op>      { '->' | '==' | '!=' | '<=' | '>=' | <[=+*/<>-]> }
    multi token tok:sym<punct>   { <[(){}\[\],;:]> }
    multi token tok:sym<ws>      { <space>+ }

    token bclose        { '*/' }
    token bbody         { [ <!before '*/'> \N ]+ }
    token in-comment    { <bclose> | <bbody> }
end
Bench-Highlight
"#;
    let compiled_hl = Arc::new(host.eval_grammar_str(hl_grammar_src).unwrap());
    let tok_id = compiled_hl.rule_id("tok").unwrap();
    let mut viewport_60 = String::new();
    for i in 0..60 {
        viewport_60.push_str(&format!(
            "fn step_{}(x) -> let msg = \"val=${{x}}\\n\" + 0x{:X} // row {}\n",
            i,
            i + 16,
            i
        ));
    }
    let mut raw_rule_ids = BTreeMap::new();
    for (idx, k) in compiled_hl.rules_map().keys().enumerate() {
        raw_rule_ids.insert(k.clone(), RuleId(idx as u32));
    }
    let hl_opts = GrammarOptions::default().with_max_lookbehind_bytes(Some(256));

    results.push(bench(
        "uncompiled_grammar_viewport_60l",
        3,
        30,
        "20-rule proto/multi flat highlight scan of 60-line viewport (uncompiled)",
        || {
            let mut b = 5_000_000;
            let res = scan_grammar_highlights_prechecked(
                compiled_hl.rules_map(),
                &raw_rule_ids,
                "tok",
                &viewport_60,
                0,
                viewport_60.len(),
                SliceContext::full_document(),
                hl_opts,
                &mut b,
            )
            .unwrap();
            let flat = flatten_non_overlapping(&res.spans, |r| Some(r.0));
            black_box(flat.len());
        },
    ));

    results.push(bench(
        "compiled_grammar_viewport_60l",
        3,
        30,
        "20-rule proto/multi flat highlight scan of 60-line viewport (CompiledGrammar+LTM-DFA)",
        || {
            let mut b = 5_000_000;
            let res = compiled_hl
                .scan_highlights(
                    tok_id,
                    &viewport_60,
                    0,
                    viewport_60.len(),
                    SliceContext::full_document(),
                    hl_opts,
                    &mut b,
                )
                .unwrap();
            let flat = flatten_non_overlapping(&res.spans, |r| Some(r.0));
            black_box(flat.len());
        },
    ));

    let in_comment_id = compiled_hl.rule_id("in-comment").unwrap();
    let bopen_id = compiled_hl.rule_id("tok:sym<bopen>").unwrap();
    let bclose_id = compiled_hl.rule_id("bclose").unwrap();
    let mut inc_hl = IncrementalHighlighter::new(Arc::clone(&compiled_hl), tok_id, hl_opts)
        .with_transition(
            bopen_id,
            TransitionTarget::Push {
                target_rule: in_comment_id,
                params: vec![],
            },
        )
        .with_transition(bclose_id, TransitionTarget::Pop);
    let mut doc_5k: Vec<String> = (0..5_000)
        .map(|i| {
            format!(
                "fn step_{}(x) -> let msg = \"val=${{x}}\\n\" + 0x{:X} // row {}",
                i,
                i + 16,
                i
            )
        })
        .collect();
    {
        let mut init_budget = 50_000_000;
        let _ = inc_hl
            .highlight_viewport(doc_5k.len(), 0, doc_5k.len(), |i| doc_5k[i].as_str(), &mut init_budget)
            .unwrap();
    }
    let mut toggle = false;
    results.push(bench(
        "incremental_1line_edit_5k_file",
        10,
        200,
        "1-line edit + early convergence + flatten on 5,000-line file",
        || {
            toggle = !toggle;
            doc_5k[2_500] = if toggle {
                "fn step_2500(x) -> let msg = \"edited=${x}\\n\" + 0xBEEF // ok".to_string()
            } else {
                "fn step_2500(x) -> let msg = \"val=${x}\\n\" + 0x9D4 // row 2500".to_string()
            };
            inc_hl.apply_line_edit(2_500, 1, 1);
            let mut b = 500_000;
            let patch = inc_hl
                .update_from_edit(doc_5k.len(), 2_500, doc_5k.len(), |i| doc_5k[i].as_str(), &mut b)
                .unwrap();
            assert_eq!(patch.lines_lexed, 1);
            let flat = flatten_non_overlapping(&patch.lines[0].spans, |r| Some(r.0));
            black_box(flat.len());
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
            if n <= 0 do
                q.close ()
            else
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

    // 7. Wave 12C: direct FlatCst `actions Name for Grammar` (`GrammarReduceFlat`),
    //    self-hosted KK-in-KK viewport highlighting, and 10 MiB minified sub-line clipping.
    let nix_actions_src = format!(
        r###"
grammar Nix-Tokens do
    flags #{{:a}}
    token ws {{ [ <[\ \t\n]> | '#' <-[\n\r]>* ]* }}
    token ident {{ <alpha + [_]> <alnum + [_ -]>* }}
end
grammar Nix-G do
    flags #{{:a}}
    ..Nix-Tokens
    token str {{ '"' <[\x20..\x7E] - ["\\$]>* '"' }}
    rule attr {{ $<k>=<ident> '=' :: $<v>=<str> ';' }}
    rule top {{ ^ '{{' :: <attr>* '}}' $ }}
end
actions Nix-Count for Nix-G do
    ident = ctx -> str-len ctx.text
    str   = ctx -> str-len ctx.text
    attr  = ctx -> ctx.k + ctx.v
    top   = ctx -> sum ctx.attr
end
doc = '''
{}'''
match Nix-Count.parse.top doc do
    | Ok n -> n
    | Err _ -> -1
end
"###,
        nix_250
    );
    let expected_nix_sum: i64 = (0..250)
        .map(|i| {
            let digits = i.to_string().len() as i64;
            (4 + digits) + (6 + digits)
        })
        .sum();
    let nix_actions_bc = host
        .compile_bytecode(Source::source(&nix_actions_src))
        .unwrap();
    assert_eq!(
        host.run_bytecode(nix_actions_bc.clone()).unwrap(),
        Data::Integer(expected_nix_sum)
    );
    results.push(bench(
        "kikko_nix_actions_flat_250_attrs",
        2,
        20,
        "direct FlatCst actions over 250-attr Nix file (Nix-Count.parse.top)",
        || {
            let v = host.run_bytecode(nix_actions_bc.clone()).unwrap();
            black_box(v);
        },
    ));

    let kk_500_lines: Vec<&str> = PRELUDE_SOURCE.lines().take(500).collect();
    assert_eq!(kk_500_lines.len(), 500);
    let mut kk_hl = new_kk_highlighter();
    {
        let mut init_budget = DEFAULT_HIGHLIGHT_STEP_BUDGET;
        let vp = kk_hl
            .highlight_viewport(
                kk_500_lines.len(),
                200,
                260,
                |i| kk_500_lines[i],
                &mut init_budget,
            )
            .unwrap();
        assert!(!vp.truncated);
        assert_eq!(vp.lines.len(), 60);
        let total_spans: usize = vp.lines.iter().map(|l| l.spans.len()).sum();
        assert!(total_spans > 0);
    }
    results.push(bench(
        "kk_highlight_grammar_viewport_60l",
        3,
        50,
        "KK-in-KK highlight grammar 60-line viewport scan (lines 200..260)",
        || {
            let mut b = DEFAULT_HIGHLIGHT_STEP_BUDGET;
            let vp = kk_hl
                .highlight_viewport(
                    kk_500_lines.len(),
                    200,
                    260,
                    |i| kk_500_lines[i],
                    &mut b,
                )
                .unwrap();
            let span_count: usize = vp.lines.iter().map(|l| l.spans.len()).sum();
            black_box(span_count);
        },
    ));

    let json_hl_src = r#"
grammar Bench-Json-Highlight do
    flags #{:a}
    proto token tok { <*> }
    multi token tok:sym<str>   { '"' [ '\\' \N | <-["\\\n]> ]* '"' }
    multi token tok:sym<num>   { '-'? <digit>+ [ '.' <digit>+ ]? [ <[eE]> <[+-]>? <digit>+ ]? }
    multi token tok:sym<bool>  { [ 'true' | 'false' ] >> }
    multi token tok:sym<null>  { 'null' >> }
    multi token tok:sym<punct> { <[{}\[\]:,]> }
    multi token tok:sym<ws>    { <space>+ }
end
Bench-Json-Highlight
"#;
    let compiled_json = Arc::new(host.eval_grammar_str(json_hl_src).unwrap());
    let json_tok_id = compiled_json.rule_id("tok").unwrap();
    let json_ws_id = compiled_json.rule_id("tok:sym<ws>").unwrap();

    // 128-byte minified JSON chunk repeated 81,920 times = exact 10 MiB single line.
    let json_chunk = r#"{"id":1048576,"service":"kikko-edge-gateway","host":"10.0.42.7","port":8443,"tls":true,"active":false,"meta":null,"rate":99.95},"#;
    assert_eq!(json_chunk.len(), 128);
    let min_repeats = (10 * 1024 * 1024) / json_chunk.len();
    let mut minified_10mb = String::with_capacity(min_repeats * json_chunk.len());
    for _ in 0..min_repeats {
        minified_10mb.push_str(json_chunk);
    }
    assert_eq!(minified_10mb.len(), 10 * 1024 * 1024);

    let min_opts = GrammarOptions {
        max_depth: 64,
        max_steps: 500_000_000,
        max_bytes: 16 * 1024 * 1024,
        max_alloc_bytes: 16 * 1024 * 1024,
        max_lookbehind_bytes: Some(64),
    };
    let mut min_hl = IncrementalHighlighter::new(Arc::clone(&compiled_json), json_tok_id, min_opts)
        .with_transparent_rules(&[json_tok_id, json_ws_id]);
    let clip_range = (5_000_000usize, 5_000_120usize);
    {
        let mut init_budget = 500_000_000usize;
        let vp = min_hl
            .highlight_viewport_clipped(
                1,
                0,
                1,
                Some(clip_range),
                |_| minified_10mb.as_str(),
                &mut init_budget,
            )
            .unwrap();
        assert!(!vp.truncated);
        assert_eq!(vp.lines.len(), 1);
        assert!(
            min_hl.subline_checkpoint_count(0)
                >= minified_10mb.len() / SUBLINE_CHECKPOINT_STRIDE - 2
        );
        let spans = &vp.lines[0].spans;
        assert!(!spans.is_empty());
        assert!(spans
            .iter()
            .all(|sp| sp.start >= clip_range.0 && sp.end <= clip_range.1 && sp.start < sp.end));

        let chunk_base = (clip_range.0 / json_chunk.len()) * json_chunk.len();
        let ref_slice = &minified_10mb[chunk_base..chunk_base + 3 * json_chunk.len()];
        let mut ref_hl =
            IncrementalHighlighter::new(Arc::clone(&compiled_json), json_tok_id, min_opts)
                .with_transparent_rules(&[json_tok_id, json_ws_id]);
        let mut ref_budget = 1_000_000usize;
        let ref_vp = ref_hl
            .highlight_viewport(1, 0, 1, |_| ref_slice, &mut ref_budget)
            .unwrap();
        assert!(!ref_vp.truncated);
        let rel_s = clip_range.0 - chunk_base;
        let rel_e = clip_range.1 - chunk_base;
        let expected: Vec<HighlightSpan> = ref_vp.lines[0]
            .spans
            .iter()
            .filter_map(|&sp| {
                if sp.end <= rel_s || sp.start >= rel_e {
                    return None;
                }
                let ns = sp.start.max(rel_s) + chunk_base;
                let ne = sp.end.min(rel_e) + chunk_base;
                (ns < ne).then_some(HighlightSpan {
                    start: ns,
                    end: ne,
                    ..sp
                })
            })
            .collect();
        assert_eq!(spans.as_slice(), expected.as_slice());

        let init_steps = 500_000_000usize - init_budget;
        let mut steady_budget = 500_000usize;
        let steady_vp = min_hl
            .highlight_viewport_clipped(
                1,
                0,
                1,
                Some(clip_range),
                |_| minified_10mb.as_str(),
                &mut steady_budget,
            )
            .unwrap();
        assert!(!steady_vp.truncated);
        assert_eq!(steady_vp.lines[0].spans.as_slice(), expected.as_slice());
        let steady_steps = 500_000usize - steady_budget;
        assert!(steady_steps * 500 < init_steps);
    }
    results.push(bench(
        "minified_10mb_clipped_viewport",
        5,
        200,
        "120B horizontal clipped viewport at 5MB in 10 MiB minified line",
        || {
            let mut b = 500_000usize;
            let vp = min_hl
                .highlight_viewport_clipped(
                    1,
                    0,
                    1,
                    Some(clip_range),
                    |_| minified_10mb.as_str(),
                    &mut b,
                )
                .unwrap();
            let flat = flatten_non_overlapping(&vp.lines[0].spans, |r| Some(r.0));
            black_box(flat.len());
        },
    ));

    println!();
    println!(
        "{:<34} {:>6} {:>10} {:>10} {:>10} {:>12}  Notes",
        "Benchmark", "Iters", "min us", "median us", "p95 us", "iters / sec"
    );
    println!("{}", "-".repeat(122));
    for r in &results {
        println!(
            "{:<34} {:>6} {:>10.1} {:>10.1} {:>10.1} {:>12.1}  {}",
            r.name,
            r.iters,
            r.min_us,
            r.median_us,
            r.p95_us,
            r.ops_per_sec(),
            r.note
        );
    }
}
