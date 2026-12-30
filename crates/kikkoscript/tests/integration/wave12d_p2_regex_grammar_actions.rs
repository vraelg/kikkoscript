//! Wave 12D Pass 2 integration tests:
//! - KK2-P1-06: Nested named captures around subrules (`$<outer>=[ $<inner>=<expr> ]`,
//!   mixed inner/outer aliases, same-rule nested aliases, parity across `parse`,
//!   `parse-opts`, `reduce`, and oversized `> 4096` fallback).
//! - KK2-P1-07: `actions` `Name.parse-opts.<rule>`, `grammar-trace-opts`,
//!   `std.grammar.trace-opts`, unified 16 MiB default `max_bytes` across all grammar
//!   entry points, `CompilerInternal` source rejection for `__grammar-reduce-flat-opts`,
//!   and `.kkb` v2 round-trip.
//! - KK2-P2-02: Positional backref `$N` isolation across `&` conjunction branches.
//! - KK2-P2-04: Implicit `$<builtin>` backref capture isolation (zero leak into
//!   `RegexMatch`, `Parse-Node`, `Span-Node`, or `grammar-trace` events) and accurate
//!   `cst-mismatch` `offset`/`line`/`col`/`rule`/`found` on both `FlatCst` and fallback paths.

use std::{collections::BTreeMap, sync::Arc};

use kikkoscript::{
    common::{
        bytecode::{decode_host_bytecode, encode_host_bytecode},
        opcode::Opcode,
        regex::{parse_grammar, RegexProgram, RegexRuntimeError, DEFAULT_MAX_GRAMMAR_BYTES},
        Builtin, Closure, Data, RecordData, Source,
    },
    compile_with_prelude_checked, typecheck_with_prelude, Fiber, Host, Lambda,
};

fn eval_script(code: &str) -> Data {
    let (closure, _ty) = compile_with_prelude_checked(Source::source(code))
        .expect("script must compile and typecheck");
    Fiber::init(closure).eval().expect("script must evaluate")
}

#[test]
fn kk2_p1_06_nested_named_captures_actions_parity_and_oversized_fallback() {
    // 1. Nested named captures around subrules: exact parity across `parse`, `parse-opts`,
    //    and `reduce`.
    let code = r#"
use std.grammar.{ default-opts }

grammar Nested-G do
    token num  { <digit>+ }
    token word { <alpha>+ }
    rule  wrap { $<outer>=[ '[' $<inner>=<num> ']' ] }
    rule  mixed { $<outer>=[ $<inner>=<word> ':' <num> ] }
    token alt-same { $<outer>=[ 'x' $<inner>=<num> | 'y' <num> ] }
    rule  same-pair { $<outer>=[ $<inner>=<num> ',' <num> ] }
    rule  multi-unaliased { $<outer>=[ <word> '=' <num> ] }
end

actions Eval for Nested-G do
    num  = ctx -> unwrap-or 0 (parse-int ctx.text)
    word = ctx -> ctx.text
    wrap = ctx -> (ctx.inner, ctx.num, ctx.captures.outer, ctx.captures.inner)
    mixed = ctx -> (ctx.inner, ctx.outer, ctx.captures.outer)
    alt-same = ctx -> (ctx.inner, ctx.outer, ctx.captures.outer)
    same-pair = ctx -> (ctx.inner, ctx.outer, ctx.num, ctx.captures.outer)
    multi-unaliased = ctx -> (ctx.word, ctx.num, ctx.captures.outer)
end

check-all = (p, po, r) -> do
    vp = unwrap p
    vpo = unwrap po
    vr = unwrap r
    assert-eq vp vpo
    assert-eq vp vr
    vp
end

r-wrap = check-all (
    Eval.parse.wrap "[42]",
    Eval.parse-opts.wrap default-opts "[42]",
    Eval.reduce.wrap (unwrap (grammar-parse-result Nested-G "wrap" "[42]"))
)
assert-eq r-wrap (42, 42, "[42]", "42")

r-mixed = check-all (
    Eval.parse.mixed "foo:7",
    Eval.parse-opts.mixed default-opts "foo:7",
    Eval.reduce.mixed (unwrap (grammar-parse-result Nested-G "mixed" "foo:7"))
)
assert-eq r-mixed ("foo", 7, "foo:7")

r-alt-x = check-all (
    Eval.parse.alt-same "x9",
    Eval.parse-opts.alt-same default-opts "x9",
    Eval.reduce.alt-same (unwrap (grammar-parse-result Nested-G "alt-same" "x9"))
)
assert-eq r-alt-x (Some 9, None, "x9")

r-alt-y = check-all (
    Eval.parse.alt-same "y8",
    Eval.parse-opts.alt-same default-opts "y8",
    Eval.reduce.alt-same (unwrap (grammar-parse-result Nested-G "alt-same" "y8"))
)
assert-eq r-alt-y (None, Some 8, "y8")

r-same-pair = check-all (
    Eval.parse.same-pair "3,5",
    Eval.parse-opts.same-pair default-opts "3,5",
    Eval.reduce.same-pair (unwrap (grammar-parse-result Nested-G "same-pair" "3,5"))
)
assert-eq r-same-pair (3, 5, [3, 5], "3,5")

r-multi = check-all (
    Eval.parse.multi-unaliased "k=11",
    Eval.parse-opts.multi-unaliased default-opts "k=11",
    Eval.reduce.multi-unaliased (unwrap (grammar-parse-result Nested-G "multi-unaliased" "k=11"))
)
assert-eq r-multi ("k", 11, "k=11")

true
"#;
    assert_eq!(eval_script(code), Data::Boolean(true));

    // 2. Negative typecheck: `$<outer>=[ '[' $<inner>=<num> ']' ]` must NOT expose
    //    a bogus `ctx.outer` typed subrule field (innermost alias wins at runtime).
    let bad_outer_code = r#"
grammar Nested-Bad do
    token num  { <digit>+ }
    rule  wrap { $<outer>=[ '[' $<inner>=<num> ']' ] }
end

actions Bad for Nested-Bad do
    num  = ctx -> unwrap-or 0 (parse-int ctx.text)
    wrap = ctx -> ctx.outer
end
Bad.parse.wrap "[1]"
"#;
    let err = typecheck_with_prelude(Source::source(bad_outer_code))
        .expect_err("accessing ctx.outer when inner alias claims the subrule must fail typecheck");
    assert!(
        err.to_string().contains("outer"),
        "expected error mentioning missing field `outer`, got: {}",
        err
    );

    // 3. Oversized (> 4096 plan refs) actions fallback path must still expose typed
    //    `parse-opts.<rule>` via `__grammar-typed-parse-opts` and honor custom `max-depth`.
    let mut big_src = String::from(
        "use std.grammar.{ default-opts }\ngrammar Big-G do\n    token leaf { 'x' }\n    rule deep { '(' <deep> ')' | <leaf> }\n",
    );
    // 70 rules each referencing 65 rules => 70 * 65 = 4550 > 4096 plan refs.
    for i in 0..70usize {
        big_src.push_str(&format!("    token t{} {{ 'a' }}\n", i));
    }
    big_src.push_str("    rule hub { ");
    for i in 0..65usize {
        if i > 0 {
            big_src.push_str(" | ");
        }
        big_src.push_str(&format!("<t{}>", i));
    }
    big_src.push_str(" }\n");
    for j in 0..64usize {
        big_src.push_str(&format!("    rule r{} {{ ", j));
        for i in 0..65usize {
            if i > 0 {
                big_src.push_str(" | ");
            }
            big_src.push_str(&format!("<t{}>", i));
        }
        big_src.push_str(" }\n");
    }
    big_src.push_str("end\n\nactions Big-Act for Big-G do\n");
    big_src.push_str("    leaf = _ -> 0\n");
    big_src.push_str("    deep = ctx -> match ctx.deep do | Some n -> n + 1 | None -> 0 end\n");
    big_src.push_str("end\n\n");
    big_src.push_str(
        r#"
payload = str-repeat 150 "(" ~ "x" ~ str-repeat 150 ")"
res-default = Big-Act.parse.deep payload
res-deep = Big-Act.parse-opts.deep (Grammar-Opts { ..default-opts, max-depth = 512 }) payload
(match res-default do | Err e -> e.kind | Ok _ -> "ok" end, unwrap res-deep)
"#,
    );
    let out = eval_script(&big_src);
    assert_eq!(
        out,
        Data::tuple(vec![Data::string("Max-Depth"), Data::Integer(150)])
    );
}

#[test]
fn kk2_p1_07_actions_parse_opts_grammar_trace_opts_default_16mib_and_kkb_v2() {
    // 1. Deep recursion with `Name.parse-opts.<rule>`, `max-bytes`, `max-steps`,
    //    `grammar-trace-opts`, and `std.grammar.trace-opts`.
    let code = r#"
use std.grammar.{ default-opts, trace-opts }

grammar Paren-G do
    rule top { '(' <top> ')' | 'x' }
end

actions Depth for Paren-G do
    top = ctx -> match ctx.top do
        | Some n -> n + 1
        | None   -> 0
    end
end

deep = str-repeat 200 "(" ~ "x" ~ str-repeat 200 ")"

;; Default `Name.parse` stops at depth 96.
err-default = match Depth.parse.top deep do
    | Err e -> e.kind
    | Ok _  -> "unexpected-ok"
end
assert-eq err-default "Max-Depth"

;; `Name.parse-opts` succeeds with `max-depth = 512`.
deep-opts = Grammar-Opts { ..default-opts, max-depth = 512 }
assert-eq (unwrap (Depth.parse-opts.top deep-opts deep)) 200

;; `max-bytes` failure surfaces as `Input-Too-Large`.
small-bytes = Grammar-Opts { ..default-opts, max-bytes = 10 }
err-bytes = match Depth.parse-opts.top small-bytes deep do
    | Err e -> e.kind
    | Ok _  -> "unexpected-ok"
end
assert-eq err-bytes "Input-Too-Large"

;; `max-steps` failure surfaces as `Step-Budget`.
small-steps = Grammar-Opts { ..default-opts, max-steps = 5 }
err-steps = match Depth.parse-opts.top small-steps deep do
    | Err e -> e.kind
    | Ok _  -> "unexpected-ok"
end
assert-eq err-steps "Step-Budget"

;; `grammar-trace-opts` and `std.grammar.trace-opts` honor `max-depth = 512`.
(m1, evs1) = grammar-trace-opts deep-opts Paren-G "top" deep
assert (is-some m1)
assert (list-len evs1 > 200)

(m2, evs2) = trace-opts deep-opts Paren-G "top" deep
assert (is-some m2)
assert-eq (list-len evs1) (list-len evs2)

;; `trace-opts` raises `:std/grammar-error` when `max-bytes` is exceeded.
caught-too-large = handle (do
    _ = trace-opts small-bytes Paren-G "top" deep
    false
end) with do
    | raise :std/grammar-error info if is-record info ->
        match map-get "message" (record-to-map info) do
            | Some message if is-string message -> str-contains message "max_bytes"
            | _                                 -> false
        end
end
assert caught-too-large

true
"#;
    assert_eq!(eval_script(code), Data::Boolean(true));

    // 2. Prelude auto-load: calling `grammar-trace-opts` without `use std.grammar`
    //    must lazily load `std.grammar` and canonical `Grammar-Opts`.
    let autoload_code = r#"
grammar Mini-G do
    rule top { 'ok' }
end
opts = Grammar-Opts { max-depth = 64, max-steps = 10000, max-bytes = 1024 }
(m, evs) = grammar-trace-opts opts Mini-G "top" "ok"
(is-some m, list-len evs > 0)
"#;
    assert_eq!(
        eval_script(autoload_code),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)])
    );

    // 2b. Shadowing `Grammar-Opts` locally cannot hijack `actions` `parse-opts`
    //     or `grammar-trace-opts` (canonical std.grammar `Grammar-Opts` is required).
    let shadow_code = r#"
record Grammar-Opts = { bogus :: Int }
grammar Mini-G do
    rule top { 'ok' }
end
actions M for Mini-G do
    top = ctx -> ctx.text
end
M.parse-opts.top (Grammar-Opts { bogus = 1 }) "ok"
"#;
    assert!(
        typecheck_with_prelude(Source::source(shadow_code)).is_err(),
        "user-defined shadowed Grammar-Opts must not unify with actions parse-opts"
    );

    // 3. Outer Fiber step budget still caps fail-closed even when caller passes a huge `max-steps`.
    let budget_code = r#"
use std.grammar.{ default-opts }
grammar Paren-G do
    rule top { '(' <top> ')' | 'x' }
end
actions Depth for Paren-G do
    top = ctx -> match ctx.top do | Some n -> n + 1 | None -> 0 end
end
deep = str-repeat 200 "(" ~ "x" ~ str-repeat 200 ")"
Depth.parse-opts.top (Grammar-Opts { ..default-opts, max-depth = 512, max-steps = 50000000 }) deep
"#;
    let err = Host::new()
        .with_step_budget(2_000)
        .eval_str(budget_code)
        .expect_err("outer Fiber step budget must cap parse-opts fail-closed");
    assert!(
        err.to_string().contains("Budget") || err.to_string().contains("step budget"),
        "expected step Budget error, got: {}",
        err
    );

    // 4. Unified 16 MiB default `max_bytes` across `parse_grammar`, `grammar-parse`,
    //    `grammar-parse-result`, `grammar-trace`, and `actions` `parse`.
    let rx = Arc::new(RegexProgram::compile_with_inline_adverbs("'a'+").expect("rx"));
    let mut rules = BTreeMap::new();
    rules.insert(String::from("top"), rx);
    let oversized = "a".repeat(DEFAULT_MAX_GRAMMAR_BYTES + 1);
    let mut steps = 100_000usize;
    let parse_err = parse_grammar(&rules, "top", &oversized, &mut steps, true)
        .expect_err("parse_grammar must reject > 16 MiB input by default");
    assert_eq!(
        parse_err,
        RegexRuntimeError::InputTooLarge(DEFAULT_MAX_GRAMMAR_BYTES)
    );

    let big_check_code = r#"
grammar Big-Check do
    rule top { 'a'+ }
end
actions Echo for Big-Check do
    top = ctx -> str-len ctx.text
end
big = str-repeat 16777217 "a"
res-action = match Echo.parse.top big do
    | Err e -> e.kind
    | Ok _  -> "unexpected-ok"
end
res-parse = handle (do
    _ = grammar-parse Big-Check "top" big
    "unexpected-ok"
end) with do
    | raise :std/grammar-error _ -> "grammar-error"
end
res-trace = handle (do
    _ = grammar-trace Big-Check "top" big
    "unexpected-ok"
end) with do
    | raise :std/grammar-error _ -> "grammar-error"
end
(res-action, res-parse, res-trace)
"#;
    assert_eq!(
        eval_script(big_check_code),
        Data::tuple(vec![
            Data::string("Input-Too-Large"),
            Data::string("grammar-error"),
            Data::string("grammar-error"),
        ])
    );

    // 5. Source-level rejection of `__grammar-reduce-flat-opts` (bare and applied).
    for src in [
        "x = __grammar-reduce-flat-opts\nx",
        "__grammar-reduce-flat-opts 1 2 3 4 5 6",
    ] {
        let err = compile_with_prelude_checked(Source::source(src))
            .expect_err("direct source reference to __grammar-reduce-flat-opts must be rejected");
        assert!(
            err.to_string().contains("__grammar-reduce-flat-opts")
                || err.to_string().contains("Unknown")
                || err.to_string().contains("internal"),
            "unexpected error for `{}`: {}",
            src,
            err
        );
    }

    // 6. `.kkb` v2 round-trip for `actions` using `Name.parse-opts.<rule>` and `Name.parse.<rule>`.
    let roundtrip_src = r#"
use std.grammar.{ default-opts }
grammar RT-G do
    rule top { '(' <top> ')' | 'x' }
end
actions RT for RT-G do
    top = ctx -> match ctx.top do | Some n -> n + 1 | None -> 0 end
end
deep = str-repeat 160 "(" ~ "x" ~ str-repeat 160 ")"
(
    unwrap (RT.parse.top "(x)"),
    unwrap (RT.parse-opts.top (Grammar-Opts { ..default-opts, max-depth = 512 }) deep)
)
"#;
    let (closure, _) =
        compile_with_prelude_checked(Source::source(roundtrip_src)).expect("compile roundtrip");
    let bytes = encode_host_bytecode(&closure.lambda, &[]).expect("encode .kkb v2");
    let (decoded, _) = decode_host_bytecode(&bytes).expect("decode .kkb v2");
    let val = Fiber::init(Closure::wrap(decoded))
        .eval()
        .expect("eval decoded .kkb v2");
    assert_eq!(
        val,
        Data::tuple(vec![Data::Integer(1), Data::Integer(160)])
    );
}

#[test]
fn kk2_p2_02_conj_positional_backref_isolation_script_level() {
    // 1. Disallowed sibling/self positional backref inside `&` fails at compile time.
    for bad in [
        r#"regex-match /('a'+?) & $0/ "aa""#,
        r#"regex-match /('a') & [ ('b') $0 ]/ "ab""#,
    ] {
        let err = compile_with_prelude_checked(Source::source(bad))
            .expect_err("sibling positional backref inside & must fail at compile time");
        assert!(
            err.to_string().contains("$0") || err.to_string().contains("capture"),
            "unexpected error for `{}`: {}",
            bad,
            err
        );
    }

    // 2. Monotonic slot numbers after `&` work cleanly.
    let ok_code = r#"
m1 = regex-match /[ ('a'+) & ('a'+) ] '-' $0 '-' $1/ "aa-aa-aa"
m2 = regex-match /[ ('a'+) & ('a'+) ] '-' $0 '-' $1/ "aa-aa-a"
(is-some m1, is-none m2)
"#;
    assert_eq!(
        eval_script(ok_code),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)])
    );
}

#[test]
fn kk2_p2_04_implicit_builtin_backref_no_leak_and_cst_mismatch_location() {
    // 1. Implicit `$<builtin>` backref must not leak into `RegexMatch`, `Parse-Node`,
    //    `Span-Node`, or `grammar-trace` events; explicit `$<digit>='x'` is preserved.
    let cap_code = r#"
is-empty-map = m -> list-len (map-keys m) == 0

m1 = unwrap (regex-match /<digit> '-' $<digit>/ "7-7")
assert-eq m1.text "7-7"
assert (is-empty-map m1.captures)

m2 = unwrap (regex-match /$<digit>='x' <digit> '-' $<digit>/ "x7-7")
assert-eq m2.text "x7-7"
assert-eq (map-get "digit" m2.captures) (Some "x")

grammar Dig-G do
    rule top { <digit> '-' $<digit> }
end

p-match = unwrap (grammar-parse Dig-G "top" "5-5")
assert (is-empty-map p-match.captures)

p-node = unwrap (grammar-parse-tree Dig-G "top" "5-5")
p-caps = match p-node do | Parse-Node info -> info.captures end
assert (is-empty-map p-caps)

s-node = unwrap (grammar-parse-spans Dig-G "top" "5-5")
s-caps = match s-node do | Span-Node info -> info.captures end
assert (is-empty-map s-caps)

(tr-m, tr-evs) = grammar-trace Dig-G "top" "5-5"
assert (is-empty-map (unwrap tr-m).captures)
all-ev-caps-empty = all (ev -> is-empty-map ev.captures) tr-evs
assert all-ev-caps-empty

true
"#;
    assert_eq!(eval_script(cap_code), Data::Boolean(true));

    // 2. `cst-mismatch` on `FlatCst` (`Builtin::GrammarReduceFlat`) reports the actual
    //    failing child node's `rule`, `offset`, `line`, `col`, and `found`.
    let rx_doc = Arc::new(RegexProgram::compile_with_inline_adverbs("'a' \\n '  ' <item>").expect("doc rx"));
    let rx_item = Arc::new(RegexProgram::compile_with_inline_adverbs("<digit>+").expect("item rx"));
    let grammar = Data::Record(Arc::new(RecordData::from_sorted_small(vec![
        (String::from("doc"), Data::Regex(rx_doc)),
        (String::from("item"), Data::Regex(rx_item)),
    ])));
    let dummy_reducer = eval_script("ctx -> ctx.text");
    let reducers = Data::Record(Arc::new(RecordData::from_sorted_small(vec![
        (String::from("doc"), dummy_reducer.clone()),
        (String::from("item"), dummy_reducer),
    ])));

    let run_flat_mismatch = |item_caps: Vec<Data>, item_subs: Vec<Data>| -> Data {
        let plan_data = Data::list(vec![
            Data::tuple(vec![
                Data::string("doc"),
                Data::Integer(2),
                Data::Boolean(false),
                Data::list(Vec::new()),
                Data::list(Vec::new()),
                Data::list(vec![Data::tuple(vec![
                    Data::string("item"),
                    Data::string("item"),
                    Data::Integer(0),
                ])]),
            ]),
            Data::tuple(vec![
                Data::string("item"),
                Data::Integer(2),
                Data::Boolean(false),
                Data::list(Vec::new()),
                Data::list(item_caps),
                Data::list(item_subs),
            ]),
        ]);
        let mut lam = Lambda::empty();
        lam.constants
            .push(Data::Builtin(Builtin::GrammarReduceFlat));
        lam.constants.push(grammar.clone());
        lam.constants.push(Data::string("doc"));
        lam.constants.push(reducers.clone());
        lam.constants.push(plan_data);
        lam.constants.push(Data::string("a\n  99"));
        for idx in 0..6u16 {
            lam.emit(Opcode::Con);
            lam.emit_u16(idx);
        }
        lam.emit(Opcode::CallN);
        lam.emit_u8(5);
        lam.verify_detailed().expect("mismatch lambda verifies");
        Fiber::init(Closure::wrap(Arc::new(lam)))
            .eval()
            .expect("mismatch eval returns Err(Parse-Error)")
    };

    // 2a. Missing capture on child `<item>` at byte offset 4 (line 2, col 3), text "99".
    let cap_mismatch = run_flat_mismatch(
        vec![Data::tuple(vec![
            Data::string("missing_cap"),
            Data::Integer(0),
        ])],
        Vec::new(),
    );
    // 2b. Missing subrule on child `<item>` at byte offset 4 (line 2, col 3), text "99".
    let sub_mismatch = run_flat_mismatch(
        Vec::new(),
        vec![Data::tuple(vec![
            Data::string("missing_child"),
            Data::string("doc"),
            Data::Integer(0),
        ])],
    );

    // 2c. `Builtin::GrammarReduceFlatOpts` also reports real child location on mismatch.
    let opts_rec = Data::Record(Arc::new(RecordData::from_sorted_small(vec![
        (String::from("max-bytes"), Data::Integer(1024)),
        (String::from("max-depth"), Data::Integer(64)),
        (String::from("max-steps"), Data::Integer(100_000)),
    ])));
    let opts_plan = Data::list(vec![
        Data::tuple(vec![
            Data::string("doc"),
            Data::Integer(2),
            Data::Boolean(false),
            Data::list(Vec::new()),
            Data::list(Vec::new()),
            Data::list(vec![Data::tuple(vec![
                Data::string("item"),
                Data::string("item"),
                Data::Integer(0),
            ])]),
        ]),
        Data::tuple(vec![
            Data::string("item"),
            Data::Integer(2),
            Data::Boolean(false),
            Data::list(Vec::new()),
            Data::list(vec![Data::tuple(vec![
                Data::string("missing_cap_opts"),
                Data::Integer(0),
            ])]),
            Data::list(Vec::new()),
        ]),
    ]);
    let mut opts_lam = Lambda::empty();
    opts_lam
        .constants
        .push(Data::Builtin(Builtin::GrammarReduceFlatOpts));
    opts_lam.constants.push(opts_rec);
    opts_lam.constants.push(grammar);
    opts_lam.constants.push(Data::string("doc"));
    opts_lam.constants.push(reducers);
    opts_lam.constants.push(opts_plan);
    opts_lam.constants.push(Data::string("a\n  99"));
    for idx in 0..7u16 {
        opts_lam.emit(Opcode::Con);
        opts_lam.emit_u16(idx);
    }
    opts_lam.emit(Opcode::CallN);
    opts_lam.emit_u8(6);
    opts_lam
        .verify_detailed()
        .expect("opts mismatch lambda verifies");
    let opts_cap_mismatch = Fiber::init(Closure::wrap(Arc::new(opts_lam)))
        .eval()
        .expect("opts mismatch eval returns Err(Parse-Error)");

    for (label, res) in [
        ("capture", cap_mismatch),
        ("subrule", sub_mismatch),
        ("opts-capture", opts_cap_mismatch),
    ] {
        let Data::Label(lb) = res else {
            panic!("{}: expected Err(Parse-Error), got {:?}", label, res);
        };
        assert_eq!(lb.0.as_str(), "Err", "{}: expected Err label", label);
        let Data::Record(rec) = &lb.1 else {
            panic!("{}: expected Parse-Error record, got {:?}", label, lb.1);
        };
        assert_eq!(rec.get("kind"), Some(&Data::string("cst-mismatch")));
        assert_eq!(rec.get("rule"), Some(&Data::string("item")));
        assert_eq!(rec.get("offset"), Some(&Data::Integer(4)));
        assert_eq!(rec.get("line"), Some(&Data::Integer(2)));
        assert_eq!(rec.get("col"), Some(&Data::Integer(3)));
        let found_str = match rec.get("found") {
            Some(Data::String(s)) => s.as_str(),
            other => panic!("{}: expected found String, got {:?}", label, other),
        };
        assert!(
            found_str.contains("99"),
            "{}: expected found to reference input at offset 4, got {:?}",
            label,
            found_str
        );
    }

    // 3. Fallback `__grammar-typed-parse` and `__grammar-typed-parse-opts` report real
    //    `root.start`, `root.rule`, `line`, `col`, and `found` matching `FlatCst`,
    //    and `__grammar-typed-line-col` / `__grammar-typed-format-found` clamp out-of-bounds
    //    offsets and escape control/BiDi characters identically to `regex::types`.
    let fallback_loc_code = r#"
use std.grammar.{ default-opts }
grammar Shift-G do
    token top { 'ab' \n '  ' <( <digit>+ }
end
fail-red = _ -> Err "forced mismatch"
e1 = match __grammar-typed-parse Shift-G "top" fail-red "ab\n  77" do
    | Err e -> (e.kind, e.rule, e.offset, e.line, e.col, e.found)
    | Ok _  -> ("ok", "", 0, 0, 0, "")
end
e2 = match __grammar-typed-parse-opts default-opts Shift-G "top" fail-red "ab\n  77" do
    | Err e -> (e.kind, e.rule, e.offset, e.line, e.col, e.found)
    | Ok _  -> ("ok", "", 0, 0, 0, "")
end
assert-eq e1 e2
assert-eq (__grammar-typed-line-col "ab\n  77" 999) (2, 5)
assert-eq (__grammar-typed-line-col "ab\n  77" -5) (1, 1)
assert-eq (__grammar-typed-format-found "ab\n  77" 5) "'77'"
assert-eq (__grammar-typed-format-found "ab\n  77" 999) "end of input"
assert-eq (__grammar-typed-format-found "a\nb" 1) "'\\n'"
assert-eq (__grammar-typed-format-found "a\x1bb" 1) "control char (U+001B)"
assert-eq (__grammar-typed-format-found "a\u{202E}b" 1) "BiDi override (U+202E)"
e1
"#;
    assert_eq!(
        eval_script(fallback_loc_code),
        Data::tuple(vec![
            Data::string("cst-mismatch"),
            Data::string("top"),
            Data::Integer(5),
            Data::Integer(2),
            Data::Integer(3),
            Data::string("'77'"),
        ])
    );
}

#[test]
fn wave12d_p2_grammar_trace_opts_caller_max_steps_catchable_vs_sandbox_budget_fatal() {
    // 1. Caller-configured `max-steps = 5` on `grammar-trace-opts` and
    //    `std.grammar.trace-opts` raises catchable `:std/grammar-error` both
    //    without an outer sandbox and inside `Host::sandbox(500_000)` where
    //    the outer Fiber still has remaining step budget.
    let catch_code = r#"
use std.grammar.{ default-opts, trace-opts }

grammar Paren-G do
    rule top { '(' <top> ')' | 'x' }
end

deep = str-repeat 50 "(" ~ "x" ~ str-repeat 50 ")"
small-steps = Grammar-Opts { ..default-opts, max-steps = 5 }

r1 = handle (do
    _ = grammar-trace-opts small-steps Paren-G "top" deep
    "unexpected-ok"
end) with do
    | raise :std/grammar-error _ -> "caught-builtin"
end

r2 = handle (do
    _ = trace-opts small-steps Paren-G "top" deep
    "unexpected-ok"
end) with do
    | raise :std/grammar-error _ -> "caught-std"
end

(r1, r2)
"#;
    let expected = Data::tuple(vec![
        Data::string("caught-builtin"),
        Data::string("caught-std"),
    ]);
    assert_eq!(eval_script(catch_code), expected);
    assert_eq!(
        Host::sandbox(500_000)
            .eval_str(catch_code)
            .expect("sandbox with plenty of outer steps must allow catching caller max-steps"),
        expected
    );

    // 2. Exhausting the outer `Host::sandbox` step budget on `grammar-trace-opts`
    //    still aborts fail-closed with uncatchable `Budget` even inside a broad
    //    condition handler.
    let fatal_code = r#"
use std.grammar.{ default-opts }

grammar Paren-G do
    rule top { '(' <top> ')' | 'x' }
end

deep = str-repeat 200 "(" ~ "x" ~ str-repeat 200 ")"
huge-opts = Grammar-Opts { ..default-opts, max-depth = 512, max-steps = 50000000 }

handle (do
    _ = grammar-trace-opts huge-opts Paren-G "top" deep
    "unexpected-ok"
end) with do
    | raise :std/grammar-error _ -> "wrongly-caught-grammar-error"
    | raise _ -> "wrongly-caught-any"
end
"#;
    let err = Host::sandbox(2_000)
        .eval_str(fatal_code)
        .expect_err("outer sandbox step budget exhaustion on grammar-trace-opts must be fatal");
    let msg = err.to_string();
    assert!(
        msg.contains("Budget") || msg.contains("step budget"),
        "expected uncatchable Budget error, got: {msg}"
    );
}
