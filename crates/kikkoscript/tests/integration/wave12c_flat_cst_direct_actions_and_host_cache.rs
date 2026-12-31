//! Wave 12C Phase 2A-2a integration tests:
//! 1. Direct `FlatCst` `actions` (`Builtin::GrammarReduceFlat`) exact parity with `Name.reduce.<rule>`
//!    and direct `FlatCst` host builtins (`grammar-parse*`, `grammar-parse-spans*`, `grammar-parse-result*`).
//! 2. Cross-module `actions Name for mod.Grammar` lowered via `Builtin::GrammarReduceFlat`.
//! 3. Algebraic effects (`handle` / `resume`, bare `Effect` actions, `Host::on_effect`),
//!    `defer`, `restart`, and `mut` captures inside `PromptKind::GrammarReduce` (including aborting effects).
//! 4. Strict `memory_budget` and `step_budget` enforcement across `flat_cst_to_adt`,
//!    `Builtin::GrammarReduceFlat`, and `Builtin::RegexCompile`.
//! 5. `Host` weak-keyed `CompiledGrammar` LRU cache: hits across `run_bytecode` / `call_fn` / `call_method`,
//!    automatic weak-key eviction on drop, sandbox budget isolation, and concurrent `Host::par_call`.
//! 6. Source-level rejection of `__grammar-reduce-flat` (`CompilerInternal`), valid `.kkb` v2 round-trip,
//!    and fail-closed validation on crafted untrusted `.kkb` v2 bytecode.

use std::sync::Arc;

use kikkoscript::{
    common::{
        bytecode::{decode_host_bytecode, encode_host_bytecode},
        opcode::Opcode,
        regex::RegexProgram,
        Builtin, Closure, Data, Module, RecordData, Source,
    },
    compile_module_with_prelude_cache, compile_module_with_prelude_checked,
    compile_with_prelude_checked, typecheck_with_prelude, Fiber, Host, HostBytecode, Lambda,
    ModuleCache,
};

fn eval_script(code: &str) -> Data {
    let (closure, _ty) = compile_with_prelude_checked(Source::source(code))
        .expect("script must compile and typecheck");
    Fiber::init(closure).eval().expect("script must evaluate")
}

fn eval_module(module: &Module) -> Data {
    let (closure, _ty) = compile_module_with_prelude_checked(module)
        .expect("module tree must compile and typecheck");
    Fiber::init(closure)
        .eval()
        .expect("module tree must evaluate")
}

fn mk_mod(name: &str, code: &str) -> Module {
    let fname = format!("{}.kk", name);
    Module::from_parts(Source::named(code, &fname), Vec::new()).with_name(name)
}

#[test]
fn flat_cst_direct_actions_parity_with_reduce_and_host_parse_builtins() {
    let code = r#"
grammar Calc do
    token ws       { <[\ \t]>* }
    token num      { <digit>+ }
    token op       { '+' | '-' }
    rule  pair     { $<lhs>=<num> <op> $<rhs>=<num> }
    rule  opt-pair { $<first>=<num> [ ',' $<second>=<num> ]? }
    rule  nums     { <num>+ % ',' }
    rule  tagged   { $<tag>=<alpha>+ ':' [ $<item>=<digit>+ ]+ % ',' }
    rule  factor   { <num> | '(' ~ ')' <expr> }
    rule  expr     { <factor>+ % '+' }
    proto token lit { <*> }
    multi token lit:sym<int> { <digit>+ }
    multi token lit:sym<kw>  { 'true' | 'false' }
    multi token lit:sym('->') { <sym> }
    rule  top-lit  { <lit> }
    rule  inspect  { <num> <op> <num> }
end

type Lit-Val =
    | L-Int Int
    | L-Bool Bool
    | L-Arrow

;; Helper taking an escaped `ctx` so conservative escape analysis enables `ctx.children`.
count-kids = ctx -> list-len ctx.children

;; Union-domain helper exercising Hybrid-B subtyping inside direct flat actions.
union-num :: (Int | String) -> Int
union-num = x -> if is-int x do x + 100 else str-len x end

effect Audit

actions Eval for Calc do
    num      = ctx -> unwrap-or 0 (parse-int ctx.text)
    pair     = ctx -> if ctx.op == "+" do ctx.lhs + ctx.rhs else ctx.lhs - ctx.rhs end
    opt-pair = ctx -> (ctx.first, ctx.second)
    nums     = ctx -> sum ctx.num
    tagged   = ctx -> (ctx.captures.tag, ctx.captures.item)
    factor   = ctx -> match ctx.num do
        | Some n -> n
        | None   -> unwrap-or 0 ctx.expr
    end
    expr     = ctx -> sum ctx.factor
    lit:sym<int>  = ctx -> L-Int (unwrap-or 0 (parse-int ctx.text))
    lit:sym<kw>   = ctx -> L-Bool (ctx.text == "true")
    lit:sym('->') = _ -> L-Arrow
    top-lit  = ctx -> ctx.lit
    inspect  = ctx -> (list-len ctx.children, count-kids ctx, ctx.rule, ctx.start, ctx.end)
end

;; Trait-constrained, union-domain, and pure-vs-effectful sibling isolation actions.
actions Extra for Calc do
    num  = ctx -> unwrap-or 0 (parse-int ctx.text)
    pair = ctx -> to-string ctx.lhs ~ ":" ~ to-string (union-num ctx.rhs)
    nums = ctx -> do
        Audit ctx.text
        sum ctx.num
    end
end

;; Pure function calling `Extra.parse.pair` proves pure sibling does not inherit `Audit`
;; from unrelated `Extra.parse.nums`.
run-pure-pair :: String -> Result[String, Parse-Error]
run-pure-pair = s -> Extra.parse.pair s

check-eq = (a, b) -> do
    assert-eq (unwrap a) (unwrap b)
    a
end

;; Exact parity between `Eval.parse.<rule>` (direct FlatCst) and `Eval.reduce.<rule>` (Parse-Node).
p-pair    = check-eq (Eval.parse.pair "18 + 24", Eval.reduce.pair (unwrap (grammar-parse-tree Calc "pair" "18 + 24")))
p-sub     = check-eq (Eval.parse.pair "50 - 8", Eval.reduce.pair (unwrap (grammar-parse-tree Calc "pair" "50 - 8")))
p-opt0    = check-eq (Eval.parse.opt-pair "7", Eval.reduce.opt-pair (unwrap (grammar-parse-tree Calc "opt-pair" "7")))
p-opt1    = check-eq (Eval.parse.opt-pair "7, 9", Eval.reduce.opt-pair (unwrap (grammar-parse-tree Calc "opt-pair" "7, 9")))
p-nums    = check-eq (Eval.parse.nums "1, 2, 3, 4", Eval.reduce.nums (unwrap (grammar-parse-tree Calc "nums" "1, 2, 3, 4")))
p-tagged  = check-eq (Eval.parse.tagged "ids:10,20,30", Eval.reduce.tagged (unwrap (grammar-parse-tree Calc "tagged" "ids:10,20,30")))
p-expr    = check-eq (Eval.parse.expr "1 + (2 + (3 + 4)) + 5", Eval.reduce.expr (unwrap (grammar-parse-tree Calc "expr" "1 + (2 + (3 + 4)) + 5")))
p-lit-i   = check-eq (Eval.parse.top-lit "42", Eval.reduce.top-lit (unwrap (grammar-parse-tree Calc "top-lit" "42")))
p-lit-b   = check-eq (Eval.parse.top-lit "true", Eval.reduce.top-lit (unwrap (grammar-parse-tree Calc "top-lit" "true")))
p-lit-a   = check-eq (Eval.parse.top-lit "->", Eval.reduce.top-lit (unwrap (grammar-parse-tree Calc "top-lit" "->")))
p-inspect = check-eq (Eval.parse.inspect "3 + 4", Eval.reduce.inspect (unwrap (grammar-parse-tree Calc "inspect" "3 + 4")))
p-extra   = check-eq (run-pure-pair "7 + 5", Extra.reduce.pair (unwrap (grammar-parse-tree Calc "pair" "7 + 5")))

;; Parse error parity between `Eval.parse.pair` and `grammar-parse-result`.
err-direct = Eval.parse.pair "not-a-number"
err-result = grammar-parse-result Calc "pair" "not-a-number"
err-match = match (err-direct, err-result) do
    | (Err e1, Err e2) -> e1.rule == e2.rule and e1.offset == e2.offset and e1.line == e2.line and e1.col == e2.col and e1.kind == e2.kind
    | _ -> false
end

;; Host parse builtins (`grammar-parse`, `grammar-parse-spans`, `grammar-parse-opts`,
;; `grammar-parse-spans-opts`, `grammar-trace`) all execute via the direct `FlatCst` fast path.
g-opts     = Grammar-Opts { max-depth = 64, max-steps = 100000, max-bytes = 1048576 }
sum-rec    = unwrap (grammar-parse Calc "pair" "10 + 20")
tree-n     = unwrap (grammar-parse-tree Calc "pair" "10 + 20")
spans-n    = unwrap (grammar-parse-spans Calc "pair" "10 + 20")
opts-tree  = unwrap (grammar-parse-opts g-opts Calc "pair" "10 + 20")
spans-opts = unwrap (grammar-parse-spans-opts g-opts Calc "pair" "10 + 20")
traced     = grammar-trace Calc "pair" "10 + 20"

(
    p-pair,
    p-sub,
    p-opt0,
    p-opt1,
    p-nums,
    p-tagged,
    p-expr,
    p-lit-i,
    p-lit-b,
    p-lit-a,
    p-inspect,
    p-extra,
    err-match,
    sum-rec.text == "10 + 20" and sum-rec.rule == "pair",
    spans-n == spans-opts,
    tree-n == opts-tree,
    list-len traced.1 > 0,
)
"#;
    let out = eval_script(code);
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::label("Ok", Data::Integer(42)),
            Data::label("Ok", Data::Integer(42)),
            Data::label(
                "Ok",
                Data::tuple(vec![Data::Integer(7), Data::label("None", Data::Unit)]),
            ),
            Data::label(
                "Ok",
                Data::tuple(vec![
                    Data::Integer(7),
                    Data::label("Some", Data::Integer(9)),
                ]),
            ),
            Data::label("Ok", Data::Integer(10)),
            Data::label(
                "Ok",
                Data::tuple(vec![
                    Data::string("ids"),
                    Data::list(vec![
                        Data::string("10"),
                        Data::string("20"),
                        Data::string("30"),
                    ]),
                ]),
            ),
            Data::label("Ok", Data::Integer(15)),
            Data::label("Ok", Data::label("L-Int", Data::Integer(42))),
            Data::label("Ok", Data::label("L-Bool", Data::Boolean(true))),
            Data::label("Ok", Data::label("L-Arrow", Data::Unit)),
            Data::label(
                "Ok",
                Data::tuple(vec![
                    Data::Integer(3),
                    Data::Integer(3),
                    Data::string("inspect"),
                    Data::Integer(0),
                    Data::Integer(5),
                ]),
            ),
            Data::label("Ok", Data::string("7:105")),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );
}

#[test]
fn cross_module_actions_run_via_flat_cst_reduce_and_module_cache() {
    let calc = mk_mod(
        "calc",
        r#"
@pub { Calc }

grammar Calc do
    token ws  { <[\ \t]>* }
    token num { <digit>+ }
    proto token lit { <*> }
    multi token lit:sym<int> { <digit>+ }
    multi token lit:sym<neg> { '-' <digit>+ }
    rule  sum { <lit>+ % '+' }
end
"#,
    );

    let root = Module::from_parts(
        Source::named(
            r#"
use calc

actions Eval for calc.Calc do
    lit:sym<int> = ctx -> unwrap-or 0 (parse-int ctx.text)
    lit:sym<neg> = ctx -> unwrap-or 0 (parse-int ctx.text)
    sum          = ctx -> (sum ctx.lit, list-len ctx.children)
end

direct  = Eval.parse.sum "10 + -3 + 35"
reduced = Eval.reduce.sum (unwrap (grammar-parse-tree calc.Calc "sum" "10 + -3 + 35"))
assert-eq (unwrap direct) (unwrap reduced)
direct
"#,
            "main.kk",
        ),
        vec![calc],
    );

    let expected = Data::label(
        "Ok",
        Data::tuple(vec![Data::Integer(42), Data::Integer(3)]),
    );
    assert_eq!(eval_module(&root), expected);

    // Verify separate compilation via `ModuleCache` hits also compiles and runs cleanly.
    let mut cache = ModuleCache::new();
    let (cl1, _) = compile_module_with_prelude_cache(&root, &mut cache)
        .expect("cold ModuleCache compile must succeed");
    assert_eq!(Fiber::init(cl1).eval().expect("cold eval"), expected);
    let (cl2, _) = compile_module_with_prelude_cache(&root, &mut cache)
        .expect("warm ModuleCache compile must succeed");
    assert_eq!(Fiber::init(cl2).eval().expect("warm eval"), expected);
}

#[test]
fn effects_defer_restart_and_mut_inside_flat_cst_actions() {
    // 1. In-language `handle`/`resume`, bare `Effect` action RHS, `mut` capture trace parity,
    //    `defer` LIFO on normal return, aborting effect unwinding `PromptKind::GrammarReduce`,
    //    and `restart` recovery inside and across `PromptKind::GrammarReduce`.
    let code = r#"
grammar Tree do
    token ws   { <[\ \t]>* }
    token atom { <alpha>+ }
    rule  pair { $<left>=<atom> '+' $<right>=<atom> }
end

effect Transform
effect Step-Log
effect Abort-Now

;; 1a. Post-order `mut` mutation and `defer` LIFO execution match `reduce` identically.
run-mut-and-defer = use-direct -> do
    mut trace = []
    actions A for Tree do
        atom = ctx -> do
            defer do
                trace := trace ++ ["defer:" ~ ctx.text]
            end
            trace := trace ++ ["enter:" ~ ctx.text]
            ctx.text
        end
        pair = ctx -> do
            defer do
                trace := trace ++ ["defer:pair"]
            end
            trace := trace ++ ["enter:pair"]
            ctx.left ~ "|" ~ ctx.right
        end
    end
    res = if use-direct do
        unwrap (A.parse.pair "foo + bar")
    else
        unwrap (A.reduce.pair (unwrap (grammar-parse-tree Tree "pair" "foo + bar")))
    end
    (res, trace)
end

direct-trace = run-mut-and-defer true
reduce-trace = run-mut-and-defer false
assert-eq direct-trace reduce-trace

;; 1b. Algebraic effect `handle` + `resume` across child and parent nodes.
actions Eff-Act for Tree do
    atom = ctx -> do
        Step-Log ctx.text
        Transform ctx.text
    end
    pair = ctx -> ctx.left ~ ":" ~ ctx.right
end

mut eff-log = []
handled-res = handle (Eff-Act.parse.pair "ab + cd") with k do
    | Step-Log s -> do
        eff-log := eff-log ++ [s]
        k.resume ()
    end
    | Transform s -> k.resume (s ~ "*")
end

;; 1c. Bare `Effect` value directly as an action RHS (`atom = Direct-Atom`).
effect Direct-Atom

actions Bare-Eff for Tree do
    atom = Direct-Atom
    pair = ctx -> ctx.left ~ "/" ~ ctx.right
end

bare-res = handle (Bare-Eff.parse.pair "x + y") with k do
    | Direct-Atom ctx -> k.resume ("[" ~ ctx.text ~ "]")
end

;; 1d. Aborting effect inside an action unwinds `PromptKind::GrammarReduce` cleanly
;;     and executes pending `defer` cleanups in exact LIFO order.
mut abort-cleanups = []
actions Abort-Act for Tree do
    atom = ctx -> do
        defer do
            abort-cleanups := abort-cleanups ++ ["d1:" ~ ctx.text]
        end
        defer do
            abort-cleanups := abort-cleanups ++ ["d2:" ~ ctx.text]
        end
        if ctx.text == "boom" do
            Abort-Now "stopped"
        else
            ()
        end
        ctx.text
    end
    pair = ctx -> ctx.left ~ "+" ~ ctx.right
end

abort-res = handle (match (Abort-Act.parse.pair "ok + boom") do | Ok s -> s | Err _ -> "err" end) with _k do
    | Abort-Now msg -> "aborted:" ~ msg
end

;; 1e. `restart` unwinding past `PromptKind::GrammarReduce` executes action `defer`s LIFO.
mut restart-cleanups = []
actions Restart-Act for Tree do
    atom = ctx -> do
        defer do
            restart-cleanups := restart-cleanups ++ ["r-defer:" ~ ctx.text]
        end
        if ctx.text == "bad" do
            raise :bad-atom "bad"
        else
            ctx.text
        end
    end
    pair = ctx -> ctx.left ~ "+" ~ ctx.right
end

restart-res = handle (restart (match (Restart-Act.parse.pair "good + bad") do | Ok s -> s | Err _ -> "err" end) with do
    | :fallback v -> "recovered:" ~ (if is-string v do v else "" end)
end) with k do
    | raise :bad-atom _ -> k.restart :fallback "safe"
end

(
    direct-trace,
    handled-res,
    eff-log,
    bare-res,
    abort-res,
    abort-cleanups,
    restart-res,
    restart-cleanups,
)
"#;

    let out = eval_script(code);
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::tuple(vec![
                Data::string("foo|bar"),
                // `pair` exposes `atom` (Many: foo, bar), `left` (One: foo), and `right` (One: bar),
                // and `assert-eq direct-trace reduce-trace` verifies exact parity with `Name.reduce`.
                Data::list(vec![
                    Data::string("enter:foo"),
                    Data::string("defer:foo"),
                    Data::string("enter:bar"),
                    Data::string("defer:bar"),
                    Data::string("enter:foo"),
                    Data::string("defer:foo"),
                    Data::string("enter:bar"),
                    Data::string("defer:bar"),
                    Data::string("enter:pair"),
                    Data::string("defer:pair"),
                ]),
            ]),
            Data::label("Ok", Data::string("ab*:cd*")),
            Data::list(vec![
                Data::string("ab"),
                Data::string("cd"),
                Data::string("ab"),
                Data::string("cd"),
            ]),
            Data::label("Ok", Data::string("[x]/[y]")),
            Data::string("aborted:stopped"),
            Data::list(vec![
                Data::string("d2:ok"),
                Data::string("d1:ok"),
                Data::string("d2:boom"),
                Data::string("d1:boom"),
            ]),
            Data::string("recovered:safe"),
            Data::list(vec![
                Data::string("r-defer:good"),
                Data::string("r-defer:bad"),
            ]),
        ])
    );

    // 2. Host `on_effect` handling effects yielded from inside `PromptKind::GrammarReduce`.
    #[derive(kikkoscript::Effect, Debug, Clone, PartialEq)]
    #[effect(name = "Host-Lookup")]
    struct HostLookup {
        key: String,
    }

    let mut seen_keys: Vec<String> = Vec::new();
    let host_script = r#"
effect Host-Lookup

record Lookup-Req = {
    key :: String,
}

grammar Sum-Keys do
    token ws  { <[\ \t]>* }
    token key { <alpha>+ }
    rule  sum { <key>+ % '+' }
end

actions Eval for Sum-Keys do
    key = ctx -> Host-Lookup (Lookup-Req { key = ctx.text })
    sum = ctx -> sum ctx.key
end

match Eval.parse.sum "alpha + beta + gamma" do
    | Ok n  -> n
    | Err _ -> -1
end
"#;

    let total: i64 = Host::new()
        .on_effect::<HostLookup, i64, _>(|req| {
            let val = match req.key.as_str() {
                "alpha" => 10,
                "beta" => 20,
                "gamma" => 12,
                _ => 0,
            };
            seen_keys.push(req.key);
            Ok(val)
        })
        .eval_str_as(host_script)
        .expect("Host::on_effect must resume actions inside GrammarReduceFlat");
    assert_eq!(total, 42);
    assert_eq!(seen_keys, vec!["alpha", "beta", "gamma"]);
}

#[test]
fn budget_enforcement_flat_cst_grammar_reduce_and_regex_compile() {
    // 1. Tight memory budget fails closed on `grammar-parse-tree` (`flat_cst_to_adt`).
    let tree_src = r#"
grammar Items do
    token item { <alpha>+ }
    rule  all  { <item>+ % ',' }
end
payload = str-repeat 600 "abcdef," ~ "abcdef"
grammar-parse-tree Items "all" payload
"#;
    let err_tree = Host::new()
        .with_memory_budget(48 * 1024)
        .eval_str(tree_src)
        .expect_err("large Parse-Node tree must exceed tight 48 KiB memory budget");
    assert!(
        err_tree.to_string().contains("Resource")
            || err_tree.to_string().contains("memory budget")
            || err_tree.to_string().contains("Memory budget"),
        "expected Resource budget error, got: {}",
        err_tree
    );

    // 2. Tight memory budget fails closed on `Name.parse.<rule>` (`GrammarReduceFlat`).
    let actions_mem_src = r#"
grammar Items do
    token item { <alpha>+ }
    rule  all  { <item>+ % ',' }
end
actions A for Items do
    item = ctx -> ctx.text
    all  = ctx -> ctx.item
end
payload = str-repeat 1200 "abcdefghij," ~ "abcdefghij"
A.parse.all payload
"#;
    let err_act_mem = Host::new()
        .with_memory_budget(48 * 1024)
        .eval_str(actions_mem_src)
        .expect_err("large flat action reduction must exceed tight 48 KiB memory budget");
    assert!(
        err_act_mem.to_string().contains("Resource")
            || err_act_mem.to_string().contains("memory budget")
            || err_act_mem.to_string().contains("Memory budget"),
        "expected Resource budget error, got: {}",
        err_act_mem
    );

    // 3. Tight step budget fails closed on `Name.parse.<rule>` (`GrammarReduceFlat`).
    let actions_step_src = r#"
grammar Items do
    token item { <digit>+ }
    rule  all  { <item>+ % ',' }
end
actions A for Items do
    item = ctx -> unwrap-or 0 (parse-int ctx.text)
    all  = ctx -> sum ctx.item
end
payload = str-repeat 400 "1," ~ "1"
A.parse.all payload
"#;
    let err_step = Host::sandbox(2_000)
        .eval_str(actions_step_src)
        .expect_err("large flat action reduction must hit strict 2000-step budget");
    assert!(
        err_step.to_string().contains("Budget") || err_step.to_string().contains("step budget"),
        "expected step Budget error, got: {}",
        err_step
    );

    // 4. `Builtin::RegexCompile` tight memory budget accounting remains intact.
    let regex_compile_src = r#"
pat = str-repeat 250 "alpha_beta_gamma_delta|" ~ "end_tok"
regex-compile pat
"#;
    let err_rx = Host::new()
        .with_memory_budget(24 * 1024)
        .eval_str(regex_compile_src)
        .expect_err("regex-compile of large alternation must fail closed under tight memory budget");
    assert!(
        err_rx.to_string().contains("Resource")
            || err_rx.to_string().contains("memory budget")
            || err_rx.to_string().contains("Memory budget"),
        "expected Resource budget error for regex-compile, got: {}",
        err_rx
    );
}

#[test]
fn host_weak_keyed_grammar_cache_hits_eviction_sandbox_and_par_call() {
    // 1. Repeated `Host::call_fn` and `Host::call_method` reuse the cached `CompiledGrammar`
    //    on `Host`, and dropping the grammar value evicts it automatically via weak key.
    let mut host = Host::new();
    assert_eq!(host.grammar_cache_len(), 0);
    assert_eq!(host.grammar_cache_bytes(), 0);

    let bundle_src = r#"
grammar Calc do
    token ws  { <[\ \t]>* }
    token num { <digit>+ }
    rule  sum { <num>+ % '+' }
end

actions Eval for Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    sum = ctx -> sum ctx.num
end

record Parser-Bundle = {
    parse-fn :: String -> Int,
}

Parser-Bundle {
    parse-fn = s -> match Eval.parse.sum s do | Ok n -> n | Err _ -> -1 end,
}
"#;
    let bundle = host.eval_str(bundle_src).expect("eval grammar bundle");
    // Grammar has not been compiled into the parse cache until first parse invocation.
    assert_eq!(host.grammar_cache_len(), 0);

    let parse_fn = match &bundle {
        Data::Record(rec) => rec.get("parse-fn").expect("parse-fn field").clone(),
        other => panic!("expected record, found {:?}", other),
    };

    let r1: i64 = host
        .call_fn_as(&parse_fn, String::from("10 + 20 + 12"))
        .expect("call_fn #1");
    assert_eq!(r1, 42);
    assert_eq!(host.grammar_cache_len(), 1);
    let cached_bytes = host.grammar_cache_bytes();
    assert!(cached_bytes > 0);

    let r2: i64 = host
        .call_fn_as(&parse_fn, String::from("1 + 2 + 3 + 4"))
        .expect("call_fn #2");
    assert_eq!(r2, 10);
    assert_eq!(host.grammar_cache_len(), 1);
    assert_eq!(host.grammar_cache_bytes(), cached_bytes);

    let r3: i64 = host
        .call_method_as(&bundle, "parse-fn", String::from("100 + 23"))
        .expect("call_method");
    assert_eq!(r3, 123);
    assert_eq!(host.grammar_cache_len(), 1);

    // 2. Concurrent `Host::par_call` workers share the Host grammar cache safely.
    let mut par_host = Host::new().with_par().with_max_parallel_threads(4);
    let par_fn = par_host
        .eval_str(
            r#"
grammar Pair do
    token ws  { <[\ \t]>* }
    token num { <digit>+ }
    rule  add { $<a>=<num> '+' $<b>=<num> }
end
actions Eval for Pair do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    add = ctx -> ctx.a + ctx.b
end
s -> match Eval.parse.add s do | Ok n -> n | Err _ -> -1 end
"#,
        )
        .expect("compile par parser closure");

    let inputs: Vec<String> = (1..=24).map(|i| format!("{} + {}", i, i * 10)).collect();
    let expected_par: Vec<i64> = (1..=24).map(|i| i + i * 10).collect();
    let actual_par: Vec<i64> = par_host
        .par_call_with_threads(&par_fn, inputs, 4)
        .expect("par_call across 4 threads must succeed");
    assert_eq!(actual_par, expected_par);
    assert_eq!(
        par_host.grammar_cache_len(),
        1,
        "par_call workers must deduplicate and share the single CompiledGrammar entry"
    );

    // Dropping `par_fn` drops the last strong reference to the grammar RecordData,
    // causing weak-keyed automatic eviction on `par_host`.
    drop(par_fn);
    assert_eq!(
        par_host.grammar_cache_len(),
        0,
        "weak-keyed cache entry must be evicted once grammar value drops"
    );
    assert_eq!(par_host.grammar_cache_bytes(), 0);

    // Dropping `parse_fn` and `bundle` also evicts the entry from `host`.
    drop(parse_fn);
    drop(bundle);
    assert_eq!(host.grammar_cache_len(), 0);
    assert_eq!(host.grammar_cache_bytes(), 0);

    // 3. Repeated `Host::run_bytecode` with a shared injected grammar global (`with_value`)
    //    hits the same cached `CompiledGrammar` entry across invocations.
    let shared_grammar = Host::new()
        .eval_str(
            r#"
grammar Shared-G do
    token num { <digit>+ }
end
Shared-G
"#,
        )
        .expect("build shared grammar");
    let mut bc_host = Host::new()
        .with_typecheck(false)
        .with_value("Shared-G", shared_grammar.clone());
    let bc = bc_host
        .compile_bytecode(Source::source(
            r#"
match grammar-parse-result Shared-G "num" "98765" do
    | Ok (Parse-Node n) -> n.text
    | Err _ -> ""
end
"#,
        ))
        .expect("compile bytecode referencing injected grammar");
    assert_eq!(bc_host.grammar_cache_len(), 0);
    let out1 = bc_host.run_bytecode(bc.clone()).expect("run_bytecode #1");
    assert_eq!(out1, Data::string("98765"));
    assert_eq!(bc_host.grammar_cache_len(), 1);
    let bc_bytes = bc_host.grammar_cache_bytes();
    assert!(bc_bytes > 0);
    let out2 = bc_host.run_bytecode(bc).expect("run_bytecode #2");
    assert_eq!(out2, Data::string("98765"));
    assert_eq!(bc_host.grammar_cache_len(), 1);
    assert_eq!(bc_host.grammar_cache_bytes(), bc_bytes);

    // 4. Sandbox budget isolation: a sandboxed fiber whose compiled grammar exceeds
    //    `remaining_memory_budget / 2` skips inserting into the shared Host cache.
    //    Build a moderately sized grammar (40 distinct rules) so `compiled_bytes` is
    //    well above half of the remaining memory budget after boot, while still fitting
    //    inside the fiber budget.
    let mut many_rules_src = String::from("grammar Big-G do\n    flags #{:a}\n");
    for i in 0..48 {
        many_rules_src.push_str(&format!(
            "    token r{} {{ 'tok_{}_' <digit>+ | 'alt_{}_' <alpha>+ }}\n",
            i, i, i
        ));
    }
    many_rules_src.push_str("end\nBig-G\n");
    let big_grammar = Host::new()
        .eval_str(&many_rules_src)
        .expect("build 48-rule grammar");

    // First measure exact compiled size on an unconstrained Host.
    let mut measure_host = Host::new()
        .with_typecheck(false)
        .with_value("Big-G", big_grammar.clone());
    let parse_big_bc = measure_host
        .compile_bytecode(Source::source(
            r#"
match grammar-parse-result Big-G "r0" "tok_0_42" do
    | Ok (Parse-Node n) -> n.text
    | Err _ -> ""
end
"#,
        ))
        .expect("compile big grammar parse bytecode");
    assert_eq!(
        measure_host
            .run_bytecode(parse_big_bc.clone())
            .expect("unconstrained parse"),
        Data::string("tok_0_42")
    );
    let big_bytes = measure_host.grammar_cache_bytes();
    assert!(big_bytes > 2048, "expected substantial compiled grammar bytes");

    // Set a memory budget slightly above `big_bytes` + boot overhead but strictly less than
    // `2 * big_bytes` after boot, so `entry_bytes > remaining_memory_budget / 2` triggers
    // the sandbox security guard and leaves `HostGrammarCache` untouched.
    let tight_budget = big_bytes + big_bytes / 2 + 12_000;
    let mut sandboxed_host = Host::new()
        .with_typecheck(false)
        .with_memory_budget(tight_budget)
        .with_value("Big-G", big_grammar);
    let res = sandboxed_host.run_bytecode(parse_big_bc);
    if let Ok(v) = res {
        assert_eq!(v, Data::string("tok_0_42"));
    }
    assert_eq!(
        sandboxed_host.grammar_cache_len(),
        0,
        "sandboxed fiber with tight budget must not insert oversized grammar into shared Host cache"
    );
}

#[test]
fn untrusted_grammar_reduce_flat_source_rejection_and_kkb_v2_roundtrip() {
    // 1. Source-level rejection: user source cannot name or invoke `__grammar-reduce-flat`.
    let err_bare = typecheck_with_prelude(Source::source("__grammar-reduce-flat\n"))
        .expect_err("bare compiler-internal __grammar-reduce-flat must be rejected");
    assert!(!err_bare.to_string().is_empty());

    let err_call = typecheck_with_prelude(Source::source(
        r#"
grammar G do
    token n { <digit>+ }
end
__grammar-reduce-flat G "n" {} [] "123"
"#,
    ))
    .expect_err("direct user call to __grammar-reduce-flat must be rejected");
    assert!(!err_call.to_string().is_empty());

    // 2. Valid `.kkb` v2 round-trip for an `actions` block lowered to `Builtin::GrammarReduceFlat`.
    let src = r#"
grammar Mini do
    token ws  { <[\ \t]>* }
    token num { <digit>+ }
    rule  add { $<lhs>=<num> '+' $<rhs>=<num> }
end

actions Eval for Mini do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    add = ctx -> ctx.lhs + ctx.rhs
end

match Eval.parse.add "17 + 25" do
    | Ok n  -> n
    | Err _ -> -1
end
"#;
    let mut host = Host::new();
    let compiled = host
        .compile_bytecode(Source::source(src))
        .expect("compile actions to HostBytecode");
    let kkb_bytes = compiled.to_bytes().expect("encode .kkb v2");
    let decoded_bc =
        HostBytecode::from_bytes_untrusted(&kkb_bytes).expect("decode untrusted .kkb v2");
    let val = host
        .run_bytecode(decoded_bc)
        .expect("run round-tripped .kkb v2");
    assert_eq!(val, Data::Integer(42));

    // 3. Crafted untrusted `.kkb` v2 bytecode invoking `Builtin::GrammarReduceFlat` directly
    //    with malformed arguments must fail closed cleanly with structured Trace errors and zero panics.
    let rx_num = Arc::new(RegexProgram::compile_with_inline_adverbs("\\d+").expect("rx"));
    let valid_grammar = Data::Record(Arc::new(RecordData::from_sorted_small(vec![(
        String::from("num"),
        Data::Regex(Arc::clone(&rx_num)),
    )])));
    let bad_grammar_non_regex = Data::Record(Arc::new(RecordData::from_sorted_small(vec![(
        String::from("num"),
        Data::Integer(7),
    )])));
    let empty_rec = Data::Record(Arc::new(RecordData::from_sorted_small(Vec::new())));
    let valid_plan_entry = |rname: &str,
                            kind: i64,
                            caps: Vec<Data>,
                            subs: Vec<Data>|
     -> Data {
        Data::tuple(vec![
            Data::string(rname),
            Data::Integer(kind),
            Data::Boolean(false),
            Data::list(Vec::new()),
            Data::list(caps),
            Data::list(subs),
        ])
    };

    let run_crafted = |args: [Data; 5]| -> Result<Data, String> {
        let mut lam = Lambda::empty();
        lam.constants
            .push(Data::Builtin(Builtin::GrammarReduceFlat));
        for a in args {
            lam.constants.push(a);
        }
        for idx in 0..6u16 {
            lam.emit(Opcode::Con);
            lam.emit_u16(idx);
        }
        lam.emit(Opcode::CallN);
        lam.emit_u8(5);
        lam.verify_detailed()
            .expect("crafted lambda must pass structural verifier");
        let bytes = encode_host_bytecode(&Arc::new(lam), &[]).expect("encode crafted .kkb v2");
        let (decoded_lam, _) = decode_host_bytecode(&bytes).expect("decode crafted .kkb v2");
        let mut fiber = Fiber::init(Closure::wrap(decoded_lam));
        fiber.eval().map_err(|t| t.to_string())
    };

    let malformed_cases: Vec<(&str, [Data; 5])> = vec![
        (
            "non-record grammar",
            [
                Data::Integer(1),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(Vec::new()),
                Data::string("42"),
            ],
        ),
        (
            "non-regex rule inside grammar",
            [
                bad_grammar_non_regex,
                Data::string("num"),
                empty_rec.clone(),
                Data::list(Vec::new()),
                Data::string("42"),
            ],
        ),
        (
            "non-string start rule",
            [
                valid_grammar.clone(),
                Data::Integer(0),
                empty_rec.clone(),
                Data::list(Vec::new()),
                Data::string("42"),
            ],
        ),
        (
            "non-record reducers",
            [
                valid_grammar.clone(),
                Data::string("num"),
                Data::Integer(99),
                Data::list(Vec::new()),
                Data::string("42"),
            ],
        ),
        (
            "non-list schema plan",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::Integer(99),
                Data::string("42"),
            ],
        ),
        (
            "non-string input",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(Vec::new()),
                Data::Integer(99),
            ],
        ),
        (
            "wrong tuple arity in plan",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(vec![Data::tuple(vec![Data::string("num")])]),
                Data::string("42"),
            ],
        ),
        (
            "invalid kind tag in plan",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(vec![valid_plan_entry("num", 99, Vec::new(), Vec::new())]),
                Data::string("42"),
            ],
        ),
        (
            "duplicate rule name in plan",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(vec![
                    valid_plan_entry("num", 0, Vec::new(), Vec::new()),
                    valid_plan_entry("num", 0, Vec::new(), Vec::new()),
                ]),
                Data::string("42"),
            ],
        ),
        (
            "duplicate capture name in plan",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(vec![valid_plan_entry(
                    "num",
                    2,
                    vec![
                        Data::tuple(vec![Data::string("c"), Data::Integer(0)]),
                        Data::tuple(vec![Data::string("c"), Data::Integer(0)]),
                    ],
                    Vec::new(),
                )]),
                Data::string("42"),
            ],
        ),
        (
            "invalid capture cardinality tag in plan",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(vec![valid_plan_entry(
                    "num",
                    2,
                    vec![Data::tuple(vec![Data::string("c"), Data::Integer(7)])],
                    Vec::new(),
                )]),
                Data::string("42"),
            ],
        ),
        (
            "reserved ctx field collision in subrule plan",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(vec![valid_plan_entry(
                    "num",
                    2,
                    Vec::new(),
                    vec![Data::tuple(vec![
                        Data::string("text"),
                        Data::string("num"),
                        Data::Integer(0),
                    ])],
                )]),
                Data::string("42"),
            ],
        ),
        (
            "duplicate subrule field in plan",
            [
                valid_grammar.clone(),
                Data::string("num"),
                empty_rec.clone(),
                Data::list(vec![valid_plan_entry(
                    "num",
                    2,
                    Vec::new(),
                    vec![
                        Data::tuple(vec![
                            Data::string("a"),
                            Data::string("num"),
                            Data::Integer(0),
                        ]),
                        Data::tuple(vec![
                            Data::string("a"),
                            Data::string("num"),
                            Data::Integer(0),
                        ]),
                    ],
                )]),
                Data::string("42"),
            ],
        ),
        (
            "missing reducer closure for reached UserAction rule",
            [
                valid_grammar,
                Data::string("num"),
                empty_rec,
                Data::list(vec![valid_plan_entry("num", 2, Vec::new(), Vec::new())]),
                Data::string("42"),
            ],
        ),
    ];

    for (label, args) in malformed_cases {
        let err = run_crafted(args)
            .expect_err(&format!("crafted case `{}` must fail closed", label));
        assert!(
            err.contains("Type") || err.contains("Grammar") || err.contains("Bytecode"),
            "crafted case `{}` returned unexpected error: {}",
            label,
            err
        );
    }
}

#[test]
fn must_fix_1_oversized_actions_type_soundness_and_proto_order_independence() {
    // 1. Oversized `actions` exceeding `INLINE_PLAN_ENTRY_BUDGET` (4096):
    //    A 95-rule chain `r0 -> r1 -> ... -> r94` has 95*96/2 = 4560 plan refs (> 4096),
    //    triggering the safe `__grammar-typed-parse` fallback so static typing stays
    //    100% sound (never forging polymorphic `Result[a, Parse-Error]`).
    let mut big_prefix = String::from("grammar Big-Chain do\n");
    for i in 0..94 {
        big_prefix.push_str(&format!("    rule r{} {{ <r{}> }}\n", i, i + 1));
    }
    big_prefix.push_str("    token r94 { <digit>+ }\nend\n\nactions Big-Act for Big-Chain do\n");
    for i in 0..94 {
        big_prefix.push_str(&format!("    r{} = ctx -> ctx.r{} + 1\n", i, i + 1));
    }
    big_prefix.push_str("    r94 = ctx -> unwrap-or 0 (parse-int ctx.text)\nend\n");

    let valid_big = format!(
        "{}\ndirect  = Big-Act.parse.r0 \"10\"\nreduced = Big-Act.reduce.r0 (unwrap (grammar-parse-tree Big-Chain \"r0\" \"10\"))\nassert-eq (unwrap direct) (unwrap reduced)\ndirect\n",
        big_prefix
    );
    assert_eq!(eval_script(&valid_big), Data::label("Ok", Data::Integer(104)));

    // Attempting to unify `Big-Act.parse.r0 "10"` with `Result[String, Parse-Error]`
    // must fail typechecking (proving it is concretely `Result[Int, Parse-Error]`,
    // never polymorphic `Result[a, Parse-Error]`).
    let forged_big = format!(
        "{}\nbad :: Result[String, Parse-Error]\nbad = Big-Act.parse.r0 \"10\"\nbad\n",
        big_prefix
    );
    let err = typecheck_with_prelude(Source::source(&forged_big))
        .expect_err("oversized actions must never forge polymorphic Result[a, Parse-Error]");
    assert!(
        err.to_string().contains("Int") || err.to_string().contains("String") || err.to_string().contains("mismatch"),
        "expected Int/String type mismatch, got: {}",
        err
    );

    // 2. Proto variants mixing `Int` and `Int | String` in either declaration order
    //    must typecheck identically (zero order sensitivity).
    let proto_union_ab = r#"
grammar Proto-G do
    proto token lit { <*> }
    multi token lit:sym<a> { <digit>+ }
    multi token lit:sym<b> { <alpha>+ }
end

as-union :: String -> Int | String
as-union = s -> s

actions A-AB for Proto-G do
    lit:sym<a> = ctx -> unwrap-or 0 (parse-int ctx.text)
    lit:sym<b> = ctx -> as-union ctx.text
end

A-AB.parse.lit "42"
"#;
    let proto_union_ba = r#"
grammar Proto-G do
    proto token lit { <*> }
    multi token lit:sym<a> { <digit>+ }
    multi token lit:sym<b> { <alpha>+ }
end

as-union :: String -> Int | String
as-union = s -> s

actions A-BA for Proto-G do
    lit:sym<a> = ctx -> as-union ctx.text
    lit:sym<b> = ctx -> unwrap-or 0 (parse-int ctx.text)
end

A-BA.parse.lit "42"
"#;
    let tc_ab = typecheck_with_prelude(Source::source(proto_union_ab));
    let tc_ba = typecheck_with_prelude(Source::source(proto_union_ba));
    assert_eq!(
        tc_ab.is_ok(),
        tc_ba.is_ok(),
        "proto variants returning Int and Int | String must typecheck identically in both orders"
    );

    // 3. Proto variants mixing pure `Int -> Int` and effectful `Int -> Int can Log`
    //    must succeed and produce identical types and values in either declaration order.
    let proto_eff_ab = r#"
effect Log

grammar Eff-Proto do
    proto token fn-lit { <*> }
    multi token fn-lit:sym<a> { 'a' }
    multi token fn-lit:sym<b> { 'b' }
end

actions E-AB for Eff-Proto do
    fn-lit:sym<a> = _ -> (x -> x + 1)
    fn-lit:sym<b> = ctx -> (x -> do
        Log ctx.text
        x + 2
    end)
end

handle (do
    fa = unwrap (E-AB.parse.fn-lit "a")
    fb = unwrap (E-AB.parse.fn-lit "b")
    (fa 10, fb 10)
end) with k do
    | Log _ -> k.resume ()
end
"#;
    let proto_eff_ba = r#"
effect Log

grammar Eff-Proto do
    proto token fn-lit { <*> }
    multi token fn-lit:sym<a> { 'a' }
    multi token fn-lit:sym<b> { 'b' }
end

actions E-BA for Eff-Proto do
    fn-lit:sym<a> = ctx -> (x -> do
        Log ctx.text
        x + 2
    end)
    fn-lit:sym<b> = _ -> (x -> x + 1)
end

handle (do
    fa = unwrap (E-BA.parse.fn-lit "a")
    fb = unwrap (E-BA.parse.fn-lit "b")
    (fa 10, fb 10)
end) with k do
    | Log _ -> k.resume ()
end
"#;
    assert_eq!(
        eval_script(proto_eff_ab),
        Data::tuple(vec![Data::Integer(11), Data::Integer(12)])
    );
    assert_eq!(
        eval_script(proto_eff_ba),
        Data::tuple(vec![Data::Integer(12), Data::Integer(11)])
    );
}

#[test]
fn must_fix_2_over_applied_grammar_reduce_flat_effects_decliner_and_defer_safety() {
    use std::sync::atomic::{AtomicBool, Ordering};

    // 1. Over-applied `GrammarReduceFlat` (`CallN 6`) with bare `Data::Effect` reducer
    //    under in-language `handle` + `defer`, verifying zero panics, exact continuation
    //    capture of `[OverApply, GrammarReduce]`, `OverApply` applying `99` to `Ok(())`,
    //    and intact LIFO `defer` cleanups.
    let over_apply_handle_src = r#"
effect Act-Eff
effect Inner-Eff

record Num-Red[a] = { num :: a }
record Top-Red[a, b] = { num :: a, top :: b }

grammar Mini do
    token num { <digit>+ }
    rule  top { <num> }
end

;; 1a. Bare `Data::Effect` reducer under `CallN 6` over-application and `handle` + `defer`.
mut log1 = []
r1 = handle (do
    defer do
        log1 := log1 ++ ["outer-defer"]
    end
    grf Mini "num" (Num-Red { num = Act-Eff }) [("num", 2, false, [], [], [])] "42" 99
end) with k do
    | Act-Eff ctx -> do
        log1 := log1 ++ ["handled:" ~ ctx.text]
        k.resume ()
    end
end

;; 1b. `Data::Decliner` directly as reducer under `CallN 6` inside nested `handle`:
;;     `dispatch_yield` moves both `OverApply` and `GrammarReduce` into the outer
;;     continuation without panicking out-of-bounds on `self.prompts.insert`.
mut log2 = []
r2 = handle (
    handle (Inner-Eff "ping") with k do
        | Inner-Eff _ -> do
            log2 := log2 ++ ["inner-declining"]
            grf Mini "num" (Num-Red { num = k.decline }) [("num", 2, false, [], [], [])] "7" 123
        end
    end
) with k2 do
    | Inner-Eff msg -> do
        log2 := log2 ++ ["outer-caught:" ~ msg]
        k2.resume ()
    end
end

;; 1c. Curried 2-arg closure (non-unary `Data::Closure` synchronous path) for child `num`
;;     combined with unary parent `top` under `CallN 6` over-application (verifies no
;;     double `OverApply` firing).
r3 = grf Mini "top" (Top-Red {
    num = (ctx x -> unwrap-or 0 (parse-int ctx.text) + x),
    top = ctx -> do
        assert (ctx.num 5 == 47) "expected 47"
        ()
    end,
}) [
    ("num", 2, false, [], [], []),
    ("top", 2, false, [], [], [("num", "num", 0)]),
] "42" 77

;; 1d. Condition-raising reducer (`raise`) inside `CallN 6` over-applied `GrammarReduceFlat`
;;     under `handle` + `defer`.
mut log4 = []
r4 = handle (
    grf Mini "num" (Num-Red {
        num = ctx -> do
            defer do
                log4 := log4 ++ ["cond-defer:" ~ ctx.text]
            end
            raise :need-unit ctx.text
        end,
    }) [("num", 2, false, [], [], [])] "55" 88
) with k do
    | raise :need-unit s -> do
        log4 := log4 ++ ["cond-handled:" ~ s]
        k.resume ()
    end
end

(r1, log1, r2, log2, r3, r4, log4)
"#;
    let out = Host::new()
        .with_typecheck(false)
        .with_value("grf", Data::Builtin(Builtin::GrammarReduceFlat))
        .eval_str(over_apply_handle_src)
        .expect("over-applied GrammarReduceFlat with effects/decliner/conditions must succeed");
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::label("Ok", Data::Integer(99)),
            Data::list(vec![
                Data::string("handled:42"),
                Data::string("outer-defer"),
            ]),
            Data::label("Ok", Data::Integer(123)),
            Data::list(vec![
                Data::string("inner-declining"),
                Data::string("outer-caught:ping"),
            ]),
            Data::label("Ok", Data::Integer(77)),
            Data::label("Ok", Data::Integer(88)),
            Data::list(vec![
                Data::string("cond-handled:55"),
                Data::string("cond-defer:55"),
            ]),
        ])
    );

    // 2. Over-applied `GrammarReduceFlat` (`CallN 6`) with bare `Data::Effect` reducer
    //    handled via `Host::on_effect`.
    #[derive(kikkoscript::Effect, Debug, Clone, PartialEq)]
    #[effect(name = "Host-Unit-Eff")]
    struct HostUnitEff {
        text: String,
    }

    let mut seen_host = Vec::new();
    let host_over_apply_src = r#"
effect Host-Unit-Eff

record Num-Red[a] = { num :: a }

grammar Mini do
    token num { <digit>+ }
end

grf Mini "num" (Num-Red { num = Host-Unit-Eff }) [("num", 2, false, [], [], [])] "314" 555
"#;
    let host_out = Host::new()
        .with_typecheck(false)
        .with_value("grf", Data::Builtin(Builtin::GrammarReduceFlat))
        .on_effect::<HostUnitEff, (), _>(|req| {
            seen_host.push(req.text);
            Ok(())
        })
        .eval_str(host_over_apply_src)
        .expect("Host::on_effect must resume over-applied GrammarReduceFlat");
    assert_eq!(host_out, Data::label("Ok", Data::Integer(555)));
    assert_eq!(seen_host, vec!["314"]);

    // 3. `Data::Continuation` reducer hitting `StackOverflow` inside `GrammarReduceFlat`
    //    must preserve the `PromptKind::Cleanup` spliced onto `self.prompts` so suspended
    //    `defer` cleanups still execute during error unwinding.
    let defer_ran = Arc::new(AtomicBool::new(false));
    let defer_flag = Arc::clone(&defer_ran);
    let cont_overflow_src = r#"
effect Pause

record Num-Red[a] = { num :: a }

grammar Mini do
    token num { <digit>+ }
end

rec-pause = n -> if n <= 0 do
    defer do
        mark-defer ()
    end
    Pause ()
else
    1 + rec-pause (n - 1)
end

rec-resume = (n, k) -> if n <= 0 do
    grf Mini "num" (Num-Red { num = k.resume }) [("num", 2, false, [], [], [])] "1" 99
else
    1 + rec-resume (n - 1, k)
end

handle (rec-pause 7) with k do
    | Pause _ -> rec-resume (7, k)
end
"#;
    let err = Host::new()
        .with_typecheck(false)
        .with_max_frames(14)
        .with_value("grf", Data::Builtin(Builtin::GrammarReduceFlat))
        .with_fn("mark-defer", move |_: ()| {
            defer_flag.store(true, Ordering::SeqCst);
            Ok(())
        })
        .eval_str(cont_overflow_src)
        .expect_err("splicing continuation beyond max_frames must return StackOverflow");
    assert!(
        err.to_string().contains("StackOverflow") || err.to_string().contains("Maximum call stack"),
        "expected StackOverflow error, got: {}",
        err
    );
    assert!(
        defer_ran.load(Ordering::SeqCst),
        "defer cleanup spliced by Data::Continuation must not be discarded on GrammarReduceFlat error"
    );
}

#[test]
fn must_fix_3_plan_data_shared_string_bomb_and_deep_needs_children_step_budget() {
    // 1. Crafted `.kkb` v2 repeating a shared 1 MiB `KkStr` 10,000 times inside
    //    `plan_data` (`proto_variants` and `subrules` targets) must fail closed
    //    immediately with `Resource` / memory budget exceeded and zero heap spike.
    let rx_num = Arc::new(RegexProgram::compile_with_inline_adverbs("\\d+").expect("rx"));
    let valid_grammar = Data::Record(Arc::new(RecordData::from_sorted_small(vec![(
        String::from("num"),
        Data::Regex(rx_num),
    )])));
    let empty_rec = Data::empty_record_shared();
    let big_shared_str = Data::string("A".repeat(1024 * 1024));

    let run_bomb = |plan_data: Data, label: &str| {
        let mut lam = Lambda::empty();
        lam.constants
            .push(Data::Builtin(Builtin::GrammarReduceFlat));
        lam.constants.push(valid_grammar.clone());
        lam.constants.push(Data::string("num"));
        lam.constants.push(empty_rec.clone());
        lam.constants.push(plan_data);
        lam.constants.push(Data::string("42"));
        for idx in 0..6u16 {
            lam.emit(Opcode::Con);
            lam.emit_u16(idx);
        }
        lam.emit(Opcode::CallN);
        lam.emit_u8(5);
        lam.verify_detailed()
            .expect("bomb lambda must pass verifier");

        let mut fiber = Fiber::init(Closure::wrap(Arc::new(lam)))
            .with_memory_budget(256 * 1024)
            .with_step_budget(5_000_000);
        let err = fiber
            .eval()
            .expect_err(&format!("shared 1 MiB string bomb ({}) must hit memory budget", label));
        assert_eq!(
            err.kind(),
            "Resource",
            "expected Resource memory budget error for {}, got: {}",
            label,
            err
        );
    };

    // 1a. Bomb inside `proto_variants`: 10,000 shared clones of a 1 MiB `KkStr`.
    let pv_bomb_plan = Data::list(vec![Data::tuple(vec![
        Data::string("num"),
        Data::Integer(1),
        Data::Boolean(false),
        Data::list(vec![big_shared_str.clone(); 10_000]),
        Data::list(Vec::new()),
        Data::list(Vec::new()),
    ])]);
    run_bomb(pv_bomb_plan, "proto_variants");

    // 1b. Bomb inside `subrules` target names: 10,000 unique field names sharing one 1 MiB target.
    let sub_entries: Vec<Data> = (0..10_000)
        .map(|i| {
            Data::tuple(vec![
                Data::string(format!("f{}", i)),
                big_shared_str.clone(),
                Data::Integer(0),
            ])
        })
        .collect();
    let sub_bomb_plan = Data::list(vec![Data::tuple(vec![
        Data::string("num"),
        Data::Integer(2),
        Data::Boolean(false),
        Data::list(Vec::new()),
        Data::list(Vec::new()),
        Data::list(sub_entries),
    ])]);
    run_bomb(sub_bomb_plan, "subrules");

    // 2. Deep `needs_children == true` CST under ONLY a tight `step_budget` (no
    //    `memory_budget` configured) must halt cleanly with `Budget` rather than
    //    performing unmetered O(D^2) `Parse-Node` materialization.
    let deep_children_src = r#"
grammar Deep-Paren do
    rule expr { '(' <expr> ')' | 'x' }
end

actions Inspect for Deep-Paren do
    expr = ctx -> list-len ctx.children + unwrap-or 0 ctx.expr
end

depth = 80
payload = str-repeat depth "(" ~ "x" ~ str-repeat depth ")"
Inspect.parse.expr payload
"#;
    // Positive control: succeeds cleanly with generous step budget and returns
    // sum_{k=1..=80} 1 = 80 (80 nested expr nodes each having 1 child, leaf has 0).
    let ok_val = Host::new()
        .with_step_budget(500_000)
        .eval_str(deep_children_src)
        .expect("deep needs_children CST must succeed under generous step budget");
    assert_eq!(ok_val, Data::label("Ok", Data::Integer(80)));

    // Under a tight step budget (no memory budget set), `flat_cst_subtree_to_adt`
    // meters every materialized node and halts cleanly via `Budget`.
    let deep_bomb_src = r#"
grammar Deep-Paren do
    rule expr { '(' <expr> ')' | 'x' }
end

actions Inspect for Deep-Paren do
    expr = ctx -> list-len ctx.children + unwrap-or 0 ctx.expr
end

depth = 85
payload = str-repeat depth "(" ~ "x" ~ str-repeat depth ")"
Inspect.parse.expr payload
"#;
    let err_step = Host::new()
        .with_step_budget(4_000)
        .eval_str(deep_bomb_src)
        .expect_err("deep needs_children CST must halt under tight step_budget");
    assert!(
        err_step.to_string().contains("Budget") || err_step.to_string().contains("step budget"),
        "expected step Budget error, got: {}",
        err_step
    );
}

#[test]
fn wave12c_stage2a_r1_step_only_sandbox_proto_variants_bomb_capture_heavy_plan_and_dedup() {
    let rx_num = Arc::new(RegexProgram::compile_with_inline_adverbs("\\d+").expect("rx"));
    let rx_proto = Arc::new(RegexProgram::compile_with_inline_adverbs("<*>").expect("proto rx"));
    let valid_grammar = Data::Record(Arc::new(RecordData::from_sorted_small(vec![(
        String::from("num"),
        Data::Regex(Arc::clone(&rx_num)),
    )])));
    let empty_rec = Data::empty_record_shared();

    let make_call_lambda = |grammar: Data,
                            start_rule: &str,
                            reducers: Data,
                            plan_data: Data,
                            input: &str|
     -> Arc<Lambda> {
        let mut lam = Lambda::empty();
        lam.constants
            .push(Data::Builtin(Builtin::GrammarReduceFlat));
        lam.constants.push(grammar);
        lam.constants.push(Data::string(start_rule));
        lam.constants.push(reducers);
        lam.constants.push(plan_data);
        lam.constants.push(Data::string(input));
        for idx in 0..6u16 {
            lam.emit(Opcode::Con);
            lam.emit_u16(idx);
        }
        lam.emit(Opcode::CallN);
        lam.emit_u8(5);
        lam.verify_detailed()
            .expect("crafted GrammarReduceFlat lambda must pass verifier");
        Arc::new(lam)
    };

    // 1. Step-budget-only sandbox (`memory_budget == None`): repeating a 1 MiB `KkStr`
    //    10,000 times inside `proto_variants` must halt immediately with `Budget`
    //    (step budget exceeded) rather than hashing gigabytes unmetered.
    let big_shared_str = Data::string("A".repeat(1024 * 1024));
    let pv_bomb_plan = Data::list(vec![Data::tuple(vec![
        Data::string("num"),
        Data::Integer(1),
        Data::Boolean(false),
        Data::list(vec![big_shared_str; 10_000]),
        Data::list(Vec::new()),
        Data::list(Vec::new()),
    ])]);
    let pv_lam = make_call_lambda(
        valid_grammar.clone(),
        "num",
        empty_rec.clone(),
        pv_bomb_plan,
        "42",
    );
    let mut pv_fiber = Fiber::init(Closure::wrap(pv_lam)).with_step_budget(40_000);
    let pv_err = pv_fiber
        .eval()
        .expect_err("1 MiB repeated proto_variants bomb must hit step budget without memory_budget");
    assert_eq!(
        pv_err.kind(),
        "Budget",
        "expected Budget (step budget exceeded) for proto_variants bomb, got: {}",
        pv_err
    );

    // 2. Step-budget-only sandbox (`memory_budget == None`) with crafted `.kkb` v2
    //    round-trip: a capture-heavy and alias-heavy schema plan with 300 rules x
    //    (10 short captures + 10 short subrule aliases) where every individual name
    //    and per-rule list is `< 64` must still accumulate work units and halt with
    //    `Budget` instead of truncating every `charge_work_steps` call to 0.
    let mut g_entries: Vec<(String, Data)> = Vec::with_capacity(301);
    let mut red_entries: Vec<(String, Data)> = Vec::with_capacity(300);
    g_entries.push((String::from("num"), Data::Regex(Arc::clone(&rx_num))));
    let mut plan_entries: Vec<Data> = Vec::with_capacity(300);
    for r in 0..300usize {
        let rname = format!("r{:03}", r);
        g_entries.push((rname.clone(), Data::Regex(Arc::clone(&rx_num))));
        red_entries.push((rname.clone(), Data::Integer(0)));
        let caps: Vec<Data> = (0..10usize)
            .map(|c| Data::tuple(vec![Data::string(format!("c{}", c)), Data::Integer(0)]))
            .collect();
        let subs: Vec<Data> = (0..10usize)
            .map(|s| {
                Data::tuple(vec![
                    Data::string(format!("a{}", s)),
                    Data::string("num"),
                    Data::Integer(0),
                ])
            })
            .collect();
        plan_entries.push(Data::tuple(vec![
            Data::string(rname),
            Data::Integer(2),
            Data::Boolean(false),
            Data::list(Vec::new()),
            Data::list(caps),
            Data::list(subs),
        ]));
    }
    g_entries.sort_by(|a, b| a.0.cmp(&b.0));
    red_entries.sort_by(|a, b| a.0.cmp(&b.0));
    let heavy_grammar = Data::Record(Arc::new(RecordData::from_sorted_small(g_entries)));
    let heavy_reducers = Data::Record(Arc::new(RecordData::from_sorted_small(red_entries)));
    let heavy_lam = make_call_lambda(
        heavy_grammar,
        "num",
        heavy_reducers,
        Data::list(plan_entries),
        "42",
    );
    let heavy_kkb =
        encode_host_bytecode(&heavy_lam, &[]).expect("encode capture-heavy .kkb v2");
    let (decoded_heavy_lam, _) =
        decode_host_bytecode(&heavy_kkb).expect("decode capture-heavy .kkb v2");

    // Tight step-only budget halts during plan decode.
    let mut heavy_fiber =
        Fiber::init(Closure::wrap(Arc::clone(&decoded_heavy_lam))).with_step_budget(400);
    let heavy_err = heavy_fiber
        .eval()
        .expect_err("capture/alias-heavy schema plan must hit step budget without memory_budget");
    assert_eq!(
        heavy_err.kind(),
        "Budget",
        "expected Budget (step budget exceeded) for capture-heavy plan, got: {}",
        heavy_err
    );

    // Positive control under a generous step-only budget completes cleanly.
    let heavy_ok = Fiber::init(Closure::wrap(decoded_heavy_lam))
        .with_step_budget(5_000_000)
        .eval()
        .expect("capture-heavy plan should succeed with generous step budget");
    assert_eq!(heavy_ok, Data::label("Ok", Data::string("42")));

    // 3. Deduplicating repeated `proto_variants` preserves exact runtime result
    //    without multiplying variant table entries.
    let proto_grammar = Data::Record(Arc::new(RecordData::from_sorted_small(vec![
        (String::from("lit"), Data::Regex(rx_proto)),
        (String::from("lit:sym<a>"), Data::Regex(rx_num)),
    ])));
    let dup_pv_plan = Data::list(vec![
        Data::tuple(vec![
            Data::string("lit"),
            Data::Integer(1),
            Data::Boolean(false),
            Data::list(vec![Data::string("lit:sym<a>"); 256]),
            Data::list(Vec::new()),
            Data::list(Vec::new()),
        ]),
        Data::tuple(vec![
            Data::string("lit:sym<a>"),
            Data::Integer(0),
            Data::Boolean(false),
            Data::list(Vec::new()),
            Data::list(Vec::new()),
            Data::list(Vec::new()),
        ]),
    ]);
    let dedup_lam = make_call_lambda(proto_grammar, "lit", empty_rec, dup_pv_plan, "42");
    let dedup_out = Fiber::init(Closure::wrap(dedup_lam))
        .with_step_budget(500_000)
        .eval()
        .expect("deduplicated proto_variants must succeed");
    assert_eq!(dedup_out, Data::label("Ok", Data::string("42")));
}
