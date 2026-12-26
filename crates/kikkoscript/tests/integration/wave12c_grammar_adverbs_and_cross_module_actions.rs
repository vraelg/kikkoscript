//! Wave 12C Phase 1B (`KK-P2-02`) integration tests:
//! - Per-rule adverbs (`token:a`, `rule:a`, `regex:a`, `token:a:i`, `proto token:a`, `multi token:a`)
//!   and rejection of retired grammar-header adverbs (`grammar:a`, `grammar:a:i`, `grammar:a do`)
//! - Cross-module `actions Name for Grammar` & dotted `actions Name for a.b.Grammar`
//!   across separate compilation, `ModuleCache` hits, monolithic compilation,
//!   `@pub` privacy/renaming/re-exports, nested inline `mod`, `..mod.Base` spread,
//!   3-phase module isolation, formatter idempotency, and multi-prompt REPL `Session`.

use kikkoscript::{
    common::{Data, Module, Source},
    compile_module_with_prelude_cache, compile_module_with_prelude_checked,
    compile_with_prelude_checked, format_source, typecheck_module_with_prelude,
    typecheck_with_prelude, Fiber, ModuleCache, Session,
};

fn eval_script(code: &str) -> Data {
    let (closure, _ty) =
        compile_with_prelude_checked(Source::source(code)).expect("script must compile and typecheck");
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
fn per_rule_ascii_adverb_applies_to_rules_and_rejects_non_ascii() {
    let code = r#"
;; ASCII-only grammar rules via per-rule `:a`
grammar Ascii-Tokens do
    token:a num { \d+ }
    token:a word { \w+ }
    rule:a pair { <num> <word> }
    regex:a spaced { \s+ }
    proto token:a lit { <*> }
    multi token:a lit:sym<digits> { \d+ }
end

;; Default Unicode grammar for contrast
grammar Unicode-Tokens do
    token num { \d+ }
end

is-ok-res = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

(
    is-ok-res (grammar-parse-result Ascii-Tokens "num" "12345"),
    is-ok-res (grammar-parse-result Ascii-Tokens "num" "\u{0661}\u{0662}\u{0663}"),
    is-ok-res (grammar-parse-result Unicode-Tokens "num" "\u{0661}\u{0662}\u{0663}"),
    is-ok-res (grammar-parse-result Ascii-Tokens "word" "abc_42"),
    is-ok-res (grammar-parse-result Ascii-Tokens "word" "привет"),
    is-ok-res (grammar-parse-result Ascii-Tokens "spaced" "   \t"),
    is-ok-res (grammar-parse-result Ascii-Tokens "spaced" "\u{00A0}"),
    is-ok-res (grammar-parse-result Ascii-Tokens "pair" "12 abc"),
    is-ok-res (grammar-parse-result Ascii-Tokens "pair" "12\u{00A0}abc"),
    is-ok-res (grammar-parse-result Ascii-Tokens "lit" "99"),
    is-ok-res (grammar-parse-result Ascii-Tokens "lit" "\u{0669}\u{0669}"),
)
"#;
    let out = eval_script(code);
    assert_eq!(
        out,
        Data::tuple(
            vec![
                Data::Boolean(true),
                Data::Boolean(false),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(false),
                Data::Boolean(true),
                Data::Boolean(false),
                Data::Boolean(true),
                Data::Boolean(false),
                Data::Boolean(true),
                Data::Boolean(false),
            ]
        )
    );
}

#[test]
fn per_rule_adverbs_work_and_grammar_header_adverbs_are_rejected() {
    // 1. Anonymous `grammar do ... end` with per-rule `token:a` works directly and with `actions`.
    let anon_code = r#"
g = grammar do
    token:a num { \d+ }
end

actions Eval for g do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
end

(
    Eval.parse.num "42",
    match Eval.parse.num "\u{0664}\u{0662}" do
        | Ok _ -> false
        | Err _ -> true
    end,
)
"#;
    let out = eval_script(anon_code);
    assert_eq!(
        out,
        Data::tuple(
            vec![
                Data::label("Ok", Data::Integer(42)),
                Data::Boolean(true),
            ]
        )
    );

    // 2. Chained per-rule `token:a:i` combines ASCII mode with case-insensitivity.
    let chained_code = r#"
grammar Header do
    token:a:i kw { 'hello' }
    token:a num { \d+ }
end

ok-of = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

(
    ok-of (grammar-parse-result Header "kw" "HELLO"),
    ok-of (grammar-parse-result Header "kw" "HeLLo"),
    ok-of (grammar-parse-result Header "num" "789"),
    ok-of (grammar-parse-result Header "num" "\u{0667}\u{0668}"),
)
"#;
    let out = eval_script(chained_code);
    assert_eq!(
        out,
        Data::tuple(
            vec![
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(false),
            ]
        )
    );

    // 3. Grammar-header adverbs (`grammar:a`, `grammar:a:i`, `grammar:a do`,
    //    `grammar:bogus`, `grammar :a`) fail cleanly with zero migration hints.
    for bad_src in [
        "grammar:a Calc do\n    token num { \\d+ }\nend\n1\n",
        "grammar:a Calc do\n    token x { 'a' }\nend\n1\n",
        "grammar:a:i Header do\n    token kw { 'hello' }\nend\n1\n",
        "g = grammar:a do\n    token num { \\d+ }\nend\n1\n",
        "grammar:bogus Bad do\n    token x { 'a' }\nend\n1\n",
        "grammar :a Bad do\n    token x { 'a' }\nend\n1\n",
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err("grammar-header adverb must be rejected");
        let msg = err.to_string();
        assert!(!msg.is_empty(), "expected diagnostic for rejected header");
        let lower = msg.to_lowercase();
        for forbidden in ["deprecated", "removed", "migrated", "instead", "token:a"] {
            assert!(
                !lower.contains(forbidden),
                "unexpected migration hint `{forbidden}` in diagnostic: {msg}"
            );
        }
    }

    // 4. Unknown per-rule adverb still fails at lex with a clear adverb error.
    let err_rule_bogus = typecheck_with_prelude(Source::source(
        "grammar Bad do\n    token:bogus x { 'a' }\nend\n1\n",
    ))
    .expect_err("unknown per-rule adverb must be rejected");
    let msg = err_rule_bogus.to_string();
    assert!(
        msg.contains("bogus") || msg.contains("adverb") || msg.contains("flag"),
        "expected unknown adverb diagnostic, got: {msg}"
    );

    // 5. Formatter idempotency for per-rule adverbs and dotted actions.
    let fmt_src = "\
grammar Calc do
    token:a num { \\d+ }
    rule:a sum { <num> '+' <num> }
end

grammar Kw do
    token:a:i kw { 'ok' }
end

anon = grammar do
    token:a x { \\w+ }
end

actions Eval for calc.Calc do
    num = ctx -> ctx.text
end
";
    let once = format_source(fmt_src).expect("format per-rule adverbs");
    let twice = format_source(&once).expect("reformat per-rule adverbs");
    assert_eq!(once, fmt_src, "canonical per-rule adverb source must format verbatim");
    assert_eq!(once, twice, "formatting must be idempotent");
}

#[test]
fn cross_module_actions_import_forms_and_cache_hits() {
    let calc = mk_mod(
        "calc",
        r#"
@pub { Calc }

grammar Calc do
    token:a num { \d+ }
    rule:a expr { <num> '+' <num> }
end
"#,
    );

    // 1. Named import `use calc.{ Calc }` + `actions Eval for Calc`.
    let root_named = Module::from_parts(
        Source::named(
            r#"
use calc.{ Calc }

actions Eval for Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    expr = ctx -> sum ctx.num
end

(
    Eval.parse.expr "19 + 23",
    match Eval.parse.expr "\u{0661} + 2" do
        | Ok _ -> false
        | Err _ -> true
    end,
)
"#,
            "main.kk",
        ),
        vec![calc.clone()],
    );
    assert_eq!(
        eval_module(&root_named),
        Data::tuple(
            vec![
                Data::label("Ok", Data::Integer(42)),
                Data::Boolean(true),
            ]
        )
    );

    // 2. Qualified module import `use calc` + `actions Eval for calc.Calc` and alias `use calc as c`.
    let root_qual = Module::from_parts(
        Source::named(
            r#"
use calc
use calc as c

actions Eval1 for calc.Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    expr = ctx -> sum ctx.num
end

actions Eval2 for c.Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    expr = ctx -> (sum ctx.num) * 2
end

(Eval1.parse.expr "10 + 5", Eval2.parse.expr "10 + 5")
"#,
            "main.kk",
        ),
        vec![calc.clone()],
    );
    assert_eq!(
        eval_module(&root_qual),
        Data::tuple(
            vec![
                Data::label("Ok", Data::Integer(15)),
                Data::label("Ok", Data::Integer(30)),
            ]
        )
    );

    // 3. Direct leaf import `use calc.Calc as C` and wildcard `use calc.{ .. }`.
    let root_leaf = Module::from_parts(
        Source::named(
            r#"
use calc.Calc as C

actions Eval for C do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    expr = ctx -> sum ctx.num
end

Eval.parse.expr "4 + 8"
"#,
            "main.kk",
        ),
        vec![calc.clone()],
    );
    assert_eq!(
        eval_module(&root_leaf),
        Data::label("Ok", Data::Integer(12))
    );

    let root_wild = Module::from_parts(
        Source::named(
            r#"
use calc.{ .. }

actions Eval for Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    expr = ctx -> sum ctx.num
end

Eval.parse.expr "3 + 7"
"#,
            "main.kk",
        ),
        vec![calc.clone()],
    );
    assert_eq!(
        eval_module(&root_wild),
        Data::label("Ok", Data::Integer(10))
    );

    // 4. Separate compilation `ModuleCache` hit retains `grammar_schemas`.
    let mut cache = ModuleCache::new();
    let (c1, _) =
        compile_module_with_prelude_cache(&root_qual, &mut cache).expect("cold cache compile");
    let cached_count = cache.len();
    assert!(cached_count >= 1, "calc module must be cached");
    assert_eq!(
        Fiber::init(c1).eval().expect("cold eval"),
        Data::tuple(
            vec![
                Data::label("Ok", Data::Integer(15)),
                Data::label("Ok", Data::Integer(30)),
            ]
        )
    );

    // Recompile a DIFFERENT root against the warm cache containing `calc`.
    let root_warm = Module::from_parts(
        Source::named(
            r#"
use calc

actions Warm for calc.Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    expr = ctx -> (sum ctx.num) + 100
end

Warm.parse.expr "1 + 2"
"#,
            "main.kk",
        ),
        vec![calc.clone()],
    );
    let (c2, _) =
        compile_module_with_prelude_cache(&root_warm, &mut cache).expect("warm cache compile");
    assert_eq!(
        cache.len(),
        cached_count,
        "calc must hit existing ModuleCache entry without recompiling"
    );
    assert_eq!(
        Fiber::init(c2).eval().expect("warm eval"),
        Data::label("Ok", Data::Integer(103))
    );

    // 4b. Monolithic / IDE inspection parity (`analyze_module_document` and `lint_module_with_prelude`).
    let doc = kikkoscript::inspect::analyze_module_document(&root_qual);
    assert!(
        doc.diagnostics.is_empty(),
        "LSP module analysis must have zero diagnostics on cross-module actions, got: {:?}",
        doc.diagnostics
    );
    let lints = kikkoscript::inspect::lint_module_with_prelude(&root_qual);
    assert!(
        lints.is_empty(),
        "lint_module_with_prelude must have zero warnings on cross-module actions, got: {:?}",
        lints
    );

    // 5. Using `calc.Calc` WITHOUT `use calc` must fail cleanly.
    let root_missing_use = Module::from_parts(
        Source::named(
            r#"
actions Eval for calc.Calc do
    num = ctx -> ctx.text
end

Eval.parse.num "1"
"#,
            "main.kk",
        ),
        vec![calc],
    );
    let err = typecheck_module_with_prelude(&root_missing_use)
        .expect_err("actions for unimported sibling module must be rejected");
    assert!(
        err.to_string().contains("Unknown grammar") && err.to_string().contains("calc.Calc"),
        "expected unknown grammar diagnostic for unimported sibling, got: {err}"
    );
}

#[test]
fn cross_module_actions_pub_privacy_renaming_and_reexports() {
    // 1. Private grammar is not exported; `@pub { Internal as Public }` before declaration exports Public only.
    let defs = mk_mod(
        "defs",
        r#"
@pub { Internal as Public }

grammar Secret do
    token a { 'secret' }
end

grammar Internal do
    token num { \d+ }
end
"#,
    );

    let ok_renamed = Module::from_parts(
        Source::named(
            r#"
use defs
use defs.{ Public }

actions A1 for Public do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
end

actions A2 for defs.Public do
    num = ctx -> (unwrap-or 0 (parse-int ctx.text)) + 1
end

(A1.parse.num "41", A2.parse.num "41")
"#,
            "main.kk",
        ),
        vec![defs.clone()],
    );
    assert_eq!(
        eval_module(&ok_renamed),
        Data::tuple(
            vec![
                Data::label("Ok", Data::Integer(41)),
                Data::label("Ok", Data::Integer(42)),
            ]
        )
    );

    // Private `Secret` rejected.
    let bad_secret = Module::from_parts(
        Source::named(
            r#"
use defs

actions Bad for defs.Secret do
    a = ctx -> ctx.text
end

Bad.parse.a "secret"
"#,
            "main.kk",
        ),
        vec![defs.clone()],
    );
    assert!(
        typecheck_module_with_prelude(&bad_secret).is_err(),
        "private grammar must not leak across module boundary"
    );

    // Original unexported local name `Internal` rejected.
    let bad_internal = Module::from_parts(
        Source::named(
            r#"
use defs

actions Bad for defs.Internal do
    num = ctx -> ctx.text
end

Bad.parse.num "1"
"#,
            "main.kk",
        ),
        vec![defs.clone()],
    );
    assert!(
        typecheck_module_with_prelude(&bad_internal).is_err(),
        "renamed grammar must not be exposed under its private local name"
    );

    // 2. `@pub use` re-export chain (`base` -> `mid` -> `main`).
    let base = mk_mod(
        "base",
        r#"
@pub { Num-G }

grammar Num-G do
    token:a num { \d+ }
end
"#,
    );
    let mid = mk_mod(
        "mid",
        r#"
@pub use base.{ Num-G }
"#,
    );
    let reexport_main = Module::from_parts(
        Source::named(
            r#"
use mid
use mid.{ Num-G }

actions A1 for Num-G do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
end

actions A2 for mid.Num-G do
    num = ctx -> (unwrap-or 0 (parse-int ctx.text)) * 10
end

(A1.parse.num "7", A2.parse.num "7")
"#,
            "main.kk",
        ),
        vec![base, mid],
    );
    assert_eq!(
        eval_module(&reexport_main),
        Data::tuple(
            vec![
                Data::label("Ok", Data::Integer(7)),
                Data::label("Ok", Data::Integer(70)),
            ]
        )
    );
}

#[test]
fn nested_inline_mod_dotted_paths_spread_and_lexical_scoping() {
    // 1. Cross-module nested inline `mod` (`pkg.inner.Calc`), privacy inside inline `mod`,
    //    and `..pkg.inner.Calc` grammar spread.
    let pkg = mk_mod(
        "pkg",
        r#"
@pub { inner }

inner = mod do
    @pub { Calc }

    grammar Hidden do
        token h { 'h' }
    end

    grammar Calc do
        token:a num { \d+ }
    end
end
"#,
    );

    let root = Module::from_parts(
        Source::named(
            r#"
use pkg
use pkg.inner

actions Direct for pkg.inner.Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
end

actions Sub for inner.Calc do
    num = ctx -> (unwrap-or 0 (parse-int ctx.text)) + 1
end

;; Cross-module grammar spread inheriting `num` from `pkg.inner.Calc`
grammar Extended do
    ..pkg.inner.Calc
    rule:a pair { <num> ':' <num> }
end

actions Ext-Eval for Extended do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    pair = ctx -> sum ctx.num
end

;; Local aliasing and inner-block shadowing must preserve lexical scope
alias-g = pkg.inner.Calc
_ = if true do
    alias-g = 999
    alias-g
else
    0
end

actions Aliased for alias-g do
    num = ctx -> (unwrap-or 0 (parse-int ctx.text)) * 2
end

(
    Direct.parse.num "10",
    Sub.parse.num "10",
    Ext-Eval.parse.pair "20 : 22",
    Aliased.parse.num "21",
)
"#,
            "main.kk",
        ),
        vec![pkg.clone()],
    );
    assert_eq!(
        eval_module(&root),
        Data::tuple(
            vec![
                Data::label("Ok", Data::Integer(10)),
                Data::label("Ok", Data::Integer(11)),
                Data::label("Ok", Data::Integer(42)),
                Data::label("Ok", Data::Integer(42)),
            ]
        )
    );

    // Private grammar inside inline `mod` with `@pub` is hidden.
    let bad_nested_priv = Module::from_parts(
        Source::named(
            r#"
use pkg

actions Bad for pkg.inner.Hidden do
    h = ctx -> ctx.text
end

Bad.parse.h "h"
"#,
            "main.kk",
        ),
        vec![pkg],
    );
    assert!(
        typecheck_module_with_prelude(&bad_nested_priv).is_err(),
        "private grammar inside inline mod with @pub must not be visible"
    );

    // Shadowing a grammar in the same scope invalidates subsequent `actions`.
    let bad_shadow = typecheck_with_prelude(Source::source(
        r#"
grammar local-g do
    token a { 'a' }
end
local-g = 42
actions A for local-g do
    a = ctx -> ctx.text
end
A.parse.a "a"
"#,
    ));
    assert!(
        bad_shadow.is_err(),
        "shadowed grammar binding must not remain resolvable in actions"
    );
}

#[test]
fn cross_module_grammar_respects_three_phase_isolation() {
    let dep_a = mk_mod(
        "dep-a",
        r#"
@pub { G-A }
grammar G-A do
    token a { 'a' }
end
"#,
    )
    .with_isolated_scope();

    let bad_dep_b = mk_mod(
        "dep-b",
        r#"
use dep-a.{ G-A }
@pub { Eval-B }
actions Eval-B for G-A do
    a = ctx -> ctx.text
end
"#,
    )
    .with_isolated_scope();

    let root_ab = Module::from_parts(
        Source::named("use dep-b.{ Eval-B }\nEval-B.parse.a \"a\"\n", "main.kk"),
        vec![dep_a.clone(), bad_dep_b],
    );
    assert!(
        typecheck_module_with_prelude(&root_ab).is_err(),
        "isolated sibling dep-b must not see dep-a grammar schema in separate compilation"
    );
    assert!(
        kikkoscript::typecheck_module_tree(&root_ab).is_err(),
        "isolated sibling dep-b must not see dep-a grammar schema in monolithic compilation"
    );

    // Phase 2 `lib` must not see Phase 3 `root_only` `dev-kit` grammar schema.
    let dev_kit = mk_mod(
        "dev-kit",
        r#"
@pub { Dev-G }
grammar Dev-G do
    token d { 'd' }
end
"#,
    )
    .with_isolated_scope()
    .with_root_only();

    let bad_lib = mk_mod(
        "lib",
        r#"
use dev-kit.{ Dev-G }
@pub { Eval-Lib }
actions Eval-Lib for Dev-G do
    d = ctx -> ctx.text
end
"#,
    );
    let root_lib_leak = Module::from_parts(
        Source::named(
            "use dev-kit.{ Dev-G }\nuse lib.{ Eval-Lib }\nEval-Lib.parse.d \"d\"\n",
            "test.kk",
        ),
        vec![dep_a.clone(), bad_lib, dev_kit.clone()],
    );
    assert!(
        typecheck_module_with_prelude(&root_lib_leak).is_err(),
        "Phase 2 lib must not see Phase 3 root_only dev-kit grammar schema"
    );

    // Clean root CAN use grammars from dep-a and dev-kit.
    let clean_root = Module::from_parts(
        Source::named(
            r#"
use dep-a
use dev-kit.{ Dev-G }

actions Ea for dep-a.G-A do
    a = ctx -> ctx.text
end

actions Ed for Dev-G do
    d = ctx -> ctx.text
end

(Ea.parse.a "a", Ed.parse.d "d")
"#,
            "test.kk",
        ),
        vec![dep_a, dev_kit],
    );
    assert_eq!(
        eval_module(&clean_root),
        Data::tuple(
            vec![
                Data::label("Ok", Data::string("a")),
                Data::label("Ok", Data::string("d")),
            ]
        )
    );
}

#[test]
fn session_persists_grammars_and_modules_across_prompts_with_rollback_and_eviction() {
    let mut sess = Session::with_prelude().expect("prelude session");

    // Prompt 1: define ASCII grammar.
    sess.eval_str(
        r#"
grammar Calc do
    token:a num { \d+ }
    rule:a add { <num> '+' <num> }
end
"#,
    )
    .expect("prompt 1 grammar declaration");

    // Prompt 2: define typed `actions` referencing Prompt 1's grammar.
    sess.eval_str(
        r#"
actions Eval for Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    add = ctx -> sum ctx.num
end
"#,
    )
    .expect("prompt 2 actions declaration");

    // Prompt 3: run and verify ASCII mode + static typing.
    let ok_val = sess
        .eval_str(r#"Eval.parse.add "10 + 32""#)
        .expect("prompt 3 eval");
    assert_eq!(ok_val, Data::label("Ok", Data::Integer(42)));

    let ascii_reject = sess
        .eval_str(
            r#"
match Eval.parse.add "\u{0661} + 2" do
    | Ok _ -> false
    | Err _ -> true
end
"#,
        )
        .expect("prompt 3b ascii check");
    assert_eq!(ascii_reject, Data::Boolean(true));

    // Zero-execution `:type` across multi-prompt grammar + actions.
    let ty = sess
        .type_of(r#"Eval.parse.add "1 + 2""#)
        .expect("type_of must replay grammar schemas across type_history");
    assert!(
        ty.to_string().contains("Result") && ty.to_string().contains("Int"),
        "expected Result[Int, String] type, got: {ty}"
    );

    // Inline module grammar persisted across prompts (with `@pub`; private without `@pub` stays hidden).
    sess.eval_str(
        r#"
m = mod do
    @pub { G }
    grammar Private-G do
        token p { 'p' }
    end
    grammar G do
        token num { \d+ }
    end
end
"#,
    )
    .expect("inline mod grammar prompt");

    let mod_res = sess
        .eval_str(
            r#"
actions Mod-Eval for m.G do
    num = ctx -> ctx.text
end
Mod-Eval.parse.num "99"
"#,
        )
        .expect("qualified actions for persisted inline mod");
    assert_eq!(mod_res, Data::label("Ok", Data::string("99")));

    let priv_inline = sess.eval_str(
        r#"
actions Bad-Priv for m.Private-G do
    p = ctx -> ctx.text
end
"#,
    );
    assert!(
        priv_inline.is_err(),
        "private grammar inside inline mod must not be visible across prompts"
    );

    // Inline mod without any `@pub` exports zero grammars.
    sess.eval_str(
        r#"
closed-m = mod do
    grammar Secret do
        token s { 's' }
    end
end
"#,
    )
    .expect("closed inline mod prompt");
    let closed_err = sess.eval_str(
        r#"
actions Bad-Closed for closed-m.Secret do
    s = ctx -> ctx.text
end
"#,
    );
    assert!(
        closed_err.is_err(),
        "inline mod without @pub must not expose grammar schemas"
    );

    // Failed prompt must roll back grammar schemas.
    let failed = sess.eval_str(
        r#"
grammar Rollback-G do
    token a { 'a' }
end
raise :test/boom "rollback"
"#,
    );
    assert!(failed.is_err(), "prompt raising unhandled condition must fail");
    let after_rollback = sess.eval_str(
        r#"
actions Bad for Rollback-G do
    a = ctx -> ctx.text
end
"#,
    );
    assert!(
        after_rollback.is_err(),
        "failed prompt must not persist Rollback-G schema"
    );

    // Shadowing a persisted grammar with a plain value evicts its schema.
    sess.eval_str(
        r#"
grammar temp-g do
    token num { \d+ }
end
"#,
    )
    .expect("define temp-g");
    sess.eval_str("temp-g = 123").expect("shadow temp-g");
    let after_shadow = sess.eval_str(
        r#"
actions Stale for temp-g do
    num = ctx -> ctx.text
end
"#,
    );
    assert!(
        after_shadow.is_err(),
        "shadowing temp-g with an Int must evict its persisted grammar schema"
    );
}

#[test]
fn cross_module_proto_multi_actions_and_macro_export_with_rule_adverbs() {
    // 1. Cross-module `proto`/`multi` `:sym<...>` grammar auto-dispatches in consumer `actions`,
    //    and a macro in the same module auto-qualifies `grammar Expr` via
    //    `collect_module_runtime_exports` even when the consumer does not import `Expr`.
    let expr_mod = mk_mod(
        "expr",
        r#"
@pub { Expr, parse-num }

grammar Expr do
    proto token:a lit { <*> }
    multi token:a lit:sym<int> { \d+ }
    multi token:a lit:sym<word> { <[a..z]>+ }
end

macro parse-num = [s] -> quote do
    grammar-parse-result Expr "lit" $s
end
"#,
    );

    let main_mod = Module::from_parts(
        Source::named(
            r#"
use expr.{ Expr }

actions Eval for Expr do
    lit:sym<int> = ctx -> "int:" ~ ctx.text
    lit:sym<word> = ctx -> "word:" ~ ctx.text
end

(Eval.parse.lit "123", Eval.parse.lit "abc")
"#,
            "main.kk",
        ),
        vec![expr_mod.clone()],
    );

    assert_eq!(
        eval_module(&main_mod),
        Data::tuple(vec![
            Data::label("Ok", Data::string("int:123")),
            Data::label("Ok", Data::string("word:abc")),
        ])
    );

    // Consumer imports ONLY `parse-num` (not `Expr`), testing `expand.rs` adverb skipping.
    let macro_consumer = Module::from_parts(
        Source::named(
            r#"
use expr.{ parse-num }

r1 = parse-num "456"
r2 = parse-num "\u{0664}\u{0665}"
(
    match r1 do
        | Ok (Parse-Node { text, .. }) -> text
        | Err _ -> "err"
    end,
    match r2 do
        | Ok _ -> "ok"
        | Err _ -> "rejected"
    end,
)
"#,
            "main.kk",
        ),
        vec![expr_mod],
    );

    assert_eq!(
        eval_module(&macro_consumer),
        Data::tuple(vec![Data::string("456"), Data::string("rejected")])
    );
}

#[test]
fn grammar_schema_exponential_reexport_bomb_hits_budget_cleanly() {
    // Build a 20-stage exponential doubling chain of module grammar re-exports
    // (`m0` -> `m1` -> ... -> `m20`) and verify the parser's pre-charged schema
    // budget rejects it cleanly instead of exhausting memory.
    let mut src = String::from(
        "m0 = mod do\n    @pub { G }\n    grammar G do\n        token a { 'a' }\n        token b { 'b' }\n    end\nend\n",
    );
    for i in 1..=20 {
        src.push_str(&format!(
            "m{i} = mod do\n    @pub {{ m{p} as left, m{p} as right }}\n    use m{p}\nend\n",
            i = i,
            p = i - 1
        ));
    }
    src.push_str("1\n");
    let err = typecheck_with_prelude(Source::source(&src))
        .expect_err("exponential grammar schema aliasing bomb must hit schema budget");
    assert!(
        err.to_string().contains("budget") || err.to_string().contains("limit"),
        "expected budget error for exponential grammar schema bomb, got: {err}"
    );
}

#[test]
fn chained_assignment_preserves_grammar_and_module_schemas() {
    // In KikkoScript, `pat = rhs` evaluates to `()`, so in right-associative chains
    // `outer = inner = rhs`, `outer = (inner = rhs)`, and `outer = grammar G0 do ... end`,
    // the innermost target (`inner` / `G0`) receives the grammar/module value and schema
    // without being erased or double-charged, while `outer` receives `()` and shadows any
    // prior schema.
    let code = r#"
;; 1. Unparenthesized, parenthesized, and double-parenthesized chained grammar assignments
a = b = grammar do
    token:a num { \d+ }
end
c = (d = grammar do
    token:a num { \d+ }
end)
e = ((f = grammar do
    token:a num { \d+ }
end))

;; 2. Direct parenthesized anonymous grammar and named grammar in assignment RHS
g-paren = ((grammar do
    token:a num { \d+ }
end))
g-outer = grammar G0 do
    token num { \d+ }
end

;; 3. Chained inline module assignments (unparenthesized and parenthesized)
m1 = m2 = mod do
    @pub { G }
    grammar G do
        token:a num { \d+ }
    end
end
m3 = (m4 = mod do
    @pub { G }
    grammar G do
        token:a num { \d+ }
    end
end)

;; 4. Chained alias of existing grammar and module
h1 = h2 = b
h3 = (h4 = b)
k1 = (k2 = m2)

actions Act-B for b do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-D for d do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-F for f do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-Gp for g-paren do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-G0 for G0 do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-M2 for m2.G do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-M4 for m4.G do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-H2 for h2 do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-H4 for h4 do num = ctx -> unwrap-or 0 (parse-int ctx.text) end
actions Act-K2 for k2.G do num = ctx -> unwrap-or 0 (parse-int ctx.text) end

ascii-rejected = match Act-D.parse.num "\u{0664}\u{0662}" do
    | Ok _ -> false
    | Err _ -> true
end

(
    a,
    c,
    e,
    g-outer,
    m1,
    m3,
    h1,
    h3,
    k1,
    Act-B.parse.num "1",
    Act-D.parse.num "2",
    Act-F.parse.num "3",
    Act-Gp.parse.num "4",
    Act-G0.parse.num "5",
    Act-M2.parse.num "6",
    Act-M4.parse.num "7",
    Act-H2.parse.num "8",
    Act-H4.parse.num "9",
    Act-K2.parse.num "10",
    ascii-rejected,
)
"#;
    let out = eval_script(code);
    let mut expected: Vec<Data> = vec![Data::Unit; 9];
    expected.extend((1..=10).map(|n| Data::label("Ok", Data::Integer(n))));
    expected.push(Data::Boolean(true));
    assert_eq!(out, Data::tuple(expected));

    // Outer target `a` of `a = b = grammar ...` receives `()` (not a grammar), so
    // `actions` referencing `a` must be rejected at parse time rather than mis-resolving.
    let bad_outer_chain = typecheck_with_prelude(Source::source(
        r#"
grammar a do token num { \d+ } end
a = b = grammar do token num { \d+ } end
actions Bad for a do num = ctx -> ctx.text end
Bad.parse.num "1"
"#,
    ));
    assert!(
        bad_outer_chain.is_err(),
        "outer target a in `a = b = grammar` receives () and must shadow prior grammar a"
    );

    // Chained non-grammar assignment shadows both outer and inner targets cleanly.
    let shadow_outer = typecheck_with_prelude(Source::source(
        r#"
grammar x do token a { 'a' } end
grammar y do token a { 'a' } end
x = (y = 42)
actions Bad for x do a = ctx -> ctx.text end
Bad.parse.a "a"
"#,
    ));
    assert!(
        shadow_outer.is_err(),
        "outer target x of chained non-grammar assign must be shadowed"
    );
    let shadow_inner = typecheck_with_prelude(Source::source(
        r#"
grammar x do token a { 'a' } end
grammar y do token a { 'a' } end
x = (y = 42)
actions Bad for y do a = ctx -> ctx.text end
Bad.parse.a "a"
"#,
    ));
    assert!(
        shadow_inner.is_err(),
        "inner target y of chained non-grammar assign must be shadowed"
    );
}

#[test]
fn single_expression_lambda_if_match_and_fn_clause_lexical_schema_scoping() {
    // 1. Single-expression lambda must not leak inner grammar outward.
    let leak_lambda = typecheck_with_prelude(Source::source(
        r#"
f = x -> (grammar H do token a { 'a' } end)
actions Bad for H do
    a = ctx -> ctx.text
end
Bad.parse.a "a"
"#,
    ));
    assert!(
        leak_lambda.is_err(),
        "grammar declared inside single-expression lambda must not leak"
    );

    // 2. Single-arg and curried multi-arg lambda parameters shadow outer grammar.
    let shadow_lambda_single = typecheck_with_prelude(Source::source(
        r#"
grammar g do token a { 'a' } end
f = g -> (actions Bad for g do a = ctx -> ctx.text end)
f 1
"#,
    ));
    assert!(
        shadow_lambda_single.is_err(),
        "lambda parameter g must shadow outer grammar g"
    );

    let shadow_lambda_curried = typecheck_with_prelude(Source::source(
        r#"
grammar g do token a { 'a' } end
f = x -> g -> (actions Bad for g do a = ctx -> ctx.text end)
f 1 2
"#,
    ));
    assert!(
        shadow_lambda_curried.is_err(),
        "second parameter g in chained lambda must shadow outer grammar g"
    );

    // 3. Single-expression `if` then/else branches must not leak inner grammar outward.
    let leak_if_then = typecheck_with_prelude(Source::source(
        r#"
_ = if true do grammar H do token a { 'a' } end else () end
actions Bad for H do a = ctx -> ctx.text end
Bad.parse.a "a"
"#,
    ));
    assert!(
        leak_if_then.is_err(),
        "grammar declared inside single-expression if-then branch must not leak"
    );

    let leak_if_else = typecheck_with_prelude(Source::source(
        r#"
_ = if false do () else grammar H do token a { 'a' } end end
actions Bad for H do a = ctx -> ctx.text end
Bad.parse.a "a"
"#,
    ));
    assert!(
        leak_if_else.is_err(),
        "grammar declared inside single-expression if-else branch must not leak"
    );

    // 4. Single-expression `match` arm must not leak inner grammar outward,
    //    and `match` arm pattern `g` (unguarded and guarded) must shadow outer `g`.
    let leak_match = typecheck_with_prelude(Source::source(
        r#"
_ = match 1 do
    | 1 -> grammar H do token a { 'a' } end
    | _ -> ()
end
actions Bad for H do a = ctx -> ctx.text end
Bad.parse.a "a"
"#,
    ));
    assert!(
        leak_match.is_err(),
        "grammar declared inside single-expression match arm must not leak"
    );

    let shadow_match = typecheck_with_prelude(Source::source(
        r#"
grammar g do token a { 'a' } end
_ = match 1 do
    | g -> actions Bad for g do a = ctx -> ctx.text end
end
1
"#,
    ));
    assert!(
        shadow_match.is_err(),
        "match arm pattern g must shadow outer grammar g"
    );

    let shadow_match_guarded = typecheck_with_prelude(Source::source(
        r#"
grammar g do token a { 'a' } end
_ = match 1 do
    | g if g == 1 -> actions Bad for g do a = ctx -> ctx.text end
    | _ -> ()
end
1
"#,
    ));
    assert!(
        shadow_match_guarded.is_err(),
        "guarded match arm pattern g must shadow outer grammar g"
    );

    // 5. Function clause body does not leak inner grammar and param shadows outer grammar.
    let leak_fn_clause = typecheck_with_prelude(Source::source(
        r#"
make x = grammar H do token a { 'a' } end
actions Bad for H do a = ctx -> ctx.text end
Bad.parse.a "a"
"#,
    ));
    assert!(
        leak_fn_clause.is_err(),
        "grammar declared in function clause body must not leak"
    );

    let shadow_fn_clause = typecheck_with_prelude(Source::source(
        r#"
grammar g do token a { 'a' } end
use-g g = actions Bad for g do a = ctx -> ctx.text end
use-g 1
"#,
    ));
    assert!(
        shadow_fn_clause.is_err(),
        "function clause parameter g must shadow outer grammar g"
    );

    // 6. Outer grammar `g` remains cleanly restored after lambda, single-expression if,
    //    and match arms shadow `g` locally.
    let restored = eval_script(
        r#"
grammar g do
    token:a num { \d+ }
end

f = g -> g + 1
_ = if true do g = 10 else g = 20 end
r = match 2 do
    | 1 -> (g -> g) 0
    | g if g == 1 -> g
    | _ -> do
        actions In-Arm for g do
            num = ctx -> unwrap-or 0 (parse-int ctx.text)
        end
        match In-Arm.parse.num "9" do
            | Ok n -> n
            | Err _ -> 0
        end
    end
end

actions After for g do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
end

(f 41, r, After.parse.num "7")
"#,
    );
    assert_eq!(
        restored,
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(9),
            Data::label("Ok", Data::Integer(7)),
        ])
    );
}

#[test]
fn session_decl_sources_replay_survives_grammar_shadowing_and_redefinition() {
    let mut sess = Session::with_prelude().expect("prelude session");

    // Prompt 1: define grammar `g`.
    sess.eval_str(
        r#"
grammar g do
    token:a num { \d+ }
end
"#,
    )
    .expect("prompt 1 grammar g");

    // Prompt 2: commit a `decl_sources` entry (trait + actions referencing g).
    sess.eval_str(
        r#"
trait Tag[a] = do
    tag :: a -> String
end

actions Eval for g do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
end
"#,
    )
    .expect("prompt 2 trait and actions for g");

    // Prompt 3: shadow `g` with an Int (evicts `g` from live `env_grammar_schemas`).
    sess.eval_str("g = 42").expect("prompt 3 shadow g");

    // Prompt 4: subsequent prompts replaying `decl_sources` must succeed cleanly
    // without failing with `Unknown grammar g`.
    let res = sess
        .eval_str(
            r#"
impl Tag for Int do
    tag n = "int:" ~ to-string n
end

(tag g, Eval.parse.num "123")
"#,
        )
        .expect("prompt 4 must replay decl_sources with defining-site grammar snapshot");
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::string("int:42"),
            Data::label("Ok", Data::Integer(123)),
        ])
    );

    // Prompt 5: redefine `g` with a completely different rule set (no `num` rule).
    sess.eval_str(
        r#"
grammar g do
    token word { <[a..z]>+ }
end
"#,
    )
    .expect("prompt 5 redefine g with word rule");

    // Prompt 6: both old `Eval` (from defining-site `g`) and new `actions` for
    // the redefined `g` work simultaneously, and `:type` works cleanly too.
    let res2 = sess
        .eval_str(
            r#"
actions Word-Eval for g do
    word = ctx -> ctx.text
end

(Eval.parse.num "77", Word-Eval.parse.word "hello")
"#,
        )
        .expect("prompt 6 must succeed after g redefinition");
    assert_eq!(
        res2,
        Data::tuple(vec![
            Data::label("Ok", Data::Integer(77)),
            Data::label("Ok", Data::string("hello")),
        ])
    );

    let ty = sess
        .type_of(r#"Word-Eval.parse.word "ok""#)
        .expect("type_of after grammar shadowing and redefinition must succeed");
    assert!(
        ty.to_string().contains("Result") && ty.to_string().contains("String"),
        "expected Result[String, String], got: {ty}"
    );
}

#[test]
fn session_aggregate_grammar_schema_cost_cap_and_monolithic_sibling_budget() {
    // Build a flat grammar with 56 rules (small 56-field record type) whose static
    // `RuleSchema` cost is ~54,560 units (55 rules * 30 long named subrule aliases),
    // well below a single prompt/module's 262,144 parser budget.
    let pad: String = "x".repeat(960);
    let mut heavy_rule_body = String::new();
    for a in 0..30 {
        if a > 0 {
            heavy_rule_body.push_str(" | ");
        }
        heavy_rule_body.push_str(&format!("$<a{a}_{pad}>=<base>"));
    }
    let make_heavy_grammar = |name: &str| -> String {
        let mut s = format!("grammar {name} do\n    token base {{ 'a' }}\n");
        for r in 0..55 {
            s.push_str(&format!("    token r{r} {{ {heavy_rule_body} }}\n"));
        }
        s.push_str("end\n");
        s
    };

    // 1. Aggregate Session grammar schema cost cap (`MAX_SESSION_GRAMMAR_SCHEMA_COST`):
    //    11 prompts * ~54k > 524,288, well below the 512-entry count cap.
    let mut sess = Session::with_prelude().expect("prelude session");
    for i in 0..11 {
        let prompt = make_heavy_grammar(&format!("g{i}"));
        sess.eval_str(&prompt)
            .unwrap_or_else(|e| panic!("heavy grammar prompt {i} must evaluate: {e}"));
    }

    // Early prompt `g0` was persisted within the aggregate cost cap.
    let ok_g0 = sess
        .eval_str(
            r#"
actions A0 for g0 do
    base = ctx -> ctx.text
end
A0.parse.base "a"
"#,
        )
        .expect("early persisted grammar g0 must remain usable by actions");
    assert_eq!(ok_g0, Data::label("Ok", Data::string("a")));

    // Excess prompt `g10` exceeded aggregate cost cap and was not persisted in schema cache
    // (even though `g10` itself is present in `sess.values()`).
    assert!(
        sess.values().contains_key("g10"),
        "g10 value must still be evaluated and bound"
    );
    let capped_g10 = sess.eval_str(
        r#"
actions A10 for g10 do
    base = ctx -> ctx.text
end
"#,
    );
    assert!(
        capped_g10.is_err(),
        "g10 schema must be capped by MAX_SESSION_GRAMMAR_SCHEMA_COST"
    );

    // Shadowing earlier grammars reclaims aggregate cost budget so a fresh grammar persists.
    sess.eval_str("g0 = 0\ng1 = 0\ng2 = 0\n")
        .expect("shadowing g0..g2 must succeed");
    sess.eval_str(&make_heavy_grammar("g-fresh"))
        .expect("g-fresh must evaluate after reclaiming schema cost");
    let ok_fresh = sess
        .eval_str(
            r#"
actions Af for g-fresh do
    base = ctx -> ctx.text
end
Af.parse.base "a"
"#,
        )
        .expect("g-fresh must persist after reclaiming aggregate session schema cost");
    assert_eq!(ok_fresh, Data::label("Ok", Data::string("a")));

    // 2. Shared `MAX_GRAMMAR_SCHEMA_BUDGET` across sibling modules in monolithic
    //    `build_module_block_inner` (matching separate compilation).
    let sibling_src = format!("@pub {{ G }}\n{}", make_heavy_grammar("G"));
    let siblings_small: Vec<Module> = (0..2)
        .map(|i| mk_mod(&format!("s{i}"), &sibling_src))
        .collect();
    let tree_small = Module::from_parts(Source::named("use s0\n1\n", "main.kk"), siblings_small);
    assert!(
        kikkoscript::typecheck_module_tree(&tree_small).is_ok(),
        "2 sibling modules within shared budget must succeed in monolithic compilation"
    );

    let siblings_over: Vec<Module> = (0..6)
        .map(|i| mk_mod(&format!("s{i}"), &sibling_src))
        .collect();
    let tree_over = Module::from_parts(Source::named("use s0\n1\n", "main.kk"), siblings_over);
    let err_mono = kikkoscript::typecheck_module_tree(&tree_over)
        .expect_err("6 heavy sibling modules must exceed shared MAX_GRAMMAR_SCHEMA_BUDGET in monolithic compilation");
    assert!(
        err_mono.to_string().contains("budget") || err_mono.to_string().contains("limit"),
        "expected grammar schema budget error in monolithic build, got: {err_mono}"
    );
    let err_sep = typecheck_module_with_prelude(&tree_over)
        .expect_err("6 heavy sibling modules must also exceed shared MAX_GRAMMAR_SCHEMA_BUDGET in separate compilation");
    assert!(
        err_sep.to_string().contains("budget") || err_sep.to_string().contains("limit"),
        "expected grammar schema budget error in separate build, got: {err_sep}"
    );
}

