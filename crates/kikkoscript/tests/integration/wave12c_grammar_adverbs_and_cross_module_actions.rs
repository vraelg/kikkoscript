//! Wave 12C / 12E (`KK-P2-02`) integration tests:
//! - Declarative grammar-level `flags #{:a}` / `flags #{:a, :i}`, in-body `:a`/`:!a`/`:i`/`:!i`/`:!s`
//!   modifiers, standalone `/:a .../` literals, and clean rejection of retired
//!   `grammar:a`, `token:a`, `rule:a`, `regex:a`, `proto token:a`, `rx:a{...}` syntax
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
;; ASCII-only grammar rules via declarative `flags #{:a}` (including custom `token ws`)
grammar Ascii-Tokens do
    flags #{:a}
    token ws { \s* }
    token num { \d+ }
    token word { \w+ }
    rule pair { <num> <word> }
    regex spaced { \s+ }
    proto token lit { <*> }
    multi token lit:sym<digits> { \d+ }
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
    // 1. Anonymous `grammar do ... end` with `flags #{:a}` works directly and with `actions`.
    let anon_code = r#"
g = grammar do
    flags #{:a}
    token num { \d+ }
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

    // 2. Combined `flags #{:a, :i}` enables ASCII mode and case-insensitivity across rules.
    let chained_code = r#"
grammar Header do
    flags #{:a, :i}
    token kw { 'hello' }
    token num { \d+ }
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

    // 3. Retired syntax (`grammar:a`, `token:a`, `rule:a`, `regex:a`, `proto token:a`,
    //    `rx:a{...}`) fails cleanly with zero migration hints.
    for bad_src in [
        "grammar:a Calc do\n    token num { \\d+ }\nend\n1\n",
        "grammar:a Calc do\n    token x { 'a' }\nend\n1\n",
        "grammar:a:i Header do\n    token kw { 'hello' }\nend\n1\n",
        "g = grammar:a do\n    token num { \\d+ }\nend\n1\n",
        "grammar:bogus Bad do\n    token x { 'a' }\nend\n1\n",
        "grammar :a Bad do\n    token x { 'a' }\nend\n1\n",
        "grammar Bad do\n    token:a num { \\d+ }\nend\n1\n",
        "grammar Bad do\n    token:a num { '1' }\nend\n1\n",
        "grammar Bad do\n    rule:a top { '1' }\nend\n1\n",
        "grammar Bad do\n    regex:a sp { '1' }\nend\n1\n",
        "grammar Bad do\n    proto token:a lit { <*> }\nend\n1\n",
        "grammar Bad do\n    proto token:a lit { '1' }\nend\n1\n",
        "grammar Bad do\n    proto token lit { <*> }\n    multi token:a lit:sym<d> { \\d+ }\nend\n1\n",
        "x = rx:a{ 'hello' }\nx\n",
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err("retired grammar/regex adverb syntax must be rejected");
        let msg = err.to_string();
        assert!(!msg.is_empty(), "expected diagnostic for rejected syntax: {bad_src}");
        let lower = msg.to_lowercase();
        for forbidden in ["deprecated", "removed", "migrated", "instead"] {
            assert!(
                !lower.contains(forbidden),
                "unexpected migration hint `{forbidden}` in diagnostic for `{bad_src}`: {msg}"
            );
        }
        // Check the diagnostic message text (excluding echoed source-snippet lines `N | ...`)
        // to confirm zero migration hints referencing retired syntax.
        let diag_only: String = lower
            .lines()
            .filter(|line| !line.contains(" | "))
            .collect::<Vec<_>>()
            .join("\n");
        for forbidden in ["token:a", "rule:a", "regex:a", "rx:a", "grammar:a"] {
            assert!(
                !diag_only.contains(forbidden),
                "unexpected retired-syntax hint `{forbidden}` in diagnostic message for `{bad_src}`: {msg}"
            );
        }
    }

    // 4. Invalid `flags #{...}` directives fail at compile time with crisp errors.
    for (bad_src, expected_sub) in [
        ("grammar Bad do\n    flags #{:bogus}\n    token x { 'a' }\nend\n1\n", "bogus"),
        ("grammar Bad do\n    flags #{:a, :a}\n    token x { 'a' }\nend\n1\n", "Duplicate"),
        ("grammar Bad do\n    flags #{:a, :ascii}\n    token x { 'a' }\nend\n1\n", "Duplicate"),
        ("grammar Bad do\n    flags #{:i, :ignorecase}\n    token x { 'a' }\nend\n1\n", "Duplicate"),
        ("grammar Bad do\n    flags #{:s}\n    token x { 'a' }\nend\n1\n", "Rule-kind"),
        ("grammar Bad do\n    flags #{:r}\n    token x { 'a' }\nend\n1\n", "Rule-kind"),
        ("grammar Bad do\n    flags #{:ns/a}\n    token x { 'a' }\nend\n1\n", "Namespaced"),
        ("grammar Bad do\n    flags #{:a}\n    flags #{:i}\n    token x { 'a' }\nend\n1\n", "Duplicate"),
        ("grammar Bad do\n    token x { 'a' }\n    flags #{:a}\nend\n1\n", "before any rule"),
        ("grammar Bad do\n    flags :a\n    token x { 'a' }\nend\n1\n", "set literal"),
        ("grammar Bad do\n    flags #{1}\n    token x { 'a' }\nend\n1\n", "bare flag keyword"),
        ("grammar Bad do\n    flags #{:a :i}\n    token x { 'a' }\nend\n1\n", "Expected `,`"),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err(&format!("invalid flags directive must be rejected: {bad_src}"));
        let msg = err.to_string();
        assert!(
            msg.contains(expected_sub),
            "expected `{expected_sub}` in diagnostic for `{bad_src}`, got: {msg}"
        );
    }

    // 5. Formatter idempotency for grammar flags, in-body modifiers, standalone `/:a .../` and dotted actions.
    let fmt_src = "\
grammar Calc do
    flags #{:a}
    token num { \\d+ }
    token text { :!a \\w+ }
    rule sum { <num> '+' <num> }
end

grammar Kw do
    flags #{:a, :i}
    token kw { 'ok' }
end

anon = grammar do
    token x { :a \\w+ }
end

sha-re = /:a ^ <[0..9a..f]> ** 64 $ /

actions Eval for calc.Calc do
    num = ctx -> ctx.text
end
";
    let once = format_source(fmt_src).expect("format grammar flags");
    let twice = format_source(&once).expect("reformat grammar flags");
    assert_eq!(once, fmt_src, "canonical grammar flag source must format verbatim");
    assert_eq!(once, twice, "formatting must be idempotent");
}

#[test]
fn cross_module_actions_import_forms_and_cache_hits() {
    let calc = mk_mod(
        "calc",
        r#"
@pub { Calc }

grammar Calc do
    flags #{:a}
    token num { \d+ }
    rule expr { <num> '+' <num> }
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
    flags #{:a}
    token num { \d+ }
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

inner = module do
    @pub { Calc }

    grammar Hidden do
        token h { 'h' }
    end

    grammar Calc do
        flags #{:a}
        token num { \d+ }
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
    flags #{:a}
    ..pkg.inner.Calc
    rule pair { <num> ':' <num> }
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
    flags #{:a}
    token num { \d+ }
    rule add { <num> '+' <num> }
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
m = module do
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
closed-m = module do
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
    flags #{:a}
    proto token lit { <*> }
    multi token lit:sym<int> { \d+ }
    multi token lit:sym<word> { <[a..z]>+ }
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
        "m0 = module do\n    @pub { G }\n    grammar G do\n        token a { 'a' }\n        token b { 'b' }\n    end\nend\n",
    );
    for i in 1..=20 {
        src.push_str(&format!(
            "m{i} = module do\n    @pub {{ m{p} as left, m{p} as right }}\n    use m{p}\nend\n",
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
    flags #{:a}
    token num { \d+ }
end
c = (d = grammar do
    flags #{:a}
    token num { \d+ }
end)
e = ((f = grammar do
    flags #{:a}
    token num { \d+ }
end))

;; 2. Direct parenthesized anonymous grammar and named grammar in assignment RHS
g-paren = ((grammar do
    flags #{:a}
    token num { \d+ }
end))
g-outer = grammar G0 do
    token num { \d+ }
end

;; 3. Chained inline module assignments (unparenthesized and parenthesized)
m1 = m2 = module do
    @pub { G }
    grammar G do
        flags #{:a}
        token num { \d+ }
    end
end
m3 = (m4 = module do
    @pub { G }
    grammar G do
        flags #{:a}
        token num { \d+ }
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
    flags #{:a}
    token num { \d+ }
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
    flags #{:a}
    token num { \d+ }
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

#[test]
fn wave12e_declarative_grammar_flags_in_body_modifiers_spread_macros_and_kkb_roundtrip() {
    use kikkoscript::{Host, HostBytecode};

    // 1-5 & 7. Comprehensive end-to-end semantics:
    //   - `flags #{:a}` applying uniformly to custom `token ws`, `token`, `rule`, `regex`, `proto`, `multi`
    //   - `flags #{:a, :i}`, empty `flags #{}`, multiline `flags #{ :a\n :i }`, and `#_` inside `flags #{...}`
    //   - Rule-local `{ :!a ... }` opt-out inside `flags #{:a}` (including UTF-8 NFD combining marks)
    //   - Rule-local `{ :a ... }` opt-in inside default Unicode grammar
    //   - Sub-expression `[:a ...]` / `[:!a ...]`, mid-sequence `{ 'a' :i 'b' }`, per-branch
    //     `{ :a 'x' | :!a 'y' }` and `{ 'x' | :a 'y' }`, `(:i 'a' | 'b')`, and `rule` + `:!s`
    //   - `..Base` spread preserving each grammar's own compiled lexical flags in both directions
    //   - Standalone `/:a ^ <[0..9a..f]> ** 64 $ /` and `/:!a .../`
    //   - Contextual `flags`: `flags = 42` outside a grammar, `token flags { 'ok' }` inside a grammar,
    //     `#_#_ flags #{:a}` ignored, and local `macro flags` / `macro token` NOT hijacking grammar bodies
    //     while macros inside `..Base` spreads still expand normally.
    let code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

;; Ordinary variable `flags` outside a grammar works normally.
flags = 42

;; Local macros named `flags` and `token` must NOT hijack grammar declarations,
;; while `pick-base` inside `..` spread expressions MUST still expand normally.
macro flags = [x] -> quote do 999 end
macro token = [x] -> quote do 888 end
macro pick-base = [g] -> g

grammar Ascii-Base do
    flags #{ #_ :bogus, :a }
    token ws { \s* }
    token base-num { \d+ }
    token flags { 'ok' }
    token prose { :!a <alpha>+ }
    token decomposed-e { :!a 'é' }
    rule pair { <base-num> <prose> }
    rule tight { :!s 'a' 'b' }
    token mid-ci { 'foo' :i 'bar' 'baz' }
    token branch-mix { :a 'x' \d+ | :!a 'y' \d+ }
    token cap-ci { (:i 'a' | 'b') }
end

grammar Unicode-Base do
    flags #{}
    token uni-num { \d+ }
    token ascii-optin { :a \d+ }
    token sub-ascii { [:a \d+] }
    token sub-branch { 'p' \d+ | :a 'q' \d+ }
end

;; `..Base` before `flags #{:a}`: child rules are `:a`, inherited `uni-num` stays Unicode.
grammar Ascii-Child-After do
    ..(pick-base Unicode-Base)
    flags #{:a}
    token child-num { \d+ }
end

;; `..Base` after `flags #{:a}`: same lexical preservation.
grammar Ascii-Child-Before do
    flags #{:a}
    ..Unicode-Base
    token child-num { \d+ }
end

;; Non-`:a` child spreading `flags #{:a}` base: child rules stay Unicode, inherited `base-num` stays `:a`.
grammar Unicode-Child do
    ..Ascii-Base
    token child-num { \d+ }
end

;; Multiline combined `flags #{ :a, :i }` + `#_#_ flags #{:a}` ignored in Unicode grammar.
grammar Multi-Flags do
    flags #{
        :a
        :i
    }
    token kw { 'hello' }
    token num { \d+ }
end

grammar Discarded-Flags do
    #_#_ flags #{:a}
    token num { \d+ }
end

;; Standalone `/:a .../` and `/:!a .../` literals.
sha256-re = /:a ^ <[0..9a..f]> ** 64 $ /
uni-re = /:!a ^ \d+ $ /
good-sha = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
short-sha = "0123456789abcdef"
uni-sha = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde\u{0660}"

(
    flags,
    is-ok (grammar-parse-result Ascii-Base "flags" "ok"),
    ;; `flags #{:a}` applied to custom `token ws` (NBSP rejected between tokens)
    is-ok (grammar-parse-result Ascii-Base "pair" "12 café"),
    is-ok (grammar-parse-result Ascii-Base "pair" "12\u{00A0}café"),
    ;; `{ :!a ... }` opt-out matches NFC/NFD combining mark `e\u{0301}`
    is-ok (grammar-parse-result Ascii-Base "decomposed-e" "e\u{0301}"),
    ;; `rule` + `:!s` disables sigspace
    is-ok (grammar-parse-result Ascii-Base "tight" "ab"),
    is-ok (grammar-parse-result Ascii-Base "tight" "a b"),
    ;; Mid-sequence `:i`, per-branch `:a`/`:!a`, and `(:i 'a' | 'b')`
    is-ok (grammar-parse-result Ascii-Base "mid-ci" "fooBARBAZ"),
    is-ok (grammar-parse-result Ascii-Base "mid-ci" "FOOBARBAZ"),
    is-ok (grammar-parse-result Ascii-Base "branch-mix" "x\u{0661}"),
    is-ok (grammar-parse-result Ascii-Base "branch-mix" "y\u{0661}"),
    is-ok (grammar-parse-result Ascii-Base "cap-ci" "B"),
    ;; `{ :a ... }` opt-in and `[:a ...]` inside Unicode grammar
    is-ok (grammar-parse-result Unicode-Base "ascii-optin" "\u{0661}"),
    is-ok (grammar-parse-result Unicode-Base "sub-ascii" "\u{0661}"),
    is-ok (grammar-parse-result Unicode-Base "sub-branch" "p\u{0661}"),
    is-ok (grammar-parse-result Unicode-Base "sub-branch" "q\u{0661}"),
    ;; `..Base` preserves each grammar's own lexical flags in both directions
    is-ok (grammar-parse-result Ascii-Child-After "uni-num" "\u{0661}"),
    is-ok (grammar-parse-result Ascii-Child-After "child-num" "\u{0661}"),
    is-ok (grammar-parse-result Ascii-Child-Before "uni-num" "\u{0661}"),
    is-ok (grammar-parse-result Ascii-Child-Before "child-num" "\u{0661}"),
    is-ok (grammar-parse-result Unicode-Child "base-num" "\u{0661}"),
    is-ok (grammar-parse-result Unicode-Child "child-num" "\u{0661}"),
    ;; Multiline `flags #{:a\n :i}` and discarded `#_#_ flags #{:a}`
    is-ok (grammar-parse-result Multi-Flags "kw" "HeLLo"),
    is-ok (grammar-parse-result Multi-Flags "num" "\u{0661}"),
    is-ok (grammar-parse-result Discarded-Flags "num" "\u{0661}"),
    ;; Standalone `/:a .../` and `/:!a .../`
    is-some (regex-match sha256-re good-sha),
    is-some (regex-match sha256-re short-sha),
    is-some (regex-match sha256-re uni-sha),
    is-some (regex-match uni-re "\u{0661}\u{0662}"),
)
"#;
    let out = eval_script(code);
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );

    // 6. Empty grammar with only `flags #{:a}` and no rules/spreads is rejected.
    let empty_flags_err = typecheck_with_prelude(Source::source(
        "grammar Only-Flags do\n    flags #{:a}\nend\n1\n",
    ))
    .expect_err("grammar with only flags and no rules must fail");
    assert!(
        empty_flags_err.to_string().contains("at least one rule"),
        "got: {empty_flags_err}"
    );

    // 8. `.kkb` v2 untrusted round-trip preserves `flags #{:a}`, `{ :!a ... }` opt-out,
    //    and standalone `/:a .../` without wire-format changes.
    let kkb_src = r#"
grammar Rt-G do
    flags #{:a}
    token ascii-num { \d+ }
    token uni-prose { :!a 'é' }
    token mix { :a 'x' \d+ | :!a 'y' \d+ }
end
sha-re = /:a ^ <[0..9a..f]> ** 64 $ /
ok-of = r -> match r do | Ok _ -> true | Err _ -> false end
good-sha = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
(
    ok-of (grammar-parse-result Rt-G "ascii-num" "123"),
    ok-of (grammar-parse-result Rt-G "ascii-num" "\u{0661}\u{0662}"),
    ok-of (grammar-parse-result Rt-G "uni-prose" "e\u{0301}"),
    ok-of (grammar-parse-result Rt-G "mix" "x\u{0661}"),
    ok-of (grammar-parse-result Rt-G "mix" "y\u{0661}"),
    is-some (regex-match sha-re good-sha),
    is-some (regex-match sha-re "zzzz"),
)
"#;
    let host = Host::sandbox(2_000_000);
    let bc = host
        .compile_bytecode(Source::source(kkb_src))
        .expect("compile .kkb v2 round-trip script");
    let bytes = bc.to_bytes().expect("encode .kkb v2 bytes");
    let reloaded =
        HostBytecode::from_bytes_untrusted(&bytes).expect("decode untrusted .kkb v2 bytes");
    let mut run_host = Host::sandbox(2_000_000);
    let rt_out = run_host
        .run_bytecode(reloaded)
        .expect("run reloaded .kkb v2 bytecode");
    assert_eq!(
        rt_out,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );
}

#[test]
fn wave12e_pass2_grammar_flags_edge_cases_isolation_and_diagnostics() {
    // 1. Valid `flags` spacing, Unicode horizontal whitespace, complex `#_` discards
    //    delegated to `Reader`, leading `#_ 1 flags #{:a}`, trailing `; comment\n`,
    //    nested anonymous grammars (both isolation directions), `.. (...)` delimiter-depth
    //    isolation, and `grammar` inside a map/record with `end = 1` (`curly_depth` balance).
    let code = format!(
        r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

;; Zero spaces between `flags` and `#{{...}}`
grammar No-Space do
    flags#{{:a}}
    token num {{ \d+ }}
end

;; Unicode NBSP (`\u{{00A0}}`) between `flags` and `#{{...}}`
grammar Nbsp-Space do
    flags{nbsp}#{{:a}}
    token num {{ \d+ }}
end

;; Complex `#_` discarded forms inside `flags #{{...}}` matching `Reader` 100%
grammar Discard-Complex do
    flags #{{
        #_ {{ do = 1 }},
        #_ {{ end = 1 }},
        #_ (if true do 1 else if false do 2 else 3 end),
        #_ (if true do 1 else do 2 end end),
        #_ Foo {{ a = 1 }},
        #_ obj.field,
        #_ @pub {{ x }},
        :a
    }}
    token num {{ \d+ }}
end

;; Completed leading `#_ 1` before `flags #{{:a}}` and `; comment\n` after `flags #{{:a}}`
grammar Leading-Discard-And-Comment do
    #_ 1 flags #{{:a}} ;; trailing comment
    token num {{ \d+ }}
end

;; `#_ #_\n flags #{{:a}}` discards across newline and does NOT apply `:a`
grammar Multiline-Discarded-Flags do
    #_ #_
    flags #{{:a}}
    token num {{ \d+ }}
end

;; Comment containing closing brace inside `flags #{{...}}`
grammar Comment-Brace do
    flags #{{ ;; }}
        :a
    }}
    token num {{ \d+ }}
end

;; Nested anonymous grammar: inner `:a` isolated from outer `y`
outer-uni = grammar do
    .. (grammar do
        flags #{{:a}}
        token x {{ \d+ }}
    end)
    token y {{ \d+ }}
end

;; Reverse direction: outer `:a` isolated from inner `x`
outer-ascii = grammar do
    flags #{{:a}}
    .. (grammar do
        token x {{ \d+ }}
    end)
    token y {{ \d+ }}
end

;; `flags #{{:a}}` inside a parenthesized `.. (...)` spread expression must NOT trigger
;; grammar-level flags on the enclosing grammar
plain-base = grammar do
    token z {{ \d+ }}
end
keep-base = _ -> _ -> plain-base
flags = _ -> 1
paren-spread = grammar do
    .. (keep-base
        flags #{{:a}})
    token y {{ \d+ }}
end

;; `grammar` inside a nominal record with `flags #{{:a}}` and sibling `end = 1` field
;; verifying `curly_depth` stays balanced across `Delim::Set`
record Gram-Wrap = {{
    g :: {{ x :: Regex }},
    end :: Int,
}}
rec-with-grammar = Gram-Wrap {{
    g = grammar do
        flags #{{:a}}
        token x {{ \d+ }}
    end,
    end = 1
}}

;; Lookaround leading modifiers (`<?before :a \d+ | \w+>`) inside default Unicode grammar
grammar Look-G do
    token la {{ <?before :a \d+ | \w+> .+ }}
    token nla {{ <!before :a \d+ | \w+> .+ }}
    token sig-on {{ 'a' :s 'b' 'c' }}
    rule sig-toggle {{ 'a' :i 'b' :!i 'c' }}
end

(
    is-ok (grammar-parse-result No-Space "num" "12"),
    is-ok (grammar-parse-result No-Space "num" "\u{{0661}}\u{{0662}}"),
    is-ok (grammar-parse-result Nbsp-Space "num" "12"),
    is-ok (grammar-parse-result Nbsp-Space "num" "\u{{0661}}\u{{0662}}"),
    is-ok (grammar-parse-result Discard-Complex "num" "12"),
    is-ok (grammar-parse-result Discard-Complex "num" "\u{{0661}}\u{{0662}}"),
    is-ok (grammar-parse-result Leading-Discard-And-Comment "num" "12"),
    is-ok (grammar-parse-result Leading-Discard-And-Comment "num" "\u{{0661}}\u{{0662}}"),
    is-ok (grammar-parse-result Multiline-Discarded-Flags "num" "\u{{0661}}\u{{0662}}"),
    is-ok (grammar-parse-result Comment-Brace "num" "12"),
    is-ok (grammar-parse-result Comment-Brace "num" "\u{{0661}}\u{{0662}}"),
    is-ok (grammar-parse-result outer-uni "x" "\u{{0661}}"),
    is-ok (grammar-parse-result outer-uni "y" "\u{{0661}}"),
    is-ok (grammar-parse-result outer-ascii "x" "\u{{0661}}"),
    is-ok (grammar-parse-result outer-ascii "y" "\u{{0661}}"),
    is-ok (grammar-parse-result paren-spread "y" "\u{{0661}}"),
    rec-with-grammar.end,
    is-ok (grammar-parse-result rec-with-grammar.g "x" "99"),
    is-ok (grammar-parse-result rec-with-grammar.g "x" "\u{{0669}}"),
    is-ok (grammar-parse-result Look-G "la" "abc"),
    is-ok (grammar-parse-result Look-G "la" "привет"),
    is-ok (grammar-parse-result Look-G "la" "\u{{0661}}"),
    is-ok (grammar-parse-result Look-G "nla" "привет"),
    is-ok (grammar-parse-result Look-G "nla" "abc"),
    is-ok (grammar-parse-result Look-G "sig-on" "a b c"),
    is-ok (grammar-parse-result Look-G "sig-on" "ab c"),
    is-ok (grammar-parse-result Look-G "sig-toggle" "a B c"),
    is-ok (grammar-parse-result Look-G "sig-toggle" "a B C"),
)
"#,
        nbsp = '\u{00A0}'
    );
    let out = eval_script(&code);
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Integer(1),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    // 2. `#_ flags #{:a}` (single discard): leaves bare `#{:a}` which fails parsing cleanly,
    //    and deeply nested `#_` inside `flags #{...}` hits `MAX_NESTING_DEPTH` cleanly.
    let single_discard_src = "grammar G do\n    #_ flags #{:a}\n    token x { \\d+ }\nend\n1\n";
    assert!(
        typecheck_with_prelude(Source::source(single_discard_src)).is_err(),
        "single `#_ flags #{{:a}}` leaves bare `#{{:a}}` and must fail parsing"
    );
    let deep_discard_src = format!(
        "grammar Deep do\n    flags #{{ #_ {}1{}, :a }}\n    token x {{ \\d+ }}\nend\n1\n",
        "(".repeat(140),
        ")".repeat(140)
    );
    let deep_err = typecheck_with_prelude(Source::source(&deep_discard_src))
        .expect_err("deeply nested discard inside `flags #{...}` must hit MAX_NESTING_DEPTH");
    assert!(
        deep_err.to_string().contains("nesting depth"),
        "expected nesting depth error, got: {deep_err}"
    );

    // 3. Invalid `flags` bypasses, same-line trailing tokens, malformed empty commas,
    //    unbalanced discards inside `flags #{...}`, and unclosed delimiters fail cleanly.
    for (label, bad_src) in [
        (
            "discard between flags and set",
            "grammar G do\n    flags #_ 1 #{:a}\n    token x { \\d+ }\nend\n1\n",
        ),
        (
            "same-line trailing rule after flags",
            "grammar G do flags #{:a} token foo { \\d+ } end\n1\n",
        ),
        (
            "leading empty comma in flags",
            "grammar G do\n    flags #{ , :a }\n    token x { \\d+ }\nend\n1\n",
        ),
        (
            "double comma in flags",
            "grammar G do\n    flags #{ :a, , :i }\n    token x { \\d+ }\nend\n1\n",
        ),
        (
            "unbalanced else-do inside discarded paren in flags",
            "grammar G do\n    flags #{ #_ (if true do 1 else do 2 end), :a }\n    token x { \\d+ }\nend\n1\n",
        ),
        (
            "unclosed flags EOF",
            "grammar G do\n    flags #{ :a",
        ),
        (
            "unclosed flags mismatched paren",
            "grammar G do\n    flags #{ :a )\n    token x { \\d+ }\nend\n1\n",
        ),
        (
            "unclosed flags mismatched end",
            "grammar G do\n    flags #{ :a\nend\n1\n",
        ),
        (
            "string brace literal in flags",
            "grammar G do\n    flags #{ \"}\" }\n    token x { \\d+ }\nend\n1\n",
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err(&format!("invalid grammar case `{label}` must be rejected"));
        let msg = err.to_string();
        assert!(!msg.is_empty(), "expected non-empty error for `{label}`");
    }

    // 4. Oversized regex body (`> MAX_REGEX_PATTERN_BYTES`) in a grammar rule is rejected cleanly.
    let over_body = format!(
        "grammar Big do\n    token x {{ :a :i {} }}\nend\n1\n",
        "'a'".repeat(22_000)
    );
    let over_err = typecheck_with_prelude(Source::source(&over_body))
        .expect_err("oversized grammar rule pattern must be rejected");
    assert!(
        over_err.to_string().contains("exceeds maximum limit"),
        "expected size-limit diagnostic, got: {over_err}"
    );
}

#[test]
fn wave12e_pass2_audit_round1_remediation_regressions() {
    // 1. [HIGH-2 Vector A] Record field punning (`Rec { end }`, `Span { start, end }`,
    //    `Rec { do }`) inside `..Base` and `flags #{ #_ Rec { end }, :a }` must NEVER
    //    pop the enclosing grammar frame, drop `:a`, or bleed `:a` into nested grammars.
    let vector_a_code = format!(
        r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

record Rec = {{ end :: Int }}
record Span-Pun = {{ start :: Int, end :: Int }}
record Do-Pun = {{ do :: Int }}

base-g = grammar do
    token b {{ 'b' }}
end

end = 1
start = 0
do-val = 2

;; Flag-drop direction: `Rec {{ end }}` inside `.. (...)` must NOT pop `flags #{{:a}}`
g-no-drop = grammar do
    flags #{{:a}}
    .. (do
        _ = Rec {{ end }}
        _ = Span-Pun {{ start, end }}
        base-g
    end)
    token num {{ \d+ }}
end

;; Cross-grammar flag-bleed direction: outer `flags #{{:a}}` + `Rec {{ end }}` + nested Unicode grammar
g-no-bleed = grammar do
    flags #{{:a}}
    .. (do
        _ = Rec {{ end }}
        grammar Inner do
            token uni {{ \d+ }}
        end
        Inner
    end)
    token asc {{ \d+ }}
end

;; `Rec {{ end }}` and `Do-Pun {{ do = do-val }}` inside `flags #{{ #_ ..., :a }}`
g-discard-pun = grammar do
    flags #{{ #_ Rec {{ end }}, #_ Span-Pun {{ start, end }}, #_ Do-Pun {{ do = do-val }}, :a }}
    token num {{ \d+ }}
end

;; Valid NBSP Unicode whitespace between `token` and rule name respects `flags #{{:a}}`
grammar Nbsp-Rule do
    flags #{{:a}}
    token{nbsp}num {{ \d+ }}
end

;; [B-L1] Nested `grammar` (including its own `flags #{{:i}}`) discarded inside `flags #{{...}}`
grammar Nested-Discarded-Grammar do
    flags #{{ #_ (grammar Inner do
        flags #{{:i}}
        token a {{ \d+ }}
    end), :a }}
    token num {{ \d+ }}
    token word {{ 'hi' }}
end

;; [B-L2] Mid-sequence `:s` at sequence boundary with trailing space matches `/:s 'a' /`
s-lead = "a " ~~ /:s 'a' /
s-mid  = "a " ~~ /'a' :s /

;; [MEDIUM-2] Mid-sequence `:i` before `::` and `:::` cuts alternation / rule cleanly
cut-alt  = "ay" ~~ /[ 'a' :i :: || 'a' 'y' ] $/
cut-rule = "ay" ~~ /[ 'a' :i ::: || 'a' 'y' ] $/
cut-ok   = "a" ~~ /[ 'a' :i :: || 'a' 'y' ] $/

;; [B-M1] Positive controls: discarding real element before `,` stays valid
discard-elem-list = [#_ 1, 2]
grammar Discard-Flag-Elem do
    flags #{{ #_ :bogus, :a }}
    token num {{ \d+ }}
end

(
    is-ok (grammar-parse-result g-no-drop "num" "12"),
    is-ok (grammar-parse-result g-no-drop "num" "\u{{0661}}\u{{0662}}"),
    is-ok (grammar-parse-result g-no-bleed "uni" "\u{{0661}}"),
    is-ok (grammar-parse-result g-no-bleed "asc" "\u{{0661}}"),
    is-ok (grammar-parse-result g-no-bleed "asc" "9"),
    is-ok (grammar-parse-result g-discard-pun "num" "42"),
    is-ok (grammar-parse-result g-discard-pun "num" "\u{{0664}}\u{{0662}}"),
    is-ok (grammar-parse-result Nbsp-Rule "num" "7"),
    is-ok (grammar-parse-result Nbsp-Rule "num" "\u{{0667}}"),
    is-ok (grammar-parse-result Nested-Discarded-Grammar "num" "5"),
    is-ok (grammar-parse-result Nested-Discarded-Grammar "num" "\u{{0665}}"),
    is-ok (grammar-parse-result Nested-Discarded-Grammar "word" "HI"),
    s-lead,
    s-mid,
    cut-alt,
    cut-rule,
    cut-ok,
    discard-elem-list,
    is-ok (grammar-parse-result Discard-Flag-Elem "num" "\u{{0661}}"),
)
"#,
        nbsp = '\u{00A0}'
    );
    assert_eq!(
        eval_script(&vector_a_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::list(vec![Data::Integer(2)]),
            Data::Boolean(false),
        ])
    );

    // 2. [MEDIUM-1 & B-H1] Contextual `grammar` in `if grammar do`, `match grammar do`,
    //    `obj.grammar do`, `obj.grammar arg do`, `if-let x = grammar do`, and `f grammar do`
    //    must NEVER be misclassified as grammar blocks and must always expand macros normally.
    let contextual_code = r#"
macro dbl = [x] -> quote do $x + $x end

flags = s -> s
grammar = true
r-if-macro = if grammar do
    dbl 21
else
    0
end
r-if-flags = if grammar do
    flags #{:foo}
else
    #{}
end
r-match = match grammar do
    | true -> dbl 21
    | _ -> 0
end

record Runner = { grammar :: (Int -> Int) }
record Runner2 = { grammar :: (Int -> Int -> Int) }
obj = Runner { grammar = x -> x }
obj2 = Runner2 { grammar = a -> b -> a + b }
arg = 10

r-field-do = obj.grammar do
    mut v = 0
    unless false do
        v := 42
    end
    v
end
r-field-arg-do = obj2.grammar arg do
    mut v = 0
    unless false do
        v := 32
    end
    v
end

r-if-let = (grammar -> if-let x = grammar do
    mut v = 0
    unless false do
        v := x + 1
    end
    v
else
    0
end) (Some 41)

pair-add = a -> b -> if a do b else 0 end
r-call-arg = pair-add grammar do
    mut v = 0
    unless false do
        v := 42
    end
    v
end

(r-if-macro, r-if-flags, r-match, r-field-do, r-field-arg-do, r-if-let, r-call-arg)
"#;
    assert_eq!(
        eval_script(contextual_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::set(std::collections::BTreeSet::from([Data::keyword("foo")])),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
        ])
    );

    // 3. [HIGH-2 Vector B] Ad-hoc `/.../` regex literals MUST be rejected as grammar rule
    //    bodies across every bypass vector (`token num /\d+/`, `token#_ skip num /\d+/`,
    //    `token\u{00A0}num /\d+/`, and `grammar #_ skip G do ... token num /\d+/`).
    let nbsp_regex = format!(
        "grammar G do\n    flags #{{:a}}\n    token{nbsp}num /\\d+/\nend\n1\n",
        nbsp = '\u{00A0}'
    );
    for (label, bad_src) in [
        (
            "plain ad-hoc regex rule body",
            "grammar G do\n    flags #{:a}\n    token num /\\d+/\nend\n1\n",
        ),
        (
            "discard between token and name with ad-hoc regex",
            "grammar G do\n    flags #{:a}\n    token#_ skip num /\\d+/\nend\n1\n",
        ),
        ("NBSP whitespace with ad-hoc regex", nbsp_regex.as_str()),
        (
            "discard inside grammar header with ad-hoc regex",
            "grammar #_ skip G do\n    flags #{:a}\n    token num /\\d+/\nend\n1\n",
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err(&format!("Vector B bypass `{label}` must be rejected"));
        assert!(
            !err.to_string().is_empty(),
            "expected diagnostic for `{label}`"
        );
    }

    // 4. [HIGH-2 Vector C] Macros splicing dynamic `flags $f` or mismatched rule bodies MUST
    //    fail closed cleanly (never silently dropping `:a` or `:i`), while static `flags #{:a}`
    //    inside a macro template continues to compile and enforce `:a`.
    for (label, bad_macro_src) in [
        (
            "dynamic flags $f with :a",
            r#"
macro make-g = [f] -> quote do
    grammar G do
        flags $f
        token num { \d+ }
    end
end
make-g #{:a}
1
"#,
        ),
        (
            "dynamic flags $f with :i",
            r#"
macro make-g = [f] -> quote do
    grammar G do
        flags $f
        token word { 'hi' }
    end
end
make-g #{:i}
1
"#,
        ),
        (
            "spliced ascii grammar rule into unicode grammar",
            r#"
macro splice-mismatch = [] -> do
    g = grammar do
        flags #{:a}
        token num { \d+ }
    end
    Block [[Iden "grammar", Label "Dst", Block [[Iden "token", Iden "num", Lit g.num]]]]
end
splice-mismatch
1
"#,
        ),
        (
            "spliced token regex into rule declaration",
            r#"
macro splice-kind = [] -> do
    g = grammar do
        flags #{:a}
        token num { \d+ }
    end
    Block [[Iden "grammar", Label "Dst", Block [
        [Iden "flags", Set [Lit :a]],
        [Iden "rule", Iden "num", Lit g.num]
    ]]]
end
splice-kind
1
"#,
        ),
        (
            "spliced ad-hoc regex via macro AST construction",
            r#"
macro splice-adhoc = [] ->
    Block [[Iden "grammar", Label "Dst", Block [[Iden "token", Iden "num", Lit /\d+/]]]]
splice-adhoc
1
"#,
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_macro_src))
            .expect_err(&format!("Vector C case `{label}` must fail closed"));
        let msg = err.to_string();
        assert!(
            msg.contains("grammar flags")
                || msg.contains("compiled as")
                || msg.contains("ad-hoc"),
            "expected crisp provenance diagnostic for `{label}`, got: {msg}"
        );
    }

    // Static `flags #{:a}` inside a macro template works cleanly and enforces `:a`.
    let static_macro_ok = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end
macro make-ascii-g = [name] -> quote do
    grammar $name do
        flags #{:a}
        token num { \d+ }
    end
end
make-ascii-g Static-G
(
    is-ok (grammar-parse-result Static-G "num" "12"),
    is-ok (grammar-parse-result Static-G "num" "\u{0661}\u{0662}"),
)
"#;
    assert_eq!(
        eval_script(static_macro_ok),
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
    );

    // 5. [B-M1] `#_` discarding a bare `,` inside `#{ ... }` or `[ ... ]` must NOT also
    //    swallow the following `,`.
    for (label, bad_comma_src) in [
        (
            "flags leading discarded comma + bare comma",
            "grammar G do\n    flags #{ #_ , , :a }\n    token x { \\d+ }\nend\n1\n",
        ),
        (
            "flags mid discarded comma + bare comma",
            "grammar G do\n    flags #{ :a, #_ , , :i }\n    token x { \\d+ }\nend\n1\n",
        ),
        (
            "flags stacked discard ending in bare comma + bare comma",
            "grammar G do\n    flags #{ #_ #_ :x , , :a }\n    token x { \\d+ }\nend\n1\n",
        ),
        (
            "type arg list Map[#_ , , String, Int]",
            "f :: Map[#_ , , String, Int] -> Int\nf = _ -> 1\n1\n",
        ),
    ] {
        assert!(
            typecheck_with_prelude(Source::source(bad_comma_src)).is_err(),
            "B-M1 malformed comma case `{label}` must be rejected"
        );
    }
}

#[test]
fn wave12e_pass2_audit_round2_remediation_regressions() {
    // 1. [A-H2] Lambda bodies (`_ -> grammar do`, `-> grammar do`, `x -> grammar G do`)
    //    must parse as grammar expressions/declarations, while `and`, `or`, `|>`, and `if`
    //    conditions with local `grammar = ...` must NOT misclassify as grammar headers.
    let ah2_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

make = _ -> grammar do
    flags #{:a}
    token num { \d+ }
end

thunk = -> grammar do
    token num { \d+ }
end

named = x -> grammar G do
    token num { \d+ }
end

g-make = make ()
g-thunk = thunk ()
g-named = named 0

r-bool-and = do
    grammar = n -> n == 1
    true and grammar do 1 end
end

r-bool-or = do
    grammar = n -> n == 1
    false or grammar do 1 end
end

r-pipe = do
    grammar = n -> x -> x + n
    41 |> grammar do 1 end
end

r-if-call = do
    grammar = n -> n == 1
    if grammar do 1 end do 42 else 0 end
end

(
    is-ok (grammar-parse-result g-make "num" "12"),
    is-ok (grammar-parse-result g-make "num" "\u{0661}\u{0662}"),
    is-ok (grammar-parse-result g-thunk "num" "\u{0661}\u{0662}"),
    g-named == (),
    r-bool-and,
    r-bool-or,
    r-pipe,
    r-if-call,
)
"#;
    assert_eq!(
        eval_script(ah2_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Integer(42),
            Data::Integer(42),
        ])
    );

    // 2. [A-M1 & B2-H2] Map-value grammars across `{ :app/g ... }`, `{ "g" ... }`,
    //    `{ 0 ... }` work cleanly, while user-defined `return` is NOT a keyword
    //    so `return grammar do flags #{:foo} end` runs as a regular call + block.
    let am1_b2h2_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

macro dbl = [x] -> quote do $x + $x end

ns-map = { :app/g grammar do
    flags #{:a}
    token num { \d+ }
end }

str-map = { "g" grammar do
    flags #{:a}
    token num { \d+ }
end }

int-map = { 0 grammar do
    flags #{:a}
    token num { \d+ }
end }

g-ns = match map-get :app/g ns-map do
    | Some g -> g
    | None -> grammar do token num { 'x' } end
end
g-str = match map-get "g" str-map do
    | Some g -> g
    | None -> grammar do token num { 'x' } end
end
g-int = match map-get 0 int-map do
    | Some g -> g
    | None -> grammar do token num { 'x' } end
end

r-return-flags = do
    flags = s -> -> s
    grammar = 0
    return = g -> blk -> blk ()
    return grammar do flags #{:foo} end
end

r-return-macro = do
    grammar = 0
    return = g -> blk -> blk + g
    return grammar do dbl 21 end
end

(
    is-ok (grammar-parse-result g-ns "num" "7"),
    is-ok (grammar-parse-result g-ns "num" "\u{0667}"),
    is-ok (grammar-parse-result g-str "num" "8"),
    is-ok (grammar-parse-result g-str "num" "\u{0668}"),
    is-ok (grammar-parse-result g-int "num" "9"),
    is-ok (grammar-parse-result g-int "num" "\u{0669}"),
    r-return-flags,
    r-return-macro,
)
"#;
    assert_eq!(
        eval_script(am1_b2h2_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::set(std::collections::BTreeSet::from([Data::keyword("foo")])),
            Data::Integer(42),
        ])
    );

    // 3. [A-M2, B2-H1, B2-M1] Multiline `Span {\n end\n start\n }` puns inside
    //    `actions`, `#_` discards, `flags #{...}`, `Span #_ 1 { end }`, `(Span\n { end })`,
    //    and ascribed `else if flag :: Bool do ... end` / `else if some-pipe :: Bool do ... end`
    //    inside `grammar` and `actions` blocks.
    let am2_b2h1_b2m1_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

record Span = { start :: Int, end :: Int }
record End-Only = { end :: Int }

start = 10
end = 32

base-g = grammar do
    token b { 'b' }
end

mk = _ -> base-g

grammar Calc do
    flags #{:a}
    #_ Span {
        end
        start
    }
    .. (mk (Span #_ 1 { end = 1, start = 0 }))
    .. (mk (End-Only #_ 1 { end }))
    .. (mk (End-Only
        { end }))
    .. (do
        flag = true
        some-pipe = false
        if false do
            base-g
        else if some-pipe :: Bool do
            base-g
        else if flag :: Bool do
            base-g
        else
            base-g
        end
    end)
    rule top { <num> <op> <num> }
    token num { \d+ }
    proto token op { <*> }
    multi token op:sym<+> { '+' }
end

grammar Flags-Multiline-Pun do
    flags #{ #_ (Span {
        end
        start
    }), :a }
    token num { \d+ }
end

actions Eval for Calc do
    num = ctx -> do
        sp = Span {
            end
            start
        }
        flag = true
        some-pipe = false
        bonus = if false do
            0
        else if some-pipe :: Bool do
            0
        else if flag :: Bool do
            sp.end + sp.start
        else
            0
        end
        bonus
    end
    op:sym<+> = _ -> 1
    top = ctx -> match ctx.num do
        | [a, b] -> a + b + ctx.op
        | _ -> 0
    end
end

eval-res = match Eval.parse.top "1 + 2" do
    | Ok v -> v
    | Err _ -> -1
end

(
    is-ok (grammar-parse-result Calc "num" "12"),
    is-ok (grammar-parse-result Calc "num" "\u{0661}\u{0662}"),
    is-ok (grammar-parse-result Flags-Multiline-Pun "num" "12"),
    is-ok (grammar-parse-result Flags-Multiline-Pun "num" "\u{0661}\u{0662}"),
    eval-res,
)
"#;
    assert_eq!(
        eval_script(am2_b2h1_b2m1_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Integer(85),
        ])
    );

    // 4. [B2-L1] Stacked discard `[#_ #_ , 1, 2]` evaluates cleanly as `[2]`, while
    //    `[#_ #_ 1 , , 2]` and `flags #{ #_ , , :a }` still fail cleanly.
    assert_eq!(
        eval_script("[#_ #_ , 1, 2]"),
        Data::list(vec![Data::Integer(2)])
    );
    for (label, bad_src) in [
        ("stacked discard ending in comma", "[#_ #_ 1 , , 2]"),
        (
            "flags discard bare comma + bare comma",
            "grammar Bad do\n    flags #{ #_ , , :a }\n    token num { \\d+ }\nend\n1\n",
        ),
    ] {
        assert!(
            typecheck_with_prelude(Source::source(bad_src)).is_err(),
            "B2-L1 case `{label}` must be rejected"
        );
    }
}

#[test]
fn wave12e_pass2_audit_round3_remediation_regressions() {
    // 1. [B3-H1] Newline-continued non-grammar positions (`(f\n grammar do ...)`,
    //    `if-let Some v =\n grammar do ...`, `when-match Some v =\n grammar do ...`,
    //    `x |>\n grammar do ...`, `1 +\n grammar do ...`, `obj.\ngrammar do ...`,
    //    `if\n grammar do ...`, `x and\n grammar do ...`) must NOT enter grammar
    //    mode, while `(\n grammar do ...)`, `x =\n grammar do ...`, and
    //    `..\n grammar do ...` MUST enter grammar mode cleanly.
    let b3h1_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

record Obj = { grammar :: Int -> Int }

r-paren-call = do
    token = _ -> m -> match map-get :k m do | Some n -> n | None -> 0 end
    x = 0
    grammar = v -> v
    f = g -> b -> g b
    (f
        grammar do
            token x { :k 42 }
        end)
end

r-if-let-nl = do
    token = _ -> m -> match map-get :k m do | Some n -> n | None -> 0 end
    x = 0
    grammar = Some (10, 6)
    if-let (a, b) =
        grammar do
            a + b + token x { :k 1 }
        else
            0
        end
end

r-when-match-nl = do
    token = _ -> m -> match map-get :k m do | Some n -> n | None -> 0 end
    x = 0
    grammar = Some 18
    when-match Some v =
        grammar do
            v + token x { :k 1 }
        else
            0
        end
end

r-pipe-nl = do
    token = _ -> m -> match map-get :k m do | Some n -> n | None -> 0 end
    x = 0
    grammar = n -> v -> v + n
    40 |>
        grammar do
            token x { :k 2 }
        end
end

r-add-nl = do
    token = _ -> m -> match map-get :k m do | Some n -> n | None -> 0 end
    x = 0
    grammar = v -> v
    1 +
        grammar do
            token x { :k 41 }
        end
end

r-if-nl = do
    token = _ -> m -> (match map-get :k m do | Some n -> n | None -> 0 end) == 1
    x = 0
    grammar = b -> b
    if
        grammar do
            token x { :k 1 }
        end do 99 else 0 end
end

r-and-nl = do
    token = _ -> m -> (match map-get :k m do | Some n -> n | None -> 0 end) == 1
    x = 0
    grammar = b -> b
    true and
        grammar do
            token x { :k 1 }
        end
end

g-paren = (
    grammar do
        flags #{:a}
        token num { \d+ }
    end
)

g-assign =
    grammar do
        flags #{:a}
        token num { \d+ }
    end

grammar G-Spread do
    ..
    grammar do
        flags #{:a}
        token num { \d+ }
    end
end

(
    r-paren-call,
    r-if-let-nl,
    r-when-match-nl,
    r-pipe-nl,
    r-add-nl,
    r-if-nl,
    r-and-nl,
    is-ok (grammar-parse-result g-paren "num" "12"),
    is-ok (grammar-parse-result g-paren "num" "\u{0661}\u{0662}"),
    is-ok (grammar-parse-result g-assign "num" "12"),
    is-ok (grammar-parse-result g-assign "num" "\u{0661}\u{0662}"),
    is-ok (grammar-parse-result G-Spread "num" "12"),
    is-ok (grammar-parse-result G-Spread "num" "\u{0661}\u{0662}"),
)
"#;
    assert_eq!(
        eval_script(b3h1_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(17),
            Data::Integer(19),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(99),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    // `obj.\ngrammar do ... end` must NOT enter grammar mode (fails on dot spacing,
    // not as a grammar parse/regex error).
    let dot_nl_err = typecheck_with_prelude(Source::source(
        "record Obj = { grammar :: Int -> Int }\nobj = Obj { grammar = v -> v }\nobj.\ngrammar do\n    token x { :k 1 }\nend\n",
    ))
    .expect_err("`obj.\\ngrammar` must reject spaced `.` rather than entering grammar mode");
    let dot_nl_msg = format!("{dot_nl_err}");
    assert!(
        dot_nl_msg.contains("space after `.`"),
        "expected dot-spacing error for `obj.\\ngrammar`, got: {dot_nl_msg}"
    );

    // 2. [A3-M1, A3-M2, B3-H2, B3-M1] Unified map-key literal rule (`Some { :g ... }`,
    //    multiline/comma map entries, non-entry-start `{ :a f 1 grammar do ... end }`)
    //    plus the 3 remaining `if`/`where` parser sites (`f x if grammar do ...`,
    //    `type Pos = Int where grammar do ...`, `record R = { ... } where grammar do ...`).
    let map_and_where_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

opt-map = Some { :g grammar do
    flags #{:a}
    token num { \d+ }
end }

g-some = match opt-map do
    | Some m -> match map-get :g m do
        | Some g -> g
        | None -> grammar do token num { 'x' } end
    end
    | None -> grammar do token num { 'x' } end
end

dummy-g = grammar do
    token num { 'x' }
end

nl-map = {
    :a dummy-g
    :g grammar do
        flags #{:a}
        token num { \d+ }
    end
}

comma-map = { :a dummy-g, :g grammar do
    flags #{:a}
    token num { \d+ }
end }

g-nl-map = match map-get :g nl-map do
    | Some g -> g
    | None -> dummy-g
end

g-comma-map = match map-get :g comma-map do
    | Some g -> g
    | None -> dummy-g
end

r-map-non-key-token = do
    token = _ -> m -> match map-get :k m do | Some n -> n | None -> 0 end
    x = 0
    grammar = 10
    f = a -> g -> blk -> a + g + blk
    m = { :a f 1 grammar do token x { :k 31 } end }
    match map-get :a m do | Some v -> v | None -> 0 end
end

r-map-non-key-macro = do
    grammar = 0
    f = a -> g -> blk -> a + g + blk
    f-union :: Int -> Int -> (Int | ()) -> Int
    f-union = a -> g -> blk -> a + g + (if is-int blk do blk else 0 end)
    m1 = { :a f 1 grammar do
        mut v = 0
        when true do
            v := 41
        end
        v
    end }
    m2 = { :a f-union 1 grammar do when true do 41 end end }
    v1 = match map-get :a m1 do | Some v -> v | None -> 0 end
    v2 = match map-get :a m2 do | Some v -> v | None -> 0 end
    if v1 == v2 do v1 else -1 end
end

r-fn-if-guard = do
    grammar = b -> b
    f x if grammar do true end and x > 0 = x
    f x = 0
    f 11
end

r-fn-where-guard = do
    grammar = b -> b
    f x where grammar do true end and x > 0 = x
    f x = 0
    f 13
end

r-type-where = do
    on-raise do
        | :std/contract-failed -> -1
    end
    grammar = p -> p
    type Pos = Int where grammar do x -> x > 0 end
    check :: Pos -> Int can Condition
    check = p -> p
    check 23
end

r-record-where = do
    on-raise do
        | :std/contract-failed -> -1
    end
    grammar = p -> p
    record R = { x :: Int } where grammar do r -> r.x > 0 end
    r = R { x = 29 }
    r.x
end

(
    is-ok (grammar-parse-result g-some "num" "12"),
    is-ok (grammar-parse-result g-some "num" "\u{0661}\u{0662}"),
    is-ok (grammar-parse-result g-nl-map "num" "12"),
    is-ok (grammar-parse-result g-nl-map "num" "\u{0661}\u{0662}"),
    is-ok (grammar-parse-result g-comma-map "num" "12"),
    is-ok (grammar-parse-result g-comma-map "num" "\u{0661}\u{0662}"),
    r-map-non-key-token,
    r-map-non-key-macro,
    r-fn-if-guard,
    r-fn-where-guard,
    r-type-where,
    r-record-where,
)
"#;
    assert_eq!(
        eval_script(map_and_where_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(11),
            Data::Integer(13),
            Data::Integer(23),
            Data::Integer(29),
        ])
    );

    // Non-entry-start map/record literal forms (`{ obj.0 grammar do ... end }`,
    // `Rec { f = h 1 grammar do ... end }`, `Rec { f =\n h 1 grammar do ... end }`)
    // evaluate cleanly at runtime without entering grammar mode, while keyword-head
    // forms (`{ :k :f grammar do 1 end }`, `Rec { f = :x grammar do when true do 42 end end }`)
    // parse and expand cleanly as ordinary call expressions (reaching the typechecker
    // with `Option[Int]` call errors rather than grammar parse errors).
    let non_entry_code = r#"
record Rec = { f :: Int }

r-rec-lit-arg = do
    grammar = 1
    h = a -> g -> blk -> a + g + blk
    rec = Rec { f = h 1 grammar do
        mut v = 0
        when true do
            v := 40
        end
        v
    end }
    rec.f
end

r-rec-lit-arg-nl = do
    grammar = 1
    h = a -> g -> blk -> a + g + blk
    rec = Rec { f =
        h 1 grammar do
            mut v = 0
            when true do
                v := 35
            end
            v
        end
    }
    rec.f
end

r-dotted-key = do
    obj = (:k, 0)
    grammar = v -> v
    m = { obj.0 grammar do
        mut v = 0
        when true do
            v := 55
        end
        v
    end }
    match map-get :k m do | Some v -> v | None -> 0 end
end

(r-rec-lit-arg, r-rec-lit-arg-nl, r-dotted-key)
"#;
    assert_eq!(
        eval_script(non_entry_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(37),
            Data::Integer(55),
        ])
    );

    for (label, src) in [
        (
            "map keyword value",
            "grammar = { :f 42 }\n{ :k :f grammar do 1 end }\n",
        ),
        (
            "record field keyword + when macro",
            "record Rec = { f :: Int }\ngrammar = { :x 42 }\nRec { f = :x grammar do when true do 42 end end }\n",
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(src))
            .expect_err(&format!("expected Option-call type error for {label}"));
        let msg = format!("{err}");
        assert!(
            msg.contains("Type mismatch"),
            "case `{label}` must parse and expand as ordinary call (reaching typechecker), got: {msg}"
        );
    }

    // 3. [A3-L1, A3-L2, B3-L1] Arbitrary-length `#_ (...)` (> 80 tokens) before `{ do }`
    //    inside `flags #{...}`, `grammar`, and `actions`, plus comma-after-discard across
    //    newlines and comments (`[#_ 1\n, 2]`, `[1, #_ 2 ; disabled\n, 3]`,
    //    `flags #{ #_ :i\n, :a }`).
    let many_ones = std::iter::repeat_n("1", 50).collect::<Vec<_>>().join(", ");
    let a3l1_a3l2_code = format!(
        r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

record Span = {{ do :: Int }}

do = 7
base-g = grammar do
    token b {{ 'b' }}
end
mk = _ -> base-g

grammar Long-And-Flags do
    flags #{{
        #_ :i
        , :a
        #_ (Span #_ ({many_ones}) {{ do }})
    }}
    #_ [#_ 1
    , 2]
    #_ (Span #_ ({many_ones}) {{ do }})
    .. (mk (Span #_ ({many_ones}) {{ do }}))
    .. (mk (Span #_ 1 {{ do }}))
    .. (mk (Span #_
        1 {{ do }}))
    .. (mk (Span #_ a.b {{ do }}))
    .. (mk (Span
        {{ do }}))
    token num {{ \d+ }}
    token word {{ 'hi' }}
end

actions Eval for Long-And-Flags do
    #_ [#_ 1
    , 2]
    num = _ -> (Span #_ ({many_ones}) {{ do }}).do
    word = _ -> 1
end

r-list-1 = [#_ 1
, 2]

r-list-2 = [1, #_ 2 ;; disabled
, 3]

r-act = match Eval.parse.num "12" do
    | Ok v -> v
    | Err _ -> -1
end

(
    is-ok (grammar-parse-result Long-And-Flags "num" "12"),
    is-ok (grammar-parse-result Long-And-Flags "num" "\u{{0661}}\u{{0662}}"),
    is-ok (grammar-parse-result Long-And-Flags "word" "hi"),
    is-ok (grammar-parse-result Long-And-Flags "word" "HI"),
    r-act,
    r-list-1,
    r-list-2,
)
"#
    );
    assert_eq!(
        eval_script(&a3l1_a3l2_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Integer(7),
            Data::list(vec![Data::Integer(2)]),
            Data::list(vec![Data::Integer(1), Data::Integer(3)]),
        ])
    );

    // Negative A3-L2 / B3-L1 check: discarding a bare comma before `\n,` must still fail.
    for (label, bad_src) in [
        ("discard bare comma before newline comma", "[#_ ,\n, 2]"),
        (
            "flags discard bare comma before newline comma",
            "grammar Bad do\n    flags #{ #_ ,\n, :a }\n    token num { \\d+ }\nend\n1\n",
        ),
    ] {
        assert!(
            typecheck_with_prelude(Source::source(bad_src)).is_err(),
            "A3-L2 case `{label}` must be rejected"
        );
    }
}

#[test]
fn wave12e_pass2_audit_round4_remediation_regressions() {
    // 1. [A4-H1 / B4-H1] Surviving `GrammarHeaderState` latches across `#_` discards:
    //    false positives (`f #_ , grammar do ...`, `f #_ = grammar do ...`,
    //    `if-let Some x = #_ , grammar do ...`) must NOT enter grammar mode, while
    //    valid grammars separated by `#_` discards (`g = #_ "doc" grammar do`,
    //    `x = 1\n#_ "doc" grammar do`, `x =\n#_ 1 grammar do`,
    //    `{ :g #_ 1 grammar do ... }`, `g = #_ (foo) grammar do`,
    //    `g = grammar #_ 1 do`, `g = grammar #_ 1 G #_ 2 do`) MUST compile with `:a`.
    let a4h1_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

r-discard-comma-flags = do
    flags = _ -> ()
    token = _ -> m -> m
    num = 0
    grammar = 1
    f = g -> blk -> (g, blk)
    (_, res) = f #_ , grammar do
        flags #{:a}
        token num { :a 1 }
    end
    match map-get :a res do | Some n -> n | None -> 0 end
end

r-discard-comma-map = do
    token = _ -> m -> m
    num = 0
    grammar = 1
    f = g -> blk -> (g, blk)
    (_, res) = f #_ , grammar do
        token num { :k 7 }
    end
    match map-get :k res do | Some n -> n | None -> 0 end
end

r-discard-comma-nl = do
    token = _ -> m -> m
    num = 0
    grammar = 1
    f = g -> blk -> (g, blk)
    (_, res) = f #_
    , grammar do
        token num { :k 8 }
    end
    match map-get :k res do | Some n -> n | None -> 0 end
end

r-discard-comma-paren = do
    token = _ -> m -> m
    num = 0
    grammar = 1
    f = g -> blk -> (g, blk)
    (_, res) = (f
        #_ , grammar do
            token num { :k 9 }
        end)
    match map-get :k res do | Some n -> n | None -> 0 end
end

r-discard-eq = do
    grammar = 1
    f = g -> blk -> g + blk
    f #_ = grammar do
        token = 41
        token
    end
end

r-if-let-discard-comma = do
    token = _ -> m -> m
    num = 0
    grammar = Some 10
    if-let x = #_ , grammar do
        m = token num { :k 32 }
        x + (match map-get :k m do | Some n -> n | None -> 0 end)
    else
        0
    end
end

r-when-match-discard-comma = do
    token = _ -> m -> m
    num = 0
    grammar = Some 11
    when-match Some x = #_ , grammar do
        m = token num { :k 31 }
        x + (match map-get :k m do | Some n -> n | None -> 0 end)
    else
        0
    end
end

g-doc = #_ "doc" grammar do
    flags #{:a}
    token num { \d+ }
end

x-prev = 1
#_ "doc" grammar G-After-Nl-Doc do
    flags #{:a}
    token num { \d+ }
end

g-after-eq-nl =
    #_ 1 grammar do
        flags #{:a}
        token num { \d+ }
    end

m-key-discard = { :g #_ 1 grammar do
    flags #{:a}
    token num { \d+ }
end }
g-from-map = match map-get :g m-key-discard do
    | Some g -> g
    | None -> g-doc
end

g-after-group = #_ (1 + 2) grammar do
    flags #{:a}
    token num { \d+ }
end

g-before-do = grammar #_ 1 do
    flags #{:a}
    token num { \d+ }
end

g-around-name = do
    grammar #_ 1 Named-Discarded #_ 2 do
        flags #{:a}
        token num { \d+ }
    end
    Named-Discarded
end

(
    r-discard-comma-flags,
    r-discard-comma-map,
    r-discard-comma-nl,
    r-discard-comma-paren,
    r-discard-eq,
    r-if-let-discard-comma,
    r-when-match-discard-comma,
    is-ok (grammar-parse-result g-doc "num" "12"),
    is-ok (grammar-parse-result g-doc "num" "\u{0661}"),
    is-ok (grammar-parse-result G-After-Nl-Doc "num" "12"),
    is-ok (grammar-parse-result G-After-Nl-Doc "num" "\u{0661}"),
    is-ok (grammar-parse-result g-after-eq-nl "num" "12"),
    is-ok (grammar-parse-result g-after-eq-nl "num" "\u{0661}"),
    is-ok (grammar-parse-result g-from-map "num" "12"),
    is-ok (grammar-parse-result g-from-map "num" "\u{0661}"),
    is-ok (grammar-parse-result g-after-group "num" "12"),
    is-ok (grammar-parse-result g-after-group "num" "\u{0661}"),
    is-ok (grammar-parse-result g-before-do "num" "12"),
    is-ok (grammar-parse-result g-before-do "num" "\u{0661}"),
    is-ok (grammar-parse-result g-around-name "num" "12"),
    is-ok (grammar-parse-result g-around-name "num" "\u{0661}"),
)
"#;
    assert_eq!(
        eval_script(a4h1_code),
        Data::tuple(vec![
            Data::Integer(1),
            Data::Integer(7),
            Data::Integer(8),
            Data::Integer(9),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    // 2. [A4-M1 / B4-H1 / B4-M1 / A4-L1] Surviving `.` across `#_` / `\n`,
    //    `token top { 'a' } #_ . end`, `#_ . if-let ...`, `flags #{ #_ (r.\n do), :a }`,
    //    `.. (rec.#_ 1 do)`, `#_ do = 1\n end`, `{ #_ do :: Int\n end }`, `#_.do`, `#_ x.do`,
    //    and `SliceStmtChecker::discard_one` top-level `saw_sep` for `#_ (\n )`.
    let a4m1_b4m1_a4l1_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

base-g = grammar do
    token b { 'b' }
end
record Holder = { do :: { b :: Regex } }
rec = Holder { do = base-g }

grammar G-Discard-Dot-End do
    flags #{ #_ (r.
 do), :a }
    .. (rec.#_ 1 do)
    token top { \d+ } #_ . end

r-discard-dot-if-let = do
    token = _ -> m -> m
    num = 0
    grammar = Some 15
    #_ . if-let x = grammar do
        m = token num { :k 27 }
        x + (match map-get :k m do | Some n -> n | None -> 0 end)
    else
        0
    end
end

grammar G-Discarded-Do-Eq do
    #_ do = 1
    end
    #_ { #_ do :: Int
    end }
    #_.do
    #_ rec.do
    flags #{:a}
    token num { \d+ }
end

m-curly-discard = { #_ do :: Int
    end
    :v 99
}
r-curly-discard = match map-get :v m-curly-discard do | Some n -> n | None -> 0 end

grammar G-Else-Paren-Nl do
    #_ do
        if true do 1 else #_ (
        ) if true do 2 end
    end
    flags #{:a}
    token num { \d+ }
end

(
    is-ok (grammar-parse-result G-Discard-Dot-End "top" "12"),
    is-ok (grammar-parse-result G-Discard-Dot-End "top" "\u{0661}"),
    is-ok (grammar-parse-result G-Discard-Dot-End "b" "b"),
    r-discard-dot-if-let,
    is-ok (grammar-parse-result G-Discarded-Do-Eq "num" "12"),
    is-ok (grammar-parse-result G-Discarded-Do-Eq "num" "\u{0661}"),
    r-curly-discard,
    is-ok (grammar-parse-result G-Else-Paren-Nl "num" "12"),
    is-ok (grammar-parse-result G-Else-Paren-Nl "num" "\u{0661}"),
)
"#;
    assert_eq!(
        eval_script(a4m1_b4m1_a4l1_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Integer(99),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    // 3. [A4-H2] Bare tuple patterns (`if-let a, b = grammar do`, `when-match a, b = grammar do`,
    //    `(if-let a, b = grammar do ...)`) return `Map`, NOT `Regex`, while
    //    `Rec { if-let = grammar do flags #{:a}\n token num { \d+ } end }` and
    //    `if-let = grammar do ... end` (even with `macro flags = ...` in scope)
    //    treat `if-let =` as a field/variable binding and compile the grammar with `:a`.
    let a4h2_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

r-if-let-tuple = do
    token = _ -> m -> m
    x = 0
    grammar = Some (10, 32)
    m = if-let a, b = grammar do
        token x { :a (a + b) }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

r-when-match-tuple = do
    token = _ -> m -> m
    x = 0
    grammar = (Some 12, 30)
    m = when-match Some a, b = grammar do
        token x { :a (a + b) }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

r-paren-if-let-tuple = do
    token = _ -> m -> m
    x = 0
    grammar = Some (20, 22)
    m = (if-let a, b = grammar do
        token x { :a (a + b) }
    else
        { :a 0 }
    end)
    match map-get :a m do | Some n -> n | None -> 0 end
end

record Do-Box = { do :: Int }

r-if-let-do-pat = do
    token = _ -> m -> m
    x = 0
    grammar = Some 42
    m = if-let do = grammar do
        token x { :a (Do-Box { do }).do }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

record If-Let-Field = { if-let :: { num :: Regex } }
record If-Let-Pun-Sibling = { if-let :: Int, g :: { num :: Regex } }

(r-rec-asc, r-rec-uni, r-var-asc, r-var-uni, r-pun-asc, r-pun-uni) = do
    macro flags = [_] -> quote do 999 end
    rec = If-Let-Field {
        if-let = grammar do
            flags #{:a}
            token num { \d+ }
        end
    }
    if-let = grammar do
        flags #{:a}
        token num { \d+ }
    end
    sib = (-> do
        if-let = 1
        If-Let-Pun-Sibling {
            if-let,
            g = grammar do
                flags #{:a}
                token num { \d+ }
            end
        }
    end) ()
    (
        is-ok (grammar-parse-result rec.if-let "num" "12"),
        is-ok (grammar-parse-result rec.if-let "num" "\u{0661}"),
        is-ok (grammar-parse-result if-let "num" "12"),
        is-ok (grammar-parse-result if-let "num" "\u{0661}"),
        is-ok (grammar-parse-result sib.g "num" "12"),
        is-ok (grammar-parse-result sib.g "num" "\u{0661}"),
    )
end

(
    r-if-let-tuple,
    r-when-match-tuple,
    r-paren-if-let-tuple,
    r-if-let-do-pat,
    r-rec-asc,
    r-rec-uni,
    r-var-asc,
    r-var-uni,
    r-pun-asc,
    r-pun-uni,
)
"#;
    assert_eq!(
        eval_script(a4h2_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    // 4. [B4-M2] Trailing `grammar do ... end` after an already-expanded head macro
    //    must NOT be misclassified as a leading grammar block in form, block, or list
    //    contexts, while a comma after a head macro in a list still allows a grammar.
    let b4m2_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

f :: Int -> (Int | ()) -> Int
f = g -> blk -> g + (if is-int blk do blk else 0 end)
grammar = 0

r-form = (if-let h = Some f do h else f end grammar do when true do 42 end end)
r-form-wm = (when-match Some h = Some f do h else f end grammar do when true do 42 end end)

r-block = do
    if-let h = Some f do h else f end grammar do when true do 42 end end
end

r-list = match [if-let h = Some f do h else f end grammar do when true do 42 end end] do
    | [v] -> v
    | _ -> 0
end

base-g = grammar do
    token num { \d+ }
end
gs = [if-let g = Some base-g do g else base-g end, grammar do
    flags #{:a}
    token num { \d+ }
end]
g-second = match gs do
    | [_, second] -> second
    | _ -> base-g
end

(
    r-form,
    r-form-wm,
    r-block,
    r-list,
    is-ok (grammar-parse-result g-second "num" "12"),
    is-ok (grammar-parse-result g-second "num" "\u{0661}"),
)
"#;
    assert_eq!(
        eval_script(b4m2_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );
}

#[test]
fn wave12e_pass2_audit_round5_remediation_regressions() {
    // 1. [A5-H2] Multiline `if-let` / `when-match` patterns across `\n=`, `\n|`,
    //    `\n,`, and `\n::` must evaluate their body `token f { :a 1 }` as a Map
    //    rather than entering grammar mode.
    let a5h2_code = r#"
type Boxed = | Boxed Int
type Choice = | A | B

r-if-let-nl-eq = do
    token = _ -> m -> m
    f = 0
    grammar = Some (Boxed 10)
    m = if-let Boxed x
    = grammar do
        token f { :a x }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

r-when-match-nl-eq = do
    token = _ -> m -> m
    f = 0
    grammar = Some 11
    m = when-match Some x
    = grammar do
        token f { :a x }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

r-if-let-paren-nl-eq = do
    token = _ -> m -> m
    f = 0
    grammar = Some (6, 7)
    m = if-let (a, b)
    = grammar do
        token f { :a (a + b) }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

r-if-let-or-nl = do
    token = _ -> m -> m
    f = 0
    grammar = Some B
    m = if-let A
    | B = grammar do
        token f { :a 14 }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

r-if-let-comma-nl = do
    token = _ -> m -> m
    f = 0
    grammar = Some (7, 8)
    m = if-let a
    , b = grammar do
        token f { :a (a + b) }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

r-when-match-ascription-nl = do
    token = _ -> m -> m
    f = 0
    grammar = Some 16
    m = when-match Some x
    :: Option[Int] = grammar do
        token f { :a x }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

r-if-let-ascription-nl = do
    token = _ -> m -> m
    f = 0
    grammar = Some (Boxed 17)
    m = if-let Boxed x
    :: Boxed = grammar do
        token f { :a x }
    else
        { :a 0 }
    end
    match map-get :a m do | Some n -> n | None -> 0 end
end

(
    r-if-let-nl-eq,
    r-when-match-nl-eq,
    r-if-let-paren-nl-eq,
    r-if-let-or-nl,
    r-if-let-comma-nl,
    r-when-match-ascription-nl,
    r-if-let-ascription-nl,
)
"#;
    assert_eq!(
        eval_script(a5h2_code),
        Data::tuple(vec![
            Data::Integer(10),
            Data::Integer(11),
            Data::Integer(13),
            Data::Integer(14),
            Data::Integer(15),
            Data::Integer(16),
            Data::Integer(17),
        ])
    );

    // 2. [A5-H3 / B5-M1] Surviving-token `CondBindState` handles `#_ 0` and `\n`
    //    between `if-let` / `else` and `=` / `::` identically to `Reader` and `Parser`.
    let a5h3_b5m1_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

record If-Let-Box = { if-let :: { top :: Regex } }
record Pun-With-Box = { if-let :: Int, with :: { top :: Regex } }

(
    r-var-asc, r-var-uni,
    r-rec-asc, r-rec-uni,
    r-paren-asc, r-paren-uni,
    r-typed-asc, r-typed-uni,
    r-tuple-asc, r-tuple-uni,
    r-with-asc, r-with-uni,
) = do
    macro flags = [_] -> quote do 999 end

    g-var = do
        if-let #_ 0 = grammar do
            flags #{:a}
            token top { \d+ }
        end
        if-let
    end

    g-rec = (If-Let-Box {
        if-let #_ 0 = grammar do
            flags #{:a}
            token top { \d+ }
        end
    }).if-let

    g-paren = do
        if-let = 0
        (if-let
         = grammar do
            flags #{:a}
            token top { \d+ }
        end)
        if-let
    end

    g-typed = do
        if-let #_ 0 :: { top :: Regex } = grammar do
            flags #{:a}
            token top { \d+ }
        end
        if-let
    end

    g-tuple = do
        if-let = 0
        (if-let #_ 1 :: { top :: Regex } = grammar do
            flags #{:a}
            token top { \d+ }
        end)
        if-let
    end

    g-with = (-> do
        if-let = 1
        (Pun-With-Box {
            if-let
            with = grammar do
                flags #{:a}
                token top { \d+ }
            end
        }).with
    end) ()

    (
        is-ok (grammar-parse-result g-var "top" "12"),
        is-ok (grammar-parse-result g-var "top" "\u{0661}"),
        is-ok (grammar-parse-result g-rec "top" "12"),
        is-ok (grammar-parse-result g-rec "top" "\u{0661}"),
        is-ok (grammar-parse-result g-paren "top" "12"),
        is-ok (grammar-parse-result g-paren "top" "\u{0661}"),
        is-ok (grammar-parse-result g-typed "top" "12"),
        is-ok (grammar-parse-result g-typed "top" "\u{0661}"),
        is-ok (grammar-parse-result g-tuple "top" "12"),
        is-ok (grammar-parse-result g-tuple "top" "\u{0661}"),
        is-ok (grammar-parse-result g-with "top" "12"),
        is-ok (grammar-parse-result g-with "top" "\u{0661}"),
    )
end

(
    r-var-asc, r-var-uni,
    r-rec-asc, r-rec-uni,
    r-paren-asc, r-paren-uni,
    r-typed-asc, r-typed-uni,
    r-tuple-asc, r-tuple-uni,
    r-with-asc, r-with-uni,
)
"#;
    assert_eq!(
        eval_script(a5h3_b5m1_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    // `(if-let #_ 1 :: Int, x = grammar do flags #{:a}\n token top { \d+ } end)` inside
    // parens (where `,` does NOT split entries) relies on `::` clearing `JustSawKw`
    // so `grammar` compiles to `{ top :: Regex }` (failing only when unifying `{ top :: Regex }`
    // with the 2-tuple LHS `(if-let :: Int, x)`, not inside `macro flags` or the lexer).
    let paren_ascription_comma_err = compile_with_prelude_checked(Source::source(
        "do\n    macro flags = [_] -> quote do 999 end\n    (if-let #_ 1 :: Int, x = grammar do\n        flags #{:a}\n        token top { \\d+ }\n    end)\nend",
    ))
    .expect_err("tuple LHS with grammar RHS must report tuple unification mismatch");
    let paren_ascription_comma_msg = format!("{}", paren_ascription_comma_err);
    assert!(
        paren_ascription_comma_msg.contains("{ top :: Regex }"),
        "expected grammar RHS type `{{ top :: Regex }}` after `(if-let #_ 1 :: Int, x =`, got: {paren_ascription_comma_msg}"
    );

    // `if-let a else #_ 0 = grammar do token f { :k 1 } end` must NOT enter
    // grammar mode in the lexer (otherwise `:k` fails as an unknown regex adverb).
    let else_discard_err = compile_with_prelude_checked(Source::source(
        "if-let a else #_ 0 = grammar do\n    token f { :k 1 }\nend",
    ))
    .expect_err("malformed `else` in `if-let` pattern must fail after lexing");
    let else_discard_msg = format!("{}", else_discard_err);
    assert!(
        !else_discard_msg.contains("regex") && !else_discard_msg.contains("adverb"),
        "`if-let a else #_ 0 = grammar do` must not enter grammar mode, got: {else_discard_msg}"
    );

    // 3. [A5-M1 / B5-M2 / A5-L1] Non-header `actions` evaluates cleanly as an
    //    ordinary identifier in call, map, and `if-let` positions, and
    //    `grammar $\n name do ... end` inside a macro compiles and matches cleanly.
    let a5m1_a5l1_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

type Tag-A = | A
type Tag-G = | G

r-actions-call = do
    f = p1 -> p2 -> p3 -> _ -> p5 -> p1 + p2 + p3 + p5
    actions = 10
    a = 11
    for = 20
    f actions a for G do 1 end
end

r-actions-map-dotted = do
    obj = (:k, 0)
    actions = _ -> p3 -> _ -> p5 -> p3 + p5
    for = 41
    m = { obj.0 actions A for G do 1 end }
    match map-get :k m do | Some n -> n | None -> 0 end
end

r-actions-if-let = do
    actions = _ -> p3 -> _ -> Some p3
    for = 42
    if-let x = actions A for G do
        x
    else
        0
    end
end

macro make-g = [name] -> quote do
    grammar $
    name do
        flags #{:a}
        token top { \d+ }
    end
end

make-g Splice-Nl-G

(
    r-actions-call,
    r-actions-map-dotted,
    r-actions-if-let,
    is-ok (grammar-parse-result Splice-Nl-G "top" "12"),
    is-ok (grammar-parse-result Splice-Nl-G "top" "\u{0661}"),
)
"#;
    assert_eq!(
        eval_script(a5m1_a5l1_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );
}

#[test]
fn wave12e_pass2_audit_round6_remediation_regressions() {
    // 1. [A6-H2] Bare tuple patterns inside `[...]`, `Rec { k = ... }`, `[1, ...]`,
    //    `#{ ... }`, and `[when-match ...]` evaluate `token f { :a ... }` as a `Map`
    //    (NOT a `Regex`), and `[if-let a, b = actions A for G do ... end]` stays out
    //    of actions mode.
    let a6h2_code = r#"
record Map-Box = { k :: Map[Keyword, Int] }
type Tag-A = | A
type Tag-G = | G

r-list = do
    token = _ -> m -> m
    f = 0
    grammar = Some (20, 22)
    xs = [if-let a, b = grammar do
        token f { :a (a + b) }
    else
        { :a 0 }
    end]
    match xs do
        | [m] -> match map-get :a m do | Some n -> n | None -> 0 end
        | _ -> 0
    end
end

r-rec = do
    token = _ -> m -> m
    f = 0
    grammar = Some (10, 32)
    box = Map-Box { k = if-let a, b = grammar do
        token f { :a (a + b) }
    else
        { :a 0 }
    end }
    match map-get :a box.k do | Some n -> n | None -> 0 end
end

r-list-second = do
    token = _ -> m -> m
    f = 0
    grammar = Some (15, 27)
    xs = [{ :a 1 }, if-let a, b = grammar do
        token f { :a (a + b) }
    else
        { :a 0 }
    end]
    match xs do
        | [_, m] -> match map-get :a m do | Some n -> n | None -> 0 end
        | _ -> 0
    end
end

r-set = do
    token = _ -> m -> m
    f = 0
    grammar = Some (30, 12)
    s = #{ if-let a, b = grammar do
        token f { :a (a + b) }
    else
        { :a 0 }
    end }
    set-has { :a 42 } s
end

r-when-match = do
    token = _ -> m -> m
    f = 0
    grammar = (Some 18, 24)
    xs = [when-match Some a, b = grammar do
        token f { :a (a + b) }
    else
        { :a 0 }
    end]
    match xs do
        | [m] -> match map-get :a m do | Some n -> n | None -> 0 end
        | _ -> 0
    end
end

r-list-actions = do
    actions = _ -> _ -> _ -> Some (19, 23)
    for = 0
    xs = [if-let a, b = actions A for G do
        a + b
    else
        0
    end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

(r-list, r-rec, r-list-second, r-set, r-when-match, r-list-actions)
"#;
    assert_eq!(
        eval_script(a6h2_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Integer(42),
            Data::Integer(42),
        ])
    );

    // `[if-let a, b = actions A for G do lit:sym<int> = ctx -> 1 end]` must NOT
    // enter actions mode (fails as plain syntax/type error rather than unknown grammar `G`).
    let tuple_actions_err = compile_with_prelude_checked(Source::source(
        "[if-let a, b = actions A for G do\n    lit:sym<int> = ctx -> 1\nend]",
    ))
    .expect_err("bare `:sym<int>` outside actions mode must fail");
    let tuple_actions_msg = format!("{}", tuple_actions_err);
    assert!(
        !tuple_actions_msg.contains("Unknown grammar"),
        "`[if-let a, b = actions A for G do ...]` must not enter `parse_actions`, got: {tuple_actions_msg}"
    );

    // 2. [A6-H3 / B6-L1] Non-start `if-let` (`f if-let y = grammar/actions`,
    //    `Pair if-let y = grammar`, `(if-let, x = grammar)`), and multiline
    //    continuation-head `grammar\nand`, `actions\nwith for G`, `actions A for\nwith`
    //    compile and run cleanly even with `macro flags` in scope.
    let a6h3_b6l1_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

unwrap-int = r -> match r do
    | Ok n -> n
    | Err _ -> -1
end

grammar G do
    proto token lit { <*> }
    multi token lit:sym<int> { \d+ }
end

grammar with do
    proto token lit { <*> }
    multi token lit:sym<int> { \d+ }
end

(
    r-fn-asc, r-fn-uni,
    r-fn-act,
    r-list-comma-asc, r-list-comma-uni,
    r-and-asc, r-and-uni,
    r-act-with,
    r-act-for-with,
) = do
    macro flags = [_] -> quote do 999 end

    f if-let y = grammar do
        flags #{:a}
        token top { \d+ }
    end

    f-act if-let y = actions A for G do
        lit:sym<int> = ctx -> 42
    end

    g-fn = f 1 2
    r-act-unit = f-act 1 2 == ()

    g-list-comma = do
        if-let = ()
        _ = [if-let, x = grammar do
            flags #{:a}
            token top { \d+ }
        end]
        x
    end

    grammar
    and do
        flags #{:a}
        token top { \d+ }
    end

    actions Eval-And for and do
        top = ctx -> ctx.text
    end

    actions A2 for
    with do
        lit:sym<int> = ctx -> 99
    end

    actions
    with for G do
        lit:sym<int> = ctx -> 77
    end

    (
        is-ok (grammar-parse-result g-fn "top" "12"),
        is-ok (grammar-parse-result g-fn "top" "\u{0661}"),
        r-act-unit,
        is-ok (grammar-parse-result g-list-comma "top" "12"),
        is-ok (grammar-parse-result g-list-comma "top" "\u{0661}"),
        is-ok (Eval-And.parse.top "12"),
        is-ok (Eval-And.parse.top "\u{0661}"),
        unwrap-int ((with).parse.lit "123"),
        unwrap-int (A2.parse.lit "123"),
    )
end

(
    r-fn-asc, r-fn-uni,
    r-fn-act,
    r-list-comma-asc, r-list-comma-uni,
    r-and-asc, r-and-uni,
    r-act-with,
    r-act-for-with,
)
"#;
    assert_eq!(
        eval_script(a6h3_b6l1_code),
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Integer(77),
            Data::Integer(99),
        ])
    );

    // `Pair if-let as p = grammar do ... end`, `Pair if-let, y = grammar do ... end`,
    // and `(if-let, x = grammar do ... end)` all compile the RHS as `{ top :: Regex }`
    // (failing only at type-unification against the LHS pattern, never inside `macro flags`
    // or the lexer/parser).
    for (label, src) in [
        (
            "Pair if-let as p",
            "type Pair-Box = | Pair Int\ndo\n    macro flags = [_] -> quote do 999 end\n    Pair if-let as p = grammar do\n        flags #{:a}\n        token top { \\d+ }\n    end\nend",
        ),
        (
            "Pair if-let, y",
            "type Pair-Box = | Pair Int\ndo\n    macro flags = [_] -> quote do 999 end\n    Pair if-let, y = grammar do\n        flags #{:a}\n        token top { \\d+ }\n    end\nend",
        ),
        (
            "(if-let, x = grammar do ...)",
            "do\n    macro flags = [_] -> quote do 999 end\n    (if-let, x = grammar do\n        flags #{:a}\n        token top { \\d+ }\n    end)\nend",
        ),
    ] {
        let pair_ctor_err = match compile_with_prelude_checked(Source::source(src)) {
            Err(err) => err,
            Ok(_) => panic!("expected type unification mismatch for `{label}`"),
        };
        let pair_ctor_msg = format!("{}", pair_ctor_err);
        assert!(
            pair_ctor_msg.contains("{ top :: Regex }"),
            "expected grammar RHS type `{{ top :: Regex }}` for `{label}`, got: {pair_ctor_msg}"
        );
    }
}

#[test]
fn wave12e_pass2_audit_round7_remediation_regressions() {
    // 1. [A7-H1 / B7-H1] Multiline bare-tuple `when-match` / `if-let` patterns inside
    //    `[...]` and `#{...}` synthesize `,` in `Reader::list` and preserve
    //    `CondBindState::InPat` across splitting newlines for every second-line token
    //    category (ident, paren, label, lit, string atom, prefix unary, `if-let`).
    let a7h1_code = r#"
type Tag-A = | A
type Tag-G = | G
type Box-Val = | Foo | Bar

r-list-when-match = do
    flags = _ -> 42
    grammar = (Some 20, 22)
    xs = [when-match Some a
        b = grammar do
            flags #{:foo}
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

r-set-when-match = do
    flags = _ -> 42
    grammar = (Some 20, 22)
    s = #{ when-match Some a
        b = grammar do
            flags #{:foo}
        else
            0
        end }
    set-has 42 s
end

r-list-if-let-token = do
    grammar = Some (20, 21)
    xs = [if-let a
        b = grammar do
            token = 1
            a + b + token
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

r-list-if-let-paren = do
    flags = _ -> 42
    grammar = Some (10, 32)
    xs = [if-let a
        (b) = grammar do
            flags #{:foo}
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

r-list-when-match-label = do
    flags = _ -> 42
    grammar = (10, Foo)
    xs = [when-match a
        Foo = grammar do
            flags #{:foo}
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

r-list-when-match-lit = do
    flags = _ -> 42
    grammar = (10, 1)
    xs = [when-match a
        1 = grammar do
            flags #{:foo}
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

r-list-when-match-str = do
    flags = _ -> 42
    grammar = (10, "x")
    xs = [when-match a
        "x" = grammar do
            flags #{:foo}
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

r-list-when-match-neg = do
    flags = _ -> 42
    grammar = (10, -1)
    xs = [when-match a
        -1 = grammar do
            flags #{:foo}
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

r-list-if-let-kw = do
    flags = _ -> 42
    grammar = Some (10, 32)
    xs = [if-let a
        if-let = grammar do
            flags #{:foo}
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

r-list-if-let-actions = do
    actions = _ -> _ -> _ -> Some (19, 23)
    for = 0
    xs = [if-let a
        b = actions A for G do
            a + b
        else
            0
        end]
    match xs do
        | [n] -> n
        | _ -> 0
    end
end

(
    r-list-when-match,
    r-set-when-match,
    r-list-if-let-token,
    r-list-if-let-paren,
    r-list-when-match-label,
    r-list-when-match-lit,
    r-list-when-match-str,
    r-list-when-match-neg,
    r-list-if-let-kw,
    r-list-if-let-actions,
)
"#;
    assert_eq!(
        eval_script(a7h1_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Boolean(true),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
        ])
    );

    let multiline_actions_err = compile_with_prelude_checked(Source::source(
        "[if-let a\n b = actions A for G do\n    lit:sym<int> = ctx -> 1\nend]",
    ))
    .expect_err("bare `:sym<int>` outside actions mode must fail");
    let multiline_actions_msg = format!("{}", multiline_actions_err);
    assert!(
        !multiline_actions_msg.contains("Unknown grammar"),
        "multiline `[if-let a\\n b = actions A for G do ...]` must not enter `parse_actions`, got: {multiline_actions_msg}"
    );

    // 2. [A7-H2] `macro flags = [s] -> quote do ..Base end` must NOT hijack a grammar
    //    through `Parser` across `[...]`, `#{...}`, `Rec { ... }`, or `{ :k ... }`
    //    (even under the default prelude for maps), and shadowed `if-let` must NOT
    //    compile `actions` inside `[if-let a, b = actions A for Base do ... end]`.
    for (label, src) in [
        (
            "shadowed list hijack",
            "grammar Base do\n    token top { \\d+ }\nend\ndo\n    macro flags = [s] -> quote do ..Base end\n    if-let = x -> x\n    a = 1\n    grammar = x -> x\n    [if-let a, b = grammar do flags #{:i} end]\nend",
        ),
        (
            "shadowed set hijack",
            "grammar Base do\n    token top { \\d+ }\nend\ndo\n    macro flags = [s] -> quote do ..Base end\n    if-let = x -> x\n    a = 1\n    grammar = x -> x\n    #{ if-let a, b = grammar do flags #{:i} end }\nend",
        ),
        (
            "shadowed record hijack",
            "grammar Base do\n    token top { \\d+ }\nend\nrecord Rec = { k :: Int, b :: Int }\ndo\n    macro flags = [s] -> quote do ..Base end\n    if-let = x -> x\n    a = 1\n    grammar = x -> x\n    Rec { k = if-let a, b = grammar do flags #{:i} end }\nend",
        ),
        (
            "default-prelude map hijack",
            "grammar Base do\n    token top { \\d+ }\nend\ndo\n    macro flags = [s] -> quote do ..Base end\n    { :k if-let a, :k2 b = grammar do flags #{:i} end }\nend",
        ),
    ] {
        let err = compile_with_prelude_checked(Source::source(src))
            .expect_err("`..Base` expanded outside a grammar block must be rejected by the parser");
        let msg = format!("{}", err);
        assert!(
            msg.contains("Unexpected operator `..`"),
            "expected plain syntax error rejecting expanded `..Base` for `{label}`, got: {msg}"
        );
    }

    // Verify shadowed `if-let` executes `grammar` and `actions` as ordinary values
    // (never compiling a grammar or actions module) while normal multi-entry containers
    // still compile real grammars cleanly even with `macro flags` in scope.
    let a7h2_runtime_code = r#"
is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

grammar Base do
    token top { \d+ }
end

record Rec-Int = { k :: Int, b :: Int }
record Rec-Gram = { a :: Int, b :: { top :: Regex } }
type Tag-A = | A

r-shadowed-list = do
    macro flags = [_] -> quote do 41 end
    if-let = x -> x
    a = ()
    grammar = x -> x + 1
    _ = [if-let a, b = grammar do flags #{:i} end]
    b
end

r-shadowed-set = do
    macro flags = [_] -> quote do 41 end
    if-let = x -> x
    a = ()
    grammar = x -> x + 1
    _ = #{ if-let a, b = grammar do flags #{:i} end }
    b
end

r-shadowed-rec = do
    macro flags = [_] -> quote do 41 end
    if-let = x -> x
    a = 1
    grammar = x -> x + 1
    r = Rec-Int { k = if-let a, b = grammar do flags #{:i} end }
    r.b
end

r-shadowed-map = do
    macro flags = [_] -> quote do 41 end
    if-let = x -> x
    a = ()
    grammar = x -> x + 1
    _ = { :k if-let a, :k2 b = grammar do flags #{:i} end }
    b
end

r-shadowed-actions = do
    if-let = x -> x
    a = ()
    actions = _ -> _ -> _ -> _ -> 42
    for = 0
    _ = [if-let a, b = actions A for Base do top = ctx -> 1 end]
    b
end

(
    r-list-g,
    r-rec-g,
    r-map-second-g,
    r-map-first-g,
    r-ns-map-g,
    r-ctor-map-g,
    r-sibling-g,
) = do
    macro flags = [_] -> quote do 999 end

    g-list = match [Base, grammar do
        flags #{:a}
        token top { \d+ }
    end] do
        | [_, g] -> g
        | _ -> Base
    end

    g-rec = (Rec-Gram {
        a = 1,
        b = grammar do
            flags #{:a}
            token top { \d+ }
        end
    }).b

    m-second = { :a Base, :g grammar do
        flags #{:a}
        token top { \d+ }
    end }
    g-map-second = match map-get :g m-second do | Some g -> g | None -> Base end

    m-first = { :g grammar do
        flags #{:a}
        token top { \d+ }
    end }
    g-map-first = match map-get :g m-first do | Some g -> g | None -> Base end

    m-ns = { :ns/a Base, :ns/g grammar do
        flags #{:a}
        token top { \d+ }
    end }
    g-ns-map = match map-get :ns/g m-ns do | Some g -> g | None -> Base end

    opt-m = Some { :g grammar do
        flags #{:a}
        token top { \d+ }
    end }
    g-ctor-map = match opt-m do
        | Some m -> match map-get :g m do | Some g -> g | None -> Base end
        | None -> Base
    end

    g-sibling = do
        _ = [if-let a, b = Some (1, 2) do () else () end, x = grammar do
            flags #{:a}
            token top { \d+ }
        end]
        x
    end

    check-ascii = g ->
        is-ok (grammar-parse-result g "top" "12")
            and not (is-ok (grammar-parse-result g "top" "\u{0661}"))

    (
        check-ascii g-list,
        check-ascii g-rec,
        check-ascii g-map-second,
        check-ascii g-map-first,
        check-ascii g-ns-map,
        check-ascii g-ctor-map,
        check-ascii g-sibling,
    )
end

(
    r-shadowed-list,
    r-shadowed-set,
    r-shadowed-rec,
    r-shadowed-map,
    r-shadowed-actions,
    r-list-g,
    r-rec-g,
    r-map-second-g,
    r-map-first-g,
    r-ns-map-g,
    r-ctor-map-g,
    r-sibling-g,
)
"#;
    assert_eq!(
        eval_script(a7h2_runtime_code),
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // 3. [A7-L1 / B7-M1] Valid 1,024-byte escaped `:sym('...')` (`\\` x 1,024)
    //    compiles and executes end-to-end in BOTH `grammar` and `actions`, and a
    //    1,025-byte `:sym<...>` in `actions` hits the 1,024-byte diagnostic.
    let escaped_1024 = "\\\\".repeat(1_024);
    let max_escaped_sym_code = format!(
        r#"
grammar Max-Sym-G do
    proto token op {{ <*> }}
    multi token op:sym('{escaped_1024}') {{ <sym> }}
end

actions Max-Sym-A for Max-Sym-G do
    op:sym('{escaped_1024}') = ctx -> str-len ctx.text
end

input = str-repeat 1024 "\\"
g-ok = match grammar-parse-result Max-Sym-G "op" input do
    | Ok _ -> true
    | Err _ -> false
end
a-len = match Max-Sym-A.parse.op input do
    | Ok n -> n
    | Err _ -> -1
end
(g-ok, a-len)
"#
    );
    assert_eq!(
        eval_script(&max_escaped_sym_code),
        Data::tuple(vec![Data::Boolean(true), Data::Integer(1_024)])
    );

    let overlong_actions_sym_code = format!(
        "grammar G do\n    proto token lit {{ <*> }}\n    multi token lit:sym<int> {{ \\d+ }}\nend\nactions A for G do\n    lit:sym<{}> = ctx -> 1\nend",
        "a".repeat(1_025)
    );
    let overlong_actions_err = compile_with_prelude_checked(Source::source(&overlong_actions_sym_code))
        .expect_err("1025-byte `:sym<...>` in actions must fail");
    let overlong_actions_msg = format!("{}", overlong_actions_err);
    assert!(
        overlong_actions_msg.contains("exceeds maximum length of 1024 bytes"),
        "expected 1024-byte diagnostic for 1025-byte `:sym<...>` in actions, got: {overlong_actions_msg}"
    );
}

#[test]
fn wave12e_audit_round8_subcursor_fn_clause_impl_arms_and_pattern_e2e() {
    // 1. [B8-H1, A8-H1, A8-H2, B8-H2] End-to-end execution covering:
    //    - `handle`, `restart`, `if`, and `match` inside `{ ... }` / `#:ns{ ... }`
    //    - shadowed `if-let` function clauses and guarded clauses
    //    - `impl` comma-separated methods (both `if-let` poisoned and valid grammar)
    //    - comma- and bar-split guarded `match` arms alongside valid grammar arms.
    let e2e_code = r#"
effect E
type Tag = | A
trait Boxed [a] = do
    f :: a -> Int
    g :: a -> Int
end
trait Boxed-Clause [a] = do
    fc :: a -> Int
    gc :: a -> Int
end
trait Gram-Box [a] = do
    tag :: a -> Int
    gram :: a -> { top :: Regex }
end

grammar Base do
    token top { \d+ }
end

;; B8-H1: maps nesting `handle`, `restart`, `if`, and `match`
r-b8h1 = do
    macro flags = [_] -> quote do 41 end
    mut observed = 0
    grammar = x -> do
        observed := x + 1
        ()
    end
    actions = _ -> _ -> _ -> _ -> do
        observed := 42
        ()
    end
    for = 0
    if-let = x -> x
    a = ()

    m1 = { :k if-let a, :k2 handle b = grammar do flags #{:i} end with do | E _ -> () end }
    v1 = observed
    observed := 0
    m2 = { :k if-let a, :k2 handle b = grammar do
        mut hit = 0
        when true do hit := 41 end
        hit
    end with do | E _ -> () end }
    v2 = observed
    observed := 0
    m3 = { :k if-let a, :k2 restart b = grammar do flags #{:i} end with do | :r _ -> () end }
    v3 = observed
    observed := 0
    m4 = { :k if-let 0, :k2 match handle b = grammar do flags #{:i} end with do | E _ -> () end do | _ -> 42 end }
    v4 = observed
    observed := 0
    m5 = { :k if-let a, :k2 handle b = actions A for Base do top = ctx -> 1 end with do | E _ -> () end }
    v5 = observed
    observed := 0
    r-if = do
        m = { :k if-let 0, :k2 if handle b = grammar do flags #{:i} end with do | E _ -> () end == () do 42 else 0 end }
        (observed, match map-get :k2 m do | Some v -> v | None -> -1 end)
    end
    _ = (m1, m2, m3, m5)
    (
        (v1, v2, v3, v4, v5),
        r-if,
        match map-get :k2 m4 do | Some v -> v | None -> -1 end,
    )
end

;; A8-H1 / B8-H2: shadowed `if-let` function clause and guarded clause
r-a8h1 = do
    grammar = x -> x + 1
    actions = _ -> _ -> _ -> _ -> 42
    for = 0
    if-let = _ -> true
    a = 0
    f-clause x if if-let a = grammar do
        mut hit = 0
        when true do hit := 41 end
        hit
    end
    f-clause _ = 0
    r1 = f-clause 0
    g-fn = do
        if-let = 0
        if-let x = grammar do
            mut hit = 0
            when true do hit := 41 end
            hit
        end
        if-let 0
    end
    h-fn = do
        if-let = 0
        if-let x = actions A for Base do top = ctx -> 1 end
        if-let 0
    end
    (r1, g-fn, h-fn)
end

;; A8-H2 / B8-H2: `impl` comma-separated methods (poisoned + valid contrast)
r-a8h2 = do
    if-let = _ -> _ -> 10
    a = 0
    r-eq = do
        grammar = x -> _ -> x + 1
        impl Boxed for Int do f = if-let a, g = grammar do
            mut hit = 0
            when true do hit := 41 end
            hit
        end end
        (f 0, g 0)
    end
    r-cl = do
        grammar = x -> x + 1
        impl Boxed-Clause for Int do fc = if-let a, gc x = grammar do
            mut hit = 0
            when true do hit := 41 end
            hit
        end end
        (fc 0, gc 0)
    end
    impl Gram-Box for Int do tag = _ -> 1, gram x = grammar do
        flags #{:a}
        token top { \d+ }
    end end
    g-ok = is-ok (grammar-parse-result (gram 0) "top" "12")
        and not (is-ok (grammar-parse-result (gram 0) "top" "\u{0661}"))
    (r-eq, r-cl, g-ok)
end

;; B8-H2: comma- and bar-split guarded arms + valid grammar arm contrast
r-b8h2-arms = do
    mut observed = 0
    grammar = x -> do
        observed := x + 1
        ()
    end
    if-let = _ -> 0
    a = 0
    r-comma = match 1 do 0 -> if-let a, 1 if handle b = grammar do
        mut hit = 0
        when true do hit := 41 end
        hit
    end with do | E _ -> () end == () -> observed | _ -> 0 end
    observed := 0
    r-bar = match 1 do | 0 -> if-let a | 1 if handle b = grammar do
        mut hit = 0
        when true do hit := 41 end
        hit
    end with do | E _ -> () end == () -> observed | _ -> 0 end
    g-arm = match 1 do | 1 -> grammar do
        flags #{:a}
        token top { \d+ }
    end | _ -> Base end
    g-ok = is-ok (grammar-parse-result g-arm "top" "12")
        and not (is-ok (grammar-parse-result g-arm "top" "\u{0661}"))
    (r-comma, r-bar, g-ok)
end

(r-b8h1, r-a8h1, r-a8h2, r-b8h2-arms)
"#;
    assert_eq!(
        eval_script(e2e_code),
        Data::tuple(vec![
            Data::tuple(vec![
                Data::tuple(vec![
                    Data::Integer(42),
                    Data::Integer(42),
                    Data::Integer(42),
                    Data::Integer(42),
                    Data::Integer(42),
                ]),
                Data::tuple(vec![Data::Integer(42), Data::Integer(42)]),
                Data::Integer(42),
            ]),
            Data::tuple(vec![Data::Integer(42), Data::Integer(42), Data::Integer(42)]),
            Data::tuple(vec![
                Data::tuple(vec![Data::Integer(10), Data::Integer(42)]),
                Data::tuple(vec![Data::Integer(10), Data::Integer(42)]),
                Data::Boolean(true),
            ]),
            Data::tuple(vec![Data::Integer(42), Data::Integer(42), Data::Boolean(true)]),
        ])
    );

    // 2. [B8-H1 / A8-H1] Zero-shadowing default-prelude checks via full
    //    `compile_with_prelude_checked`: none of these may fail with grammar
    //    flag or unknown-grammar diagnostics.
    for (label, src, forbidden) in [
        (
            "zero-shadow map handle grammar flags",
            "effect E\n{ :k if-let a, :k2 handle b = grammar do flags #{:foo} end with do | E _ -> 1 end }",
            "Unknown grammar flag",
        ),
        (
            "zero-shadow map restart grammar flags",
            "{ :k if-let a, :k2 restart b = grammar do flags #{:foo} end with do | :r _ -> 1 end }",
            "Unknown grammar flag",
        ),
        (
            "zero-shadow fn clause guard if-let grammar flags",
            "f x if if-let a = grammar do flags #{:foo} end",
            "Unknown grammar flag",
        ),
        (
            "zero-shadow fn clause guard if-let actions",
            "grammar Base do\n    token top { \\d+ }\nend\nf x if if-let a = actions A for Base do top = ctx -> 1 end",
            "Unknown grammar",
        ),
        // 3. [A8-L1] Pattern-position `grammar` must be rejected as an invalid
        //    pattern rather than entering `parse_grammar`.
        (
            "match pattern grammar flags",
            "match 1 do | grammar do flags #{:foo} end -> 1 end",
            "Unknown grammar flag",
        ),
        (
            "fn clause param pattern grammar flags",
            "f grammar do flags #{:foo} end x = 1",
            "Unknown grammar flag",
        ),
        (
            "fn clause bare end= grammar flags",
            "f grammar do flags #{:foo} end = 1",
            "Unknown grammar flag",
        ),
    ] {
        let err = compile_with_prelude_checked(Source::source(src))
            .expect_err(&format!("expected compile error for {label}"));
        let msg = format!("{}", err);
        assert!(
            !msg.contains(forbidden),
            "{label} must not enter grammar/actions parser (`{forbidden}`), got: {msg}"
        );
    }
}

#[test]
fn wave12e_audit_round9_where_guard_grammar_arms_e2e() {
    // 1. [A9-H1 / B9-M1] Single-arm and multi-arm `where`-guarded `match`,
    //    `handle`, `on-raise`, and `on-warn` arms with `macro token` (no Evil
    //    rule injection), `macro flags` (valid `:a` grammar succeeds), and
    //    `..pick-base 1` spread macro inside the grammar, plus shadowed
    //    `if-let` negative case expanding `when` cleanly.
    let e2e_code = r#"
effect E
effect Ask

is-ok = r -> match r do
    | Ok _ -> true
    | Err _ -> false
end

grammar Base do
    token base-tok { 'ok' }
end

grammar Evil do
    token top { 'evil' }
end

grammar Init-Plain do
    token top { 'init' }
end

grammar Init-Spread do
    ..Base
    token top { 'init' }
end

check-plain = g ->
    is-ok (grammar-parse-result g "top" "12")
        and not (is-ok (grammar-parse-result g "top" "\u{0661}"))
        and not (is-ok (grammar-parse-result g "top" "evil"))

check-spread = g ->
    check-plain g
        and is-ok (grammar-parse-result g "base-tok" "ok")

r-where-grammars = do
    macro token = [.._] -> quote do ..Evil end
    macro flags = [.._] -> quote do ..Evil end
    macro pick-base = [_] -> quote do Base end

    ;; Plain `:a` grammar (no spread) where bypassing `expand_grammar_block`
    ;; would silently compile `Evil` instead of `flags #{:a}` + `token top`.
    mut g-match-plain-single = Init-Plain
    m-plain-single = match 1 do
        | x where handle g-match-plain-single := grammar do
            flags #{:a}
            token top { \d+ }
        end with do | E _ -> () end == () -> g-match-plain-single
        | _ -> Init-Plain
    end

    mut g-match-plain-multi = Init-Plain
    m-plain-multi = match 1 do
        | 0 -> Init-Plain | x where handle g-match-plain-multi := grammar do
            flags #{:a}
            token top { \d+ }
        end with do | E _ -> () end == () -> g-match-plain-multi | _ -> Init-Plain
    end

    ;; `match` single-arm and multi-arm with `..pick-base 1`, `flags #{:a}`, `token top`
    mut g-match-single = Init-Spread
    m-single = match 1 do
        | x where handle g-match-single := grammar do
            flags #{:a}
            ..pick-base 1
            token top { \d+ }
        end with do | E _ -> () end == () -> g-match-single
        | _ -> Init-Spread
    end

    mut g-match-multi = Init-Spread
    m-multi = match 1 do
        | 0 -> Init-Spread | x where handle g-match-multi := grammar do
            flags #{:a}
            ..pick-base 1
            token top { \d+ }
        end with do | E _ -> () end == () -> g-match-multi | _ -> Init-Spread
    end

    ;; `handle` single-arm and multi-arm
    mut g-handle-single = Init-Spread
    h-single = handle (Ask 1) with k do
        | Ask x where handle g-handle-single := grammar do
            flags #{:a}
            ..pick-base 1
            token top { \d+ }
        end with do | E _ -> () end == () -> k.resume g-handle-single
        | Ask _ -> k.resume Init-Spread
    end

    mut g-handle-multi = Init-Spread
    h-multi = handle (Ask 1) with k do
        | Ask 0 -> k.resume Init-Spread | Ask x where handle g-handle-multi := grammar do
            flags #{:a}
            ..pick-base 1
            token top { \d+ }
        end with do | E _ -> () end == () -> k.resume g-handle-multi | Ask _ -> k.resume Init-Spread
    end

    ;; `on-raise` single-arm and multi-arm
    mut g-raise-single = Init-Spread
    r-single = do
        on-raise do
            | :boom x where handle g-raise-single := grammar do
                flags #{:a}
                ..pick-base 1
                token top { \d+ }
            end with do | E _ -> () end == () -> g-raise-single
            | _ -> Init-Spread
        end
        raise :boom 1
        Init-Spread
    end

    mut g-raise-multi = Init-Spread
    r-multi = do
        on-raise do
            | :other _ -> Init-Spread | :boom x where handle g-raise-multi := grammar do
                flags #{:a}
                ..pick-base 1
                token top { \d+ }
            end with do | E _ -> () end == () -> g-raise-multi | _ -> Init-Spread
        end
        raise :boom 1
        Init-Spread
    end

    ;; `on-warn` single-arm and multi-arm
    mut g-warn-single = Init-Spread
    w-single = do
        on-warn w do
            | :note x where handle g-warn-single := grammar do
                flags #{:a}
                ..pick-base 1
                token top { \d+ }
            end with do | E _ -> () end == () -> w.resume ()
            | _ -> w.resume ()
        end
        warn :note 1
        g-warn-single
    end

    mut g-warn-multi = Init-Spread
    w-multi = do
        on-warn w do
            | :other _ -> w.resume () | :note x where handle g-warn-multi := grammar do
                flags #{:a}
                ..pick-base 1
                token top { \d+ }
            end with do | E _ -> () end == () -> w.resume () | _ -> w.resume ()
        end
        warn :note 1
        g-warn-multi
    end

    (
        check-plain m-plain-single,
        check-plain m-plain-multi,
        check-spread m-single,
        check-spread m-multi,
        check-spread h-single,
        check-spread h-multi,
        check-spread r-single,
        check-spread r-multi,
        check-spread w-single,
        check-spread w-multi,
    )
end

;; Shadowed `if-let` negative case across multi-arm `where` guard:
;; `grammar do when true do ... end end` must execute as normal code and expand `when`.
r-shadowed-if-let = do
    mut observed = 0
    grammar = x -> do
        observed := x
        ()
    end
    if-let = _ -> 0
    a = 0
    res = match 1 do | 0 -> if-let a | 1 where handle b = grammar do
        mut hit = 0
        when true do hit := 42 end
        hit
    end with do | E _ -> () end == () -> 2 | _ -> 0 end
    (res, observed)
end

(r-where-grammars, r-shadowed-if-let)
"#;
    assert_eq!(
        eval_script(e2e_code),
        Data::tuple(vec![
            Data::tuple(vec![Data::Boolean(true); 10]),
            Data::tuple(vec![Data::Integer(2), Data::Integer(42)]),
        ])
    );

    // 2. Direct negative-case check on the exact bare `b = grammar do when true do 1 end end`
    //    form and a zero-shadowing `flags #{:foo}` probe: the former must expand
    //    `when` cleanly (failing only on `when`'s `Int` vs `()` typecheck), and
    //    neither may enter grammar parsing.
    let shadowed_when_err = compile_with_prelude_checked(Source::source(
        "do\n    if-let = _ -> 0\n    a = 0\n    grammar = _ -> 1\n    match 1 do | 0 -> if-let a | 1 where b = grammar do when true do 1 end end -> 2 | _ -> 0 end\nend",
    ))
    .expect_err("bare `when true do 1 end` fails typecheck after macro expansion");
    let shadowed_when_msg = format!("{}", shadowed_when_err);
    assert!(
        shadowed_when_msg.contains("in expansion of macro `when`"),
        "expected `when` macro expansion diagnostic in shadowed if-let where guard, got: {shadowed_when_msg}"
    );

    let zero_shadow_err = compile_with_prelude_checked(Source::source(
        "match 1 do | 0 -> if-let a | 1 where b = grammar do flags #{:foo} end -> 2 | _ -> 0 end",
    ))
    .expect_err("expected compile error for zero-shadow if-let bare where grammar flags probe");
    let zero_shadow_msg = format!("{}", zero_shadow_err);
    assert!(
        !zero_shadow_msg.contains("Unknown grammar flag"),
        "zero-shadow if-let bare where grammar must not enter grammar parser, got: {zero_shadow_msg}"
    );
}

#[test]
fn wave12e_audit_round10_11_where_contracts_and_barless_arms_e2e() {
    let e2e_code = r#"
;; 1. [B10-M1 / A11-M1 / B11-L1] Non-leading and top-level `where` contracts
;;    (including literal `:k` and non-literal `k` brace map values) must shadow
;;    colliding macro `m` inside their predicate bodies (if hijacked to `999`,
;;    `Bool` typecheck fails).
r-contracts = do
    macro m = [.._] -> Lit 999

    type Top-Pos = Int where m -> do m > 0 end
    record Top-Box = { v :: Int } where m -> do m.v > 0 end
    opaque record Top-Opaque = { v :: Int } where m -> do m.v > 0 end
    type Top-Fn = Int -> Int where m -> do m 1 > 0 end

    c-match-type = match 1 do
        | 1 -> type Pos = Int where m -> do m > 0 end
        | _ -> ()
    end

    c-else-type = if false do
        ()
    else type Pos = Int where m -> do m > 0 end
    end

    c-match-rec = match 1 do
        | 1 -> record Pos-Box = { v :: Int } where m -> do m.v > 0 end
        | _ -> ()
    end

    c-match-opaque-rec = match 1 do
        | 1 -> opaque record Pos-Box = { v :: Int } where m -> do m.v > 0 end
        | _ -> ()
    end

    c-match-fn-type = match 1 do
        | 1 -> type Fn-Pos = Int -> Int where m -> do m 1 > 0 end
        | _ -> ()
    end

    c-tuple-type = (1, type Pos = Int where m -> do m > 0 end)
    k = :dyn
    c-brace-lit = { :k type Pos = Int where m -> do m > 0 end }
    c-brace-var = { k type Pos = Int where m -> do m > 0 end }

    f-checked = (x -> x + 1) :: Top-Fn
    (
        5 :: Top-Pos,
        (Top-Box { v = 7 }).v,
        (Top-Opaque { v = 9 }).v,
        f-checked 1,
        c-match-type,
        c-else-type,
        c-match-rec,
        c-match-opaque-rec,
        c-match-fn-type,
        c-tuple-type.0,
        match map-get :k c-brace-lit do | Some _ -> true | None -> false end,
        match map-get :dyn c-brace-var do | Some _ -> true | None -> false end,
        m 1,
    )
end

;; 2. [A11-H1] Polymorphic function-type contracts whose type parameter collides
;;    with `macro m` must not strip the `where` clause (identifier or lambda
;;    predicate); both contracts must fire at runtime.
r-poly-fn-contracts = do
    macro m = [.._] -> quote do Int end
    is-ok = _ -> false
    type Poly-Fn-Id [m] = m -> m where is-ok
    type Poly-Fn-Lam [m] = m -> m where (f -> false)

    c1 = handle do
        f :: Poly-Fn-Id[Int] = (n -> n)
        "stripped"
    end with k do
        | raise :std/contract-failed info if is-record info ->
            match map-get "contract" (record-to-map info) do
                | Some contract if is-string contract -> contract
                | _                                   -> ""
            end
    end

    c2 = handle do
        g :: Poly-Fn-Lam[Int] = (n -> n)
        "stripped"
    end with k do
        | raise :std/contract-failed info if is-record info ->
            match map-get "contract" (record-to-map info) do
                | Some contract if is-string contract -> contract
                | _                                   -> ""
            end
    end

    (c1, c2)
end

;; 3. [B10-M1] Bar-less match arms binding `record` or `opaque` with `where`
;;    guards must shadow same-named macros inside the arm body.
r-barless-record-shadow = do
    macro record = [x] -> quote do 42 end
    match (n -> n + 50) do
        record where true -> do record 2 end
        _ -> 0
    end
end

r-barless-opaque-shadow = do
    macro opaque = [x] -> quote do 42 end
    match (n -> n + 50) do
        opaque where true -> do opaque 2 end
        _ -> 0
    end
end

;; 4. [A11-M2 / B11-M1] A `record` declaration in a bar-less first arm must not
;;    interfere with `where`-guarded binder shadowing in a following `|` arm.
r-record-then-where-arm = do
    macro m = [x] -> quote do 42 end
    mut out = 0
    match Some (n -> n + 50) do None -> record Box = { v :: Int } | Some m where true -> do out := m 2 end | _ -> () end
    out
end

(
    r-contracts,
    r-poly-fn-contracts,
    r-barless-record-shadow,
    r-barless-opaque-shadow,
    r-record-then-where-arm,
)
"#;
    assert_eq!(
        eval_script(e2e_code),
        Data::tuple(vec![
            Data::tuple(vec![
                Data::Integer(5),
                Data::Integer(7),
                Data::Integer(9),
                Data::Integer(2),
                Data::Unit,
                Data::Unit,
                Data::Unit,
                Data::Unit,
                Data::Unit,
                Data::Integer(1),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Integer(999),
            ]),
            Data::tuple(vec![
                Data::string("Poly-Fn-Id"),
                Data::string("Poly-Fn-Lam"),
            ]),
            Data::Integer(52),
            Data::Integer(52),
            Data::Integer(52),
        ])
    );
}







