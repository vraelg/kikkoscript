//! Integration tests for compiler diagnostics, macro-expansion provenance
//! traces, and incremental session / REPL live redefinition.

use kikkoscript::{typecheck_with_prelude, Data, Session, Source};

#[test]
fn macro_provenance_trace_reports_single_expansion_on_type_error() {
    let src = Source::source(
        r#"
macro bad-add = [x] -> quote { $x + "oops" }
bad-add 41
"#,
    );
    let err = typecheck_with_prelude(src).expect_err("type error inside macro must fail");
    let rendered = err.to_string();
    assert!(
        rendered.contains("note: in expansion of macro `bad-add` at"),
        "expected macro provenance trace in diagnostic:\n{}",
        rendered
    );
    assert!(
        err.notes
            .iter()
            .any(|n| n.span.macro_trace().iter().any(|(m, _)| m == "bad-add")),
        "expected structured MacroOrigin trace on diagnostic note"
    );
}

#[test]
fn macro_provenance_trace_reports_nested_expansions_inner_to_outer() {
    let src = Source::source(
        r#"
macro inner-boom = [x] -> quote { $x + "bad" }
macro outer-wrap = [y] -> quote { inner-boom $y }
outer-wrap 99
"#,
    );
    let err = typecheck_with_prelude(src).expect_err("nested macro type error must fail");
    let rendered = err.to_string();
    let inner_pos = rendered
        .find("note: in expansion of macro `inner-boom` at")
        .unwrap_or_else(|| panic!("missing inner-boom trace:\n{}", rendered));
    let outer_pos = rendered
        .find("note: in expansion of macro `outer-wrap` at")
        .unwrap_or_else(|| panic!("missing outer-wrap trace:\n{}", rendered));
    assert!(
        inner_pos < outer_pos,
        "expected inner macro frame before outer macro frame:\n{}",
        rendered
    );
}

#[test]
fn macro_provenance_trace_reports_unbound_variable_in_macro_output() {
    let src = Source::source(
        r#"
macro emit-missing = [] -> quote { nonexistent-var + 1 }
emit-missing
"#,
    );
    let err = typecheck_with_prelude(src).expect_err("unbound variable inside macro must fail");
    let rendered = err.to_string();
    assert!(
        rendered.contains("note: in expansion of macro `emit-missing` at"),
        "expected macro provenance trace on hoist error:\n{}",
        rendered
    );
}

#[test]
fn session_live_redefinition_updates_dependent_functions_and_types() {
    let mut sess = Session::with_prelude().expect("prelude session");

    sess.eval_str("f = x -> x + 1").unwrap();
    sess.eval_str("g = x -> f x * 2").unwrap();
    sess.eval_str("h = x -> g x + 1").unwrap();
    sess.eval_str("captured = f 5").unwrap();
    assert_eq!(sess.eval_str("h 5").unwrap(), Data::Integer(13));

    // Redefine `f` with new implementation; `g` and `h` must pick it up.
    sess.eval_str("f = x -> x + 10").unwrap();
    assert_eq!(sess.eval_str("g 5").unwrap(), Data::Integer(30));
    assert_eq!(sess.eval_str("h 5").unwrap(), Data::Integer(31));
    assert_eq!(sess.eval_str("captured").unwrap(), Data::Integer(6));

    // Redefine `f` with a new signature and verify a polymorphic wrapper
    // (`wrap`) updates both at runtime and in static `:type` inference while
    // `captured` remains `Int`.
    sess.eval_str("wrap = x -> f x").unwrap();
    assert_eq!(sess.type_of("wrap").unwrap().to_string(), "Int -> Int");

    sess.eval_str("f = s -> s + \"-ok\"").unwrap();
    assert_eq!(
        sess.eval_str("wrap \"hi\"").unwrap(),
        Data::string("hi-ok")
    );
    assert_eq!(
        sess.type_of("wrap").unwrap().to_string(),
        "String -> String"
    );
    assert_eq!(sess.type_of("captured").unwrap().to_string(), "Int");

    // `user_bindings` reports only user-defined names, excluding prelude.
    let user_names = sess.user_bindings();
    assert_eq!(user_names, vec!["captured", "f", "g", "h", "wrap"]);
}
