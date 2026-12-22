//! Integration tests for compiler diagnostics, macro-expansion provenance
//! traces, and incremental session / REPL live redefinition.

use kikkoscript::{typecheck_with_prelude, Data, Session, Source};

#[test]
fn macro_provenance_trace_reports_single_expansion_on_type_error() {
    let src = Source::source(
        r#"
macro bad-add = [x] -> quote do $x + "oops" end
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
        err.notes()
            .iter()
            .any(|n| n.span.macro_trace().iter().any(|(m, _)| m == "bad-add")),
        "expected structured MacroOrigin trace on diagnostic note"
    );
}

#[test]
fn macro_provenance_trace_reports_nested_expansions_inner_to_outer() {
    let src = Source::source(
        r#"
macro inner-boom = [x] -> quote do $x + "bad" end
macro outer-wrap = [y] -> quote do inner-boom $y end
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
macro emit-missing = [] -> quote do nonexistent-var + 1 end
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

    sess.eval_str("f = s -> s ~ \"-ok\"").unwrap();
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

#[test]
fn inspect_analyze_document_extracts_symbols_hover_definitions_and_macro_diagnostics() {
    let src = Source::named(
        r#"type Color = | Red | Green | Blue
effect Log
macro id-mac = [x] -> x
double = x -> x * 2
res = double 21
use-first = xs -> first xs
res
"#,
        "sample.kk",
    );
    let analysis = kikkoscript::analyze_document(src);
    assert!(
        analysis.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        analysis.diagnostics
    );
    assert_eq!(analysis.document_type.as_deref(), Some("Int"));

    let sym_names: Vec<&str> = analysis.symbols.iter().map(|s| s.name.as_str()).collect();
    assert!(sym_names.contains(&"Color"), "{:?}", sym_names);
    assert!(sym_names.contains(&"Log"), "{:?}", sym_names);
    assert!(sym_names.contains(&"id-mac"), "{:?}", sym_names);
    assert!(sym_names.contains(&"double"), "{:?}", sym_names);
    assert!(sym_names.contains(&"res"), "{:?}", sym_names);

    // Line 4 (`res = double 21`): hover over `double` (col 6..12) and jump to line 3.
    let hover = analysis.hover_at(4, 8).expect("hover on double reference");
    assert!(
        hover.contents.contains("double :: Int -> Int"),
        "unexpected hover: {}",
        hover.contents
    );
    let def = analysis
        .definition_at(4, 8)
        .expect("definition link for double");
    assert_eq!(def.target.start_line, 3);
    assert_eq!(def.target.start_col, 0);

    // Line 5 (`use-first = xs -> first xs`): hover over prelude `first` shows effect row.
    let first_hover = analysis
        .hover_at(5, 19)
        .expect("hover on prelude `first` reference");
    assert!(
        first_hover.contents.contains(":std/empty-list"),
        "expected effect row on prelude hover: {}",
        first_hover.contents
    );

    // Error inside a macro produces a structured diagnostic with macro provenance.
    let broken = Source::named(
        "macro bad = [x] -> quote do $x + \"no\" end\nvalid = 42\nbad valid\n",
        "broken.kk",
    );
    let broken_analysis = kikkoscript::analyze_document(broken);
    assert!(!broken_analysis.diagnostics.is_empty());
    assert!(
        broken_analysis.diagnostics[0]
            .macro_trace
            .iter()
            .any(|f| f.macro_name == "bad"),
        "expected macro trace in inspect diagnostic: {:?}",
        broken_analysis.diagnostics
    );
    // Partial hover on `valid` on line 1 still works despite line 2 type error.
    let partial_hover = broken_analysis
        .hover_at(1, 2)
        .expect("partial hover on valid binding");
    assert!(
        partial_hover.contents.contains("valid :: Int"),
        "unexpected partial hover: {}",
        partial_hover.contents
    );
}

#[test]
fn inspect_typed_side_table_powers_record_field_and_narrowed_symbol_hovers() {
    let src = Source::named(
        concat!(
            "record Cfg = { host :: String, port :: Int }\n",
            "cfg = Cfg { host = \"localhost\", port = 8080 }\n",
            "h = cfg.host\n",
            "describe :: Int | String -> String\n",
            "describe x = if is-int x do to-string (x + 1) else x end\n",
            "h\n",
        ),
        "side_table.kk",
    );
    let analysis = kikkoscript::analyze_document(src);
    assert!(
        analysis.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        analysis.diagnostics
    );

    // Line 2 (`h = cfg.host`): hover over `.host` (col 8..12) returns `host :: String`.
    let field_hover = analysis
        .hover_at(2, 9)
        .expect("hover on record field projection `cfg.host`");
    assert!(
        field_hover.contents.contains("host :: String"),
        "expected record field type in hover, got: {}",
        field_hover.contents
    );

    // Line 4 (`describe x = if is-int x do to-string (x + 1) else x end`):
    // Hover over narrowed `x` inside `do` branch (col 39) shows `Int`, and in `else` (col 51) shows `String`.
    let then_hover = analysis
        .hover_at(4, 39)
        .expect("hover on occurrence-narrowed `x` in then branch");
    assert!(
        then_hover.contents.contains("x :: Int"),
        "expected narrowed Int hover in then branch, got: {}",
        then_hover.contents
    );
    let else_hover = analysis
        .hover_at(4, 51)
        .expect("hover on occurrence-narrowed `x` in else branch");
    assert!(
        else_hover.contents.contains("x :: String"),
        "expected narrowed String hover in else branch, got: {}",
        else_hover.contents
    );
}


