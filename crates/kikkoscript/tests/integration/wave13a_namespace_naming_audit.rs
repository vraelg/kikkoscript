//! Wave 13A Pass 2 integration tests for the Clojure / Rich Hickey namespace
//! naming audit across `std.fmt`, `std.term`, `std.map`, `std.stream`,
//! `std.ord`, `std.supervisor`, `std.pred`, `std.spec`, `std.cli`, `std.ii`,
//! and `std.grammar`.
//!
//! Verifies:
//! - Every retired stuttered, ambiguous, or duplicate export (47 renamed
//!   symbols plus 1 ambiguity guard `std.fmt.lines`, 1 retired duplicate alias
//!   `std.spec.spec-pred`, and 1 private backing helper `std.spec.mk-pred`)
//!   fails cleanly to resolve via both `use std.<mod>.{ <old> }` and qualified
//!   `std.<mod>.<old>`.
//! - Every canonical replacement works end-to-end across all 11 audited
//!   modules, including clean coexistence with prelude functions
//!   (`prelude.concat`, `prelude.dedupe`, `prelude.complement`) and
//!   `std.grammar.default-opts`.
//! - `kk doc` (`extract_module_doc`) projects `@pub { local as exported }`
//!   export aliases across `std-spec.kk`, `std-fmt.kk`, `std-crypto.kk`,
//!   file-level `@pub` modules, and inline `module do ... end` modules.

use kikkoscript::{
    analyze_document, compile_with_prelude_checked, extract_module_doc, host::Host,
    render_module_markdown, Source,
};

#[test]
fn wave13a_pass2_retired_stutter_and_duplicate_exports_rejected() {
    let retired_exports: &[(&str, &str)] = &[
        // std.fmt (11: 10 stuttered `fmt-*` plus ambiguous `lines`)
        ("std.fmt", "fmt-concat"),
        ("std.fmt", "fmt-join"),
        ("std.fmt", "fmt-lines"),
        ("std.fmt", "lines"),
        ("std.fmt", "fmt-bracket"),
        ("std.fmt", "fmt-kv"),
        ("std.fmt", "fmt-indent"),
        ("std.fmt", "fmt-pad-left"),
        ("std.fmt", "fmt-pad-right"),
        ("std.fmt", "fmt-pad-left-with"),
        ("std.fmt", "fmt-pad-right-with"),
        // std.term (5)
        ("std.term", "term-size"),
        ("std.term", "term-write"),
        ("std.term", "term-read-event"),
        ("std.term", "pad-left"),
        ("std.term", "pad-right"),
        // std.map (2)
        ("std.map", "select-map"),
        ("std.map", "select-all-map"),
        // std.stream (3)
        ("std.stream", "run-stream"),
        ("std.stream", "dedupe"),
        ("std.stream", "chunk"),
        // std.ord (2)
        ("std.ord", "reverse-ord"),
        ("std.ord", "then-ord"),
        // std.supervisor (1)
        ("std.supervisor", "default-supervisor-opts"),
        // std.pred (5)
        ("std.pred", "pred-and"),
        ("std.pred", "pred-or"),
        ("std.pred", "pred-not"),
        ("std.pred", "pred-all"),
        ("std.pred", "pred-any"),
        // std.spec (14 renames + 1 retired duplicate alias + 1 private helper check)
        ("std.spec", "spec-pred"),
        ("std.spec", "mk-pred"),
        ("std.spec", "regex-spec"),
        ("std.spec", "one-of-spec"),
        ("std.spec", "in-range-spec"),
        ("std.spec", "spec-and"),
        ("std.spec", "spec-all"),
        ("std.spec", "spec-or"),
        ("std.spec", "spec-option"),
        ("std.spec", "spec-result"),
        ("std.spec", "spec-by"),
        ("std.spec", "spec-prism"),
        ("std.spec", "spec-keys"),
        ("std.spec", "assert-spec"),
        ("std.spec", "coll-of"),
        ("std.spec", "coll-bounded"),
        // std.cli (2)
        ("std.cli", "default-cmd"),
        ("std.cli", "parse-env-args"),
        // std.ii (2)
        ("std.ii", "parse-strict"),
        ("std.ii", "get-kw"),
        // std.grammar (1)
        ("std.grammar", "offset-to-line-col"),
        // std.par (3 retired stutter exports)
        ("std.par", "par-map"),
        ("std.par", "par-filter"),
        ("std.par", "par-flat-map"),
    ];

    for &(module, sym) in retired_exports {
        let import_case = format!("use {}.{{ {} }}\n_ = {}", module, sym, sym);
        let qual_case = format!("_ = {}.{}", module, sym);
        for case in [import_case, qual_case] {
            let err = compile_with_prelude_checked(Source::source(&case)).expect_err(&format!(
                "retired export `{}.{}` must be rejected: `{}`",
                module, sym, case
            ));
            let rendered = err.to_string();
            assert!(
                rendered.contains("referenced before assignment")
                    || rendered.contains("Undefined")
                    || rendered.contains("Unknown")
                    || rendered.contains("Unbound")
                    || rendered.contains("not exported")
                    || rendered.contains("does not export")
                    || rendered.contains("Missing")
                    || rendered.contains("field")
                    || rendered.contains("Name"),
                "expected unbound/unexported diagnostic for `{}.{}`, got: {}",
                module,
                sym,
                rendered
            );
        }
    }
}

#[test]
fn wave13a_pass2_hickey_clean_names_end_to_end_across_all_audited_modules() {
    let mut host = Host::sandbox(5_000_000).with_args(["--help"]);
    let checks: Vec<bool> = host
        .eval_str_as(
            r#"
use std.fmt as fmt
use std.term as term
use std.map as smap
use std.stream.{..}
use std.ord as ord
use std.supervisor as sup
use std.grammar as gram
use std.pred as pred
use std.pred.{ Accepts }
use std.spec as spec
use std.cli as cli
use std.ii as ii

;; 1. `std.fmt` (all 10 renamed builders including `join-lines` + coexistence with `prelude.concat`)
fmt-ok =
    concat [[1, 2], [3]] == [1, 2, 3]
    and fmt.concat [1, 2, 3] == "123"
    and fmt.join ", " [1, 2, 3] == "1, 2, 3"
    and fmt.join-lines ["a", "b"] == "a\nb"
    and fmt.bracket "[" "]" "x" == "[x]"
    and fmt.kv "port" 443 == "port = 443"
    and fmt.indent 2 "a\n\nb" == "  a\n\n  b"
    and fmt.pad-left 4 "7" == "   7"
    and fmt.pad-right 4 "7" == "7   "
    and fmt.pad-left 2 "hello" == "hello"
    and fmt.pad-right 2 "hello" == "hello"
    and fmt.pad-left-with 5 "0" "42" == "00042"
    and fmt.pad-right-with 6 "." "hi" == "hi...."
    and fmt.int-to-hex-padded 4 255 == "00ff"
    and fmt.int-to-hex-padded 4 (-1) == "-0001"

;; 2. `std.term` (all 5 renamed functions: `size`, `write`, `read-event`, `pad-width-left`, `pad-width-right`)
((term-dims, term-ev), term-frames) = term.with-mock-term (80, 24) [Ev-Key (Key-Char "k")] (-> do
    dims = term.size ()
    _ = term.write "frame-hi"
    ev = term.read-event 50
    (dims, ev)
end)
term-ok =
    term-dims == (80, 24)
    and term-ev == Ev-Key (Key-Char "k")
    and term-frames == ["frame-hi"]
    and term.pad-width-left 5 "漢字漢" == " 漢字"
    and term.pad-width-right 5 "漢字漢" == "漢字 "
    and str-display-width (term.pad-width-left 4 "\x1B[31mabcdef\x1B[0m") == 4
    and str-display-width (term.pad-width-right 4 "\x1B[31mabcdef\x1B[0m") == 4

;; 3. `std.map` (`select`, `select-all`)
schema = Map-Select-Spec { required = [:a], defaults = { :b 2 } }
sel = smap.select schema { :a 1, :c 3 }
sel-all = smap.select-all schema { :a 1, :c 3 }
map-ok =
    sel.selected == { :a 1, :b 2 }
    and sel.missing == []
    and sel.excess == { :c 3 }
    and sel-all.selected == { :a 1, :b 2, :c 3 }
    and sel-all.missing == []

;; 4. `std.stream` (`deduping`, `chunking`, `run`, and zero shadowing of `prelude.dedupe`)
(_, ran-sum) = run-state 0 (-> run (filtering is-odd |> then-flow (taking 2)) (n -> modify-state (acc -> acc + n)) [2, 3, 4, 5, 7])
stream-ok =
    dedupe [1, 1, 2, 2, 1] == [1, 2, 1]
    and into-list deduping [1, 1, 2, 2, 1] == [1, 2, 1]
    and into-list (chunking 2) [1, 2, 3, 4, 5] == [[1, 2], [3, 4], [5]]
    and ran-sum == 8

;; 5. `std.ord` (`reverse`, `then-compare`)
record Host-Port = { host :: String, port :: Int }
cmp-hp = ord.compare-by .host ord.compare-str |> ord.then-compare (ord.compare-by .port (ord.reverse ord.compare-int))
sorted-hp = ord.sort-with cmp-hp [
    Host-Port { host = "a", port = 80 },
    Host-Port { host = "b", port = 80 },
    Host-Port { host = "a", port = 443 },
]
ord-ok =
    map (h -> "${h.host}:${h.port}") sorted-hp == ["a:443", "a:80", "b:80"]
    and ord.sort-with (ord.reverse ord.compare-int) [1, 4, 2, 3] == [4, 3, 2, 1]

;; 6. `std.supervisor` (`default-opts`, coexisting with `std.grammar.default-opts`)
sup-rep = sup.supervise sup.default-opts [sup.child-spec "w" Temporary (_ -> 99)]
sup-ok =
    sup.default-opts.max-restarts == 3
    and gram.default-opts.max-depth > 0
    and sup-rep.restarts == 0
    and map-get "w" sup-rep.results == Some (Child-Ok 99)

;; 7. `std.pred` (`both`, `either`, `complement`, `all-of`, `any-of`)
is-small-even = pred.both is-even (pred.matches (pred.in-range 1 10))
pred-ok =
    is-small-even 4
    and not (is-small-even 12)
    and pred.either (pred.eq-to 1) (pred.eq-to 3) 3
    and pred.complement is-even 3
    and complement is-even 3
    and pred.all-of [pred.not-eq 0, pred.matches (pred.in-range 1 10)] 5
    and pred.any-of [pred.eq-to 9, pred.eq-to 5] 5

;; 8. `std.spec` (`pred`, `from-regex`, `one-of`, `in-range`, `and-of`, `all-of`,
;;    `or-of`, `option`, `result`, `by`, `prism`, `list-of`, `list-bounded`,
;;    `keys`, `assert-valid`)
s-pos = spec.pred :n/pos "positive" (n -> n > 0)
s-word = spec.from-regex :s/word "word" /^<[a..z]>+$/
s-env = spec.one-of :s/env "env" #{:dev, :prod}
s-port = spec.in-range :s/port "port" 1 65535
s-and = spec.and-of :n/pos-even [s-pos, spec.pred :n/even "even" is-even]
s-or = spec.or-of :s/port-or-zero [(:zero, spec.pred :n/zero "zero" (n -> n == 0)), (:port, s-port)]
s-rec = spec.all-of :s/hp [
    spec.by :s/host .host s-word,
    spec.by :s/port .port s-port,
]
as-int :: (Int | String) -> Option[Int]
as-int = x -> if is-int x do Some x else None end
s-keys = spec.keys :s/cfg (Keys-Spec {
    req = [:k/port],
    opt = [],
    specs = { :k/port (spec.prism :k/port "Int" as-int s-port) },
    closed = true,
})
valid-cfg :: Map[Keyword, Int | String] = { :k/port 443 }
recovered = do
    on-raise do
        | (:std.spec/invalid, _) -> 8080
    end
    spec.assert-valid s-port 0
end
spec-ok =
    spec.is-valid s-pos 5
    and spec.is-valid s-word "kikko"
    and spec.is-valid s-env :prod
    and spec.is-valid s-port 443
    and spec.is-valid s-and 4
    and not (spec.is-valid s-and 3)
    and spec.is-valid s-or 0
    and spec.is-valid s-or 80
    and spec.is-valid (spec.option s-port) None
    and spec.is-valid (spec.option s-port) (Some 80)
    and spec.is-valid (spec.result s-port s-word) (Ok 80)
    and spec.is-valid (spec.result s-port s-word) (Err "bad")
    and spec.is-valid s-rec (Host-Port { host = "edge", port = 443 })
    and spec.is-valid s-keys valid-cfg
    and spec.is-valid (spec.list-of :s/ports s-port) [80, 443]
    and spec.is-valid (spec.list-bounded :s/ports 1 (Some 2) s-port) [80, 443]
    and not (spec.is-valid (spec.list-bounded :s/ports 1 (Some 2) s-port) [])
    and spec.assert-valid s-port 443 == 443
    and recovered == 8080

;; 9. `std.cli` (`cmd-spec`, `parse-os-args`)
cli-ok = match cli.parse-os-args (cli.cmd-spec "ctl" "Control CLI") do
    | Cli-Help txt -> str-contains "ctl -- Control CLI" txt
    | _ -> false
end

;; 10. `std.ii` (`parse-with-strict`, `get-keyword`)
ii-handlers = {
    "double" (v -> match v do
        | II-Int n -> Ok (II-Int (n * 2))
        | _ -> Err "expected Int"
    end),
}
ii-doc = unwrap (ii.parse-with-strict ii-handlers "{ :cfg/port #double 221 }")
ii-ok =
    (ii.get-keyword :cfg/port ii-doc |?> ii.as-int) == Some 442
    and is-err (ii.parse-with-strict ii-handlers "{ :cfg/port #unknown 1 }")

;; 11. `std.grammar` (`offset-to-loc` matching `span-to-loc`)
gram-idx = gram.make-line-index "a\nbc"
gram-ok =
    gram.offset-to-loc gram-idx 3 == Source-Loc { line = 2, col = 2, offset = 3 }
    and gram.span-to-loc gram-idx 0 3 == (
        Source-Loc { line = 1, col = 1, offset = 0 },
        Source-Loc { line = 2, col = 2, offset = 3 },
    )

[fmt-ok, term-ok, map-ok, stream-ok, ord-ok, sup-ok, pred-ok, spec-ok, cli-ok, ii-ok, gram-ok]
"#,
        )
        .expect("all 11 audited std.* modules must work cleanly with Hickey-clean names");

    assert_eq!(checks, vec![true; 11]);
}

#[test]
fn wave13a_pass2_docgen_projects_pub_export_aliases_for_stdlib_and_file_modules() {
    fn find_std_submodule<'a>(
        doc: &'a kikkoscript::ModuleDoc,
        sub_name: &str,
    ) -> &'a kikkoscript::DocumentSymbolInfo {
        let std_mod = doc
            .symbols
            .iter()
            .find(|s| s.name == "std")
            .expect("expected top-level `std` module symbol");
        std_mod
            .children
            .iter()
            .find(|s| s.name == sub_name)
            .unwrap_or_else(|| panic!("expected `std.{}` module symbol", sub_name))
    }

    // 1. `std-spec.kk`: `pred` is documented and private backing `mk-pred` is not.
    let spec_doc = extract_module_doc(Source::named(
        include_str!("../../src/std-spec.kk"),
        "crates/kikkoscript/src/std-spec.kk",
    ));
    assert!(
        spec_doc.diagnostics.is_empty(),
        "expected zero diagnostics for std-spec.kk, got {:?}",
        spec_doc.diagnostics
    );
    let spec_mod = find_std_submodule(&spec_doc, "spec");
    let spec_names: Vec<&str> = spec_mod.children.iter().map(|c| c.name.as_str()).collect();
    assert!(
        spec_names.contains(&"pred"),
        "expected `pred` in std.spec docs, got {:?}",
        spec_names
    );
    assert!(
        !spec_names.contains(&"mk-pred"),
        "private `mk-pred` must not appear in std.spec docs, got {:?}",
        spec_names
    );
    let spec_pred = spec_mod
        .children
        .iter()
        .find(|c| c.name == "pred")
        .expect("std.spec.pred symbol");
    assert!(
        spec_pred
            .doc
            .as_deref()
            .is_some_and(|d| d.contains("pure predicate function")),
        "expected preserved doc comment on projected `pred`, got {:?}",
        spec_pred.doc
    );
    let spec_md = render_module_markdown(&spec_doc);
    assert!(
        spec_md.contains("`std.spec.pred`") && spec_md.contains("std.spec.pred :: "),
        "expected `std.spec.pred` heading and signature in rendered markdown"
    );
    assert!(
        !spec_md.contains("mk-pred"),
        "private `mk-pred` must not leak into rendered std-spec.kk markdown"
    );

    // 2. `std-fmt.kk`: `to-string` is documented and private `fmt-to-string` is not.
    let fmt_doc = extract_module_doc(Source::named(
        include_str!("../../src/std-fmt.kk"),
        "crates/kikkoscript/src/std-fmt.kk",
    ));
    assert!(
        fmt_doc.diagnostics.is_empty(),
        "expected zero diagnostics for std-fmt.kk, got {:?}",
        fmt_doc.diagnostics
    );
    let fmt_mod = find_std_submodule(&fmt_doc, "fmt");
    let fmt_names: Vec<&str> = fmt_mod.children.iter().map(|c| c.name.as_str()).collect();
    assert!(
        fmt_names.contains(&"to-string"),
        "expected `to-string` in std.fmt docs, got {:?}",
        fmt_names
    );
    assert!(
        !fmt_names.contains(&"fmt-to-string"),
        "private `fmt-to-string` must not appear in std.fmt docs, got {:?}",
        fmt_names
    );
    let fmt_md = render_module_markdown(&fmt_doc);
    assert!(
        fmt_md.contains("`std.fmt.to-string`") && fmt_md.contains("std.fmt.to-string :: "),
        "expected `std.fmt.to-string` heading and signature in rendered markdown"
    );
    assert!(
        !fmt_md.contains("fmt-to-string"),
        "private `fmt-to-string` must not leak into rendered std-fmt.kk markdown"
    );

    // 3. `std-crypto.kk`: public aliases (`sha256`, `ed25519-verify`, `blake3-hex`,
    //    `secret-ct-eq`, ...) are documented and private `c-*` bindings are not.
    let crypto_doc = extract_module_doc(Source::named(
        include_str!("../../src/std-crypto.kk"),
        "crates/kikkoscript/src/std-crypto.kk",
    ));
    assert!(
        crypto_doc.diagnostics.is_empty(),
        "expected zero diagnostics for std-crypto.kk, got {:?}",
        crypto_doc.diagnostics
    );
    let crypto_mod = find_std_submodule(&crypto_doc, "crypto");
    let crypto_names: Vec<&str> = crypto_mod
        .children
        .iter()
        .map(|c| c.name.as_str())
        .collect();
    for expected in ["sha256", "ed25519-verify", "blake3-hex", "secret-ct-eq"] {
        assert!(
            crypto_names.contains(&expected),
            "expected `{}` in std.crypto docs, got {:?}",
            expected,
            crypto_names
        );
    }
    for forbidden in ["c-sha256", "c-ed25519-verify", "c-blake3-hex", "c-secret-ct-eq"] {
        assert!(
            !crypto_names.contains(&forbidden),
            "private `{}` must not appear in std.crypto docs, got {:?}",
            forbidden,
            crypto_names
        );
    }
    assert!(
        crypto_names.iter().all(|n| !n.starts_with("c-")),
        "no private `c-*` binding should appear in std.crypto docs, got {:?}",
        crypto_names
    );
    let crypto_md = render_module_markdown(&crypto_doc);
    for expected in [
        "`std.crypto.sha256`",
        "`std.crypto.ed25519-verify`",
        "`std.crypto.blake3-hex`",
        "`std.crypto.secret-ct-eq`",
    ] {
        assert!(
            crypto_md.contains(expected),
            "expected `{}` in rendered std-crypto.kk markdown",
            expected
        );
    }
    assert!(
        !crypto_md.contains("std.crypto.c-")
            && !crypto_md.contains("`c-")
            && !crypto_md.contains("c-ed25519-verify"),
        "private `c-*` names must not leak into rendered std-crypto.kk markdown"
    );

    // 4. File-level `@pub { helper as public-fn, ... }` parity (alias-only,
    //    dual own+alias export, opaque type alias, macro alias, and private hiding).
    let file_mod_src = r#";;;; Top-level file module with aliased `@pub` exports.

@pub {
    helper as public-fn,
    dual,
    dual as dual-alias,
    Local-Box as Public-Box,
    local-mac as public-mac,
    nested,
}

;;; Private unexported helper.
hidden-fn :: Int -> Int
hidden-fn = x -> x - 1

;;; Doubles an integer.
helper :: Int -> Int
helper = x -> hidden-fn (x * 2 + 1)

;;; Adds ten.
dual :: Int -> Int
dual = x -> x + 10

;;; Opaque value wrapper.
opaque record Local-Box[a] = { inner :: a }

;;; Compile-time increment macro.
macro local-mac = [x] -> quote ($x + 1)

nested = module do
    @pub { priv-op as pub-op, shared, shared as shared-alias }
    ;;; Computes square.
    priv-op :: Int -> Int
    priv-op = n -> n * n
    ;;; Identity function.
    shared :: a -> a
    shared = x -> x
end
"#;
    let file_doc = extract_module_doc(Source::named(file_mod_src, "src/aliased-api.kk"));
    assert!(
        file_doc.diagnostics.is_empty(),
        "expected zero diagnostics for aliased-api.kk, got {:?}",
        file_doc.diagnostics
    );
    let top_names: Vec<&str> = file_doc.symbols.iter().map(|s| s.name.as_str()).collect();
    for expected in ["public-fn", "dual", "dual-alias", "Public-Box", "public-mac", "nested"] {
        assert!(
            top_names.contains(&expected),
            "expected `{}` in top-level file module docs, got {:?}",
            expected,
            top_names
        );
    }
    for forbidden in ["hidden-fn", "helper", "Local-Box", "local-mac"] {
        assert!(
            !top_names.contains(&forbidden),
            "private/local `{}` must not appear in top-level file module docs, got {:?}",
            forbidden,
            top_names
        );
    }
    let pub_fn_sym = file_doc
        .symbols
        .iter()
        .find(|s| s.name == "public-fn")
        .expect("public-fn symbol");
    assert_eq!(pub_fn_sym.doc.as_deref(), Some("Doubles an integer."));
    let pub_box_sym = file_doc
        .symbols
        .iter()
        .find(|s| s.name == "Public-Box")
        .expect("Public-Box symbol");
    assert_eq!(
        pub_box_sym.detail.as_deref(),
        Some("opaque record Public-Box[a]")
    );

    let nested_mod = file_doc
        .symbols
        .iter()
        .find(|s| s.name == "nested")
        .expect("nested module symbol");
    let nested_names: Vec<&str> = nested_mod.children.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(nested_names, vec!["pub-op", "shared", "shared-alias"]);

    let file_md = render_module_markdown(&file_doc);
    assert!(
        file_md.contains("public-fn :: Int -> Int")
            && file_md.contains("dual :: Int -> Int")
            && file_md.contains("dual-alias :: Int -> Int")
            && file_md.contains("opaque record Public-Box[a]")
            && file_md.contains("macro public-mac")
            && file_md.contains("nested.pub-op :: Int -> Int")
            && file_md.contains("nested.shared-alias :: "),
        "rendered markdown missing projected aliases:\n{}",
        file_md
    );
    for forbidden in ["hidden-fn", "helper", "Local-Box", "local-mac", "priv-op"] {
        assert!(
            !file_md.contains(forbidden),
            "private local `{}` leaked into rendered markdown:\n{}",
            forbidden,
            file_md
        );
    }
}

#[test]
fn wave13a_pass2_analyze_document_keeps_local_symbols_completions_and_signatures_unprojected() {
    let src = r#";;;; Unprojected inspect surface regression fixture.

@pub {
    helper as public-fn,
    dual,
    dual as dual-alias,
    Local-Box as Public-Box,
    local-mac as public-mac,
    inner as pub-mod,
}

;;; Helper doc comment for in-file callers.
helper :: Int -> Int
helper = x -> x + 1

;;; Dual-exported incrementer.
dual :: Int -> Int
dual = x -> x + 2

;;; Local opaque box.
opaque record Local-Box[a] = { val :: a }

;;; Local macro.
macro local-mac = [x] -> quote ($x + 1)

inner = module do
    @pub { f as pub-f }
    ;;; Nested public helper.
    f :: Int -> Int
    f = n -> n * 3
    priv = n -> n - 1
end

sample = inner.pub-f (helper 41)
_ = local-mac 1
"#;

    let analysis = analyze_document(Source::named(src, "src/unprojected-surface.kk"));
    assert!(
        analysis.diagnostics.is_empty(),
        "expected zero diagnostics, got {:?}",
        analysis.diagnostics
    );

    // 1. `analysis.symbols` preserves unprojected local declaration names with
    //    unique `selection_range`s and records aliases on `exported_names`.
    let sym_names: Vec<&str> = analysis.symbols.iter().map(|s| s.name.as_str()).collect();
    for expected in ["helper", "dual", "Local-Box", "local-mac", "inner", "sample"] {
        assert!(
            sym_names.contains(&expected),
            "expected local declaration `{}` in analysis.symbols, got {:?}",
            expected,
            sym_names
        );
    }
    for alias in [
        "public-fn",
        "dual-alias",
        "Public-Box",
        "public-mac",
        "pub-mod",
    ] {
        assert!(
            !sym_names.contains(&alias),
            "export alias `{}` must not appear in analysis.symbols, got {:?}",
            alias,
            sym_names
        );
    }

    let mut seen_ranges = std::collections::BTreeSet::new();
    for s in &analysis.symbols {
        assert!(
            seen_ranges.insert((s.selection_range.start_byte, s.selection_range.end_byte)),
            "duplicate selection_range found in analysis.symbols for `{}`",
            s.name
        );
    }

    let helper_sym = analysis
        .symbols
        .iter()
        .find(|s| s.name == "helper")
        .expect("helper symbol");
    assert!(helper_sym.is_public);
    assert_eq!(helper_sym.exported_names, vec!["public-fn"]);

    let dual_sym = analysis
        .symbols
        .iter()
        .find(|s| s.name == "dual")
        .expect("dual symbol");
    assert!(dual_sym.is_public);
    assert_eq!(dual_sym.exported_names, vec!["dual", "dual-alias"]);

    let sample_sym = analysis
        .symbols
        .iter()
        .find(|s| s.name == "sample")
        .expect("sample symbol");
    assert!(!sample_sym.is_public);
    assert!(sample_sym.exported_names.is_empty());

    let inner_sym = analysis
        .symbols
        .iter()
        .find(|s| s.name == "inner")
        .expect("inner symbol");
    assert!(inner_sym.is_public);
    assert_eq!(inner_sym.exported_names, vec!["pub-mod"]);
    let inner_f = inner_sym
        .children
        .iter()
        .find(|c| c.name == "f")
        .expect("unprojected child `f` inside `inner`");
    assert!(inner_f.is_public);
    assert_eq!(inner_f.exported_names, vec!["pub-f"]);

    // 2. `analysis.completions` offers in-file local bindings and never
    //    advertises unbound top-level export aliases.
    let comp_labels: Vec<&str> = analysis
        .completions
        .iter()
        .map(|c| c.label.as_str())
        .collect();
    for expected in ["helper", "local-mac", "Local-Box", "inner", "dual"] {
        assert!(
            comp_labels.contains(&expected),
            "expected `{}` in completions",
            expected
        );
    }
    for forbidden in [
        "public-fn",
        "Public-Box",
        "public-mac",
        "pub-mod",
        "dual-alias",
    ] {
        assert!(
            !comp_labels.contains(&forbidden),
            "unbound export alias `{}` must not appear in completions",
            forbidden
        );
    }

    // 3. `analysis.signatures` attaches `helper`'s doc comment to `helper`
    //    and registers `inner.pub-f` (never unbound `public-fn` or `pub-mod.pub-f`).
    let helper_sig = analysis
        .signatures
        .iter()
        .find(|s| s.name == "helper")
        .expect("signature entry for `helper`");
    assert_eq!(
        helper_sig.documentation.as_deref(),
        Some("Helper doc comment for in-file callers.")
    );
    let inner_pub_f_sig = analysis
        .signatures
        .iter()
        .find(|s| s.name == "inner.pub-f")
        .expect("signature entry for `inner.pub-f`");
    assert_eq!(
        inner_pub_f_sig.documentation.as_deref(),
        Some("Nested public helper.")
    );
    for forbidden in ["public-fn", "pub-mod.pub-f", "inner.f", "inner.priv"] {
        assert!(
            !analysis.signatures.iter().any(|s| s.name == forbidden),
            "unexpected signature entry `{}`",
            forbidden
        );
    }
}

#[test]
fn wave13a_pass2_pub_alias_projection_resists_nested_and_flat_dos() {
    fn count_symbols(syms: &[kikkoscript::DocumentSymbolInfo]) -> usize {
        syms.iter().map(|s| 1 + count_symbols(&s.children)).sum()
    }

    // 1. 12-deep nested `mod` blocks each re-exporting its child under 4 aliases
    //    (4^13 potential billion-laughs expansion) with an early type error.
    let mut nested_src = String::from("_ = 1 + \"early-type-error\"\n");
    nested_src.push_str("@pub { m1 as r1, m1 as r2, m1 as r3, m1 as r4 }\n");
    for depth in 1..=12 {
        let indent = "    ".repeat(depth - 1);
        nested_src.push_str(&format!("{}m{} = module do\n", indent, depth));
        let child_indent = "    ".repeat(depth);
        if depth < 12 {
            let next = depth + 1;
            nested_src.push_str(&format!(
                "{}@pub {{ m{} as a{}-1, m{} as a{}-2, m{} as a{}-3, m{} as a{}-4 }}\n",
                child_indent, next, depth, next, depth, next, depth, next, depth
            ));
        } else {
            nested_src.push_str(&format!(
                "{}@pub {{ leaf as l1, leaf as l2, leaf as l3, leaf as l4 }}\n",
                child_indent
            ));
            nested_src.push_str(&format!("{}leaf = x -> x + 1\n", child_indent));
        }
    }
    for depth in (1..=12).rev() {
        let indent = "    ".repeat(depth - 1);
        nested_src.push_str(&format!("{}end\n", indent));
    }

    let nested_source = Source::named(&nested_src, "src/nested-dos.kk");
    let nested_analysis = analyze_document(std::sync::Arc::clone(&nested_source));
    let nested_ast_count = count_symbols(&nested_analysis.symbols);
    assert!(
        nested_ast_count <= 32,
        "unprojected analyze_document must stay linear in AST size, got {} nodes",
        nested_ast_count
    );

    let nested_doc = extract_module_doc(nested_source);
    let nested_doc_count = count_symbols(&nested_doc.symbols);
    assert!(
        nested_doc_count > 0 && nested_doc_count <= 4_096,
        "extract_module_doc must strictly bound billion-laughs output to <= 4096 nodes, got {}",
        nested_doc_count
    );

    // 2. Flat `@pub` exporting one symbol under 500 aliases with a large doc comment.
    let mut flat_src = String::from("@pub {\n");
    for i in 0..500 {
        flat_src.push_str(&format!("    target as alias-{},\n", i));
    }
    flat_src.push_str("}\n");
    for _ in 0..256 {
        flat_src.push_str(";;; Large documentation line padding for byte-budget testing.\n");
    }
    flat_src.push_str("target :: Int -> Int\ntarget = x -> x + 1\n");

    let flat_source = Source::named(&flat_src, "src/flat-dos.kk");
    let flat_analysis = analyze_document(std::sync::Arc::clone(&flat_source));
    assert_eq!(flat_analysis.symbols.len(), 1);
    assert!(
        flat_analysis.symbols[0].exported_names.len() <= 64,
        "per-symbol exported_names cap must bound 500 aliases to <= 64, got {}",
        flat_analysis.symbols[0].exported_names.len()
    );

    let flat_doc = extract_module_doc(flat_source);
    assert!(
        !flat_doc.symbols.is_empty() && flat_doc.symbols.len() <= 64,
        "extract_module_doc must stay bounded for flat 500-alias input, got {}",
        flat_doc.symbols.len()
    );
    assert_eq!(flat_doc.symbols[0].name, "alias-0");
}

#[test]
fn wave13a_pass2_qualified_signature_byte_budget_resists_nested_and_flat_doc_fanout() {
    const MAX_QUALIFIED_SIGNATURE_BYTES: usize = 512 * 1024;
    const MAX_DOCGEN_PROJECTION_BYTES: usize = 2 * 1024 * 1024;

    fn signature_entry_weight(entry: &kikkoscript::SignatureEntry) -> usize {
        std::mem::size_of::<kikkoscript::SignatureEntry>()
            + entry.name.len() * 2
            + entry.signature.len()
            + entry.documentation.as_ref().map_or(0, String::len)
    }

    fn count_symbols(syms: &[kikkoscript::DocumentSymbolInfo]) -> usize {
        syms.iter().map(|s| 1 + count_symbols(&s.children)).sum()
    }

    fn symbol_doc_bytes(syms: &[kikkoscript::DocumentSymbolInfo]) -> usize {
        syms.iter()
            .map(|s| {
                s.doc.as_ref().map_or(0, String::len) + symbol_doc_bytes(&s.children)
            })
            .sum()
    }

    // Build a ~128 KiB `;;;` doc comment block (129 lines * 1021 bytes = 131,708 bytes).
    let doc_chunk = "a".repeat(1020);
    let append_large_doc = |buf: &mut String, indent: &str| {
        for _ in 0..129 {
            buf.push_str(indent);
            buf.push_str(";;; ");
            buf.push_str(&doc_chunk);
            buf.push('\n');
        }
    };

    // 1. Nested 2-level alias fan-out (`m1` -> `m2` with 4 aliases -> `m3` with 63
    //    aliases -> unaliased `f` with a ~128 KiB `;;;` doc comment).
    //    4 + (4 * 63) = 256 alias slots; without a qualified signature byte cap,
    //    `f`'s unaliased branch would clone the 128 KiB doc 252 times (~32 MiB).
    let mut nested_src = String::from("m1 = module do\n");
    nested_src.push_str("    @pub { m2 as a0, m2 as a1, m2 as a2, m2 as a3 }\n");
    nested_src.push_str("    m2 = module do\n");
    nested_src.push_str("        @pub {\n");
    for i in 0..63 {
        nested_src.push_str(&format!("            m3 as b{},\n", i));
    }
    nested_src.push_str("        }\n");
    nested_src.push_str("        m3 = module do\n");
    nested_src.push_str("            @pub { f }\n");
    append_large_doc(&mut nested_src, "            ");
    nested_src.push_str("            f :: Int -> Int\n");
    nested_src.push_str("            f = x -> x + 1\n");
    nested_src.push_str("        end\n");
    nested_src.push_str("    end\n");
    nested_src.push_str("end\n");

    let nested_source = Source::named(&nested_src, "src/nested-sig-doc-dos.kk");
    let nested_analysis = analyze_document(std::sync::Arc::clone(&nested_source));
    assert!(
        nested_analysis.diagnostics.is_empty(),
        "expected zero diagnostics for nested fan-out fixture, got {:?}",
        nested_analysis.diagnostics
    );

    let nested_m2 = &nested_analysis.symbols[0].children[0];
    let nested_m3 = &nested_m2.children[0];
    let nested_f = &nested_m3.children[0];
    assert_eq!(nested_m2.exported_names.len(), 4);
    assert_eq!(nested_m3.exported_names.len(), 63);
    assert_eq!(nested_f.name, "f");
    assert!(nested_f.is_public, "expected public leaf `f` inside `m3`");
    assert!(
        nested_f.exported_names.is_empty(),
        "expected unaliased leaf `f`, got {:?}",
        nested_f.exported_names
    );
    let nested_f_doc_len = nested_f.doc.as_ref().map_or(0, String::len);
    assert!(
        nested_f_doc_len >= 128 * 1024,
        "expected ~128 KiB doc comment attached to nested `f`, got {} bytes",
        nested_f_doc_len
    );

    let nested_qualified: Vec<&kikkoscript::SignatureEntry> = nested_analysis
        .signatures
        .iter()
        .filter(|s| s.name.starts_with("m1."))
        .collect();
    assert!(
        !nested_qualified.is_empty() && nested_qualified.len() <= 3,
        "expected 1..=3 qualified signatures for 128 KiB leaf under 512 KiB cap, got {}",
        nested_qualified.len()
    );
    assert_eq!(nested_qualified[0].name, "m1.a0.b0.f");
    let nested_qualified_bytes: usize = nested_qualified
        .iter()
        .map(|s| signature_entry_weight(s))
        .sum();
    assert!(
        nested_qualified_bytes <= MAX_QUALIFIED_SIGNATURE_BYTES,
        "nested qualified signature bytes ({}) must stay <= {}",
        nested_qualified_bytes,
        MAX_QUALIFIED_SIGNATURE_BYTES
    );
    let nested_total_sig_bytes: usize = nested_analysis
        .signatures
        .iter()
        .map(signature_entry_weight)
        .sum();
    assert!(
        nested_total_sig_bytes <= MAX_QUALIFIED_SIGNATURE_BYTES,
        "nested total signature bytes ({}) must stay <= {}",
        nested_total_sig_bytes,
        MAX_QUALIFIED_SIGNATURE_BYTES
    );

    let nested_doc = extract_module_doc(nested_source);
    assert!(
        nested_doc.diagnostics.is_empty(),
        "expected zero diagnostics from extract_module_doc on nested fan-out, got {:?}",
        nested_doc.diagnostics
    );
    let nested_doc_nodes = count_symbols(&nested_doc.symbols);
    assert!(
        nested_doc_nodes > 0 && nested_doc_nodes <= 4_096,
        "extract_module_doc nested node count must stay bounded, got {}",
        nested_doc_nodes
    );
    let nested_doc_bytes = symbol_doc_bytes(&nested_doc.symbols);
    assert!(
        nested_doc_bytes <= MAX_DOCGEN_PROJECTION_BYTES,
        "extract_module_doc nested doc bytes ({}) must stay <= {}",
        nested_doc_bytes,
        MAX_DOCGEN_PROJECTION_BYTES
    );

    // 2. Flat 64-alias nested module (`m1` exporting `f` under 64 aliases with a
    //    ~128 KiB `;;;` doc comment; without the byte cap this would allocate ~8 MiB).
    let mut flat_nested_src = String::from("m1 = module do\n    @pub {\n");
    for i in 0..64 {
        flat_nested_src.push_str(&format!("        f as a{},\n", i));
    }
    flat_nested_src.push_str("    }\n");
    append_large_doc(&mut flat_nested_src, "    ");
    flat_nested_src.push_str("    f :: Int -> Int\n");
    flat_nested_src.push_str("    f = x -> x + 1\n");
    flat_nested_src.push_str("end\n");

    let flat_nested_source = Source::named(&flat_nested_src, "src/flat-nested-sig-doc-dos.kk");
    let flat_nested_analysis = analyze_document(std::sync::Arc::clone(&flat_nested_source));
    assert!(
        flat_nested_analysis.diagnostics.is_empty(),
        "expected zero diagnostics for flat 64-alias nested fixture, got {:?}",
        flat_nested_analysis.diagnostics
    );

    let flat_f = &flat_nested_analysis.symbols[0].children[0];
    assert_eq!(flat_f.name, "f");
    assert_eq!(flat_f.exported_names.len(), 64);
    let flat_f_doc_len = flat_f.doc.as_ref().map_or(0, String::len);
    assert!(
        flat_f_doc_len >= 128 * 1024,
        "expected ~128 KiB doc comment attached to flat nested `f`, got {} bytes",
        flat_f_doc_len
    );

    let flat_qualified: Vec<&kikkoscript::SignatureEntry> = flat_nested_analysis
        .signatures
        .iter()
        .filter(|s| s.name.starts_with("m1."))
        .collect();
    assert!(
        !flat_qualified.is_empty() && flat_qualified.len() <= 3,
        "expected 1..=3 qualified signatures for flat 64-alias 128 KiB leaf, got {}",
        flat_qualified.len()
    );
    assert_eq!(flat_qualified[0].name, "m1.a0");
    let flat_qualified_bytes: usize = flat_qualified
        .iter()
        .map(|s| signature_entry_weight(s))
        .sum();
    assert!(
        flat_qualified_bytes <= MAX_QUALIFIED_SIGNATURE_BYTES,
        "flat qualified signature bytes ({}) must stay <= {}",
        flat_qualified_bytes,
        MAX_QUALIFIED_SIGNATURE_BYTES
    );
    let flat_total_sig_bytes: usize = flat_nested_analysis
        .signatures
        .iter()
        .map(signature_entry_weight)
        .sum();
    assert!(
        flat_total_sig_bytes <= MAX_QUALIFIED_SIGNATURE_BYTES,
        "flat total signature bytes ({}) must stay <= {}",
        flat_total_sig_bytes,
        MAX_QUALIFIED_SIGNATURE_BYTES
    );

    let flat_nested_doc = extract_module_doc(flat_nested_source);
    assert!(
        flat_nested_doc.diagnostics.is_empty(),
        "expected zero diagnostics from extract_module_doc on flat 64-alias nested fixture, got {:?}",
        flat_nested_doc.diagnostics
    );
    let flat_m1 = &flat_nested_doc.symbols[0];
    assert!(
        !flat_m1.children.is_empty() && flat_m1.children.len() <= 16,
        "extract_module_doc must cap flat 64-alias 128 KiB clones by byte budget, got {}",
        flat_m1.children.len()
    );
    let flat_doc_bytes = symbol_doc_bytes(&flat_nested_doc.symbols);
    assert!(
        flat_doc_bytes <= MAX_DOCGEN_PROJECTION_BYTES,
        "extract_module_doc flat nested doc bytes ({}) must stay <= {}",
        flat_doc_bytes,
        MAX_DOCGEN_PROJECTION_BYTES
    );

    // 3. Deep nested modules with long identifiers (`depth = 32`, ~1.2 KiB each):
    //    cumulative `nested_prefix` allocations (`sum_{k=2}^{32} 1204*k ≈ 634 KiB`)
    //    exceed the 512 KiB qualified byte budget before reaching the leaf, so
    //    prefix construction stops cleanly without unbounded `format!` growth.
    let seg_pad = "x".repeat(1200);
    let mod_name = |d: usize| format!("m{}-{}", d, seg_pad);
    let mut deep_src = String::new();
    for d in 0..32 {
        deep_src.push_str(&format!("{} = module do\n", mod_name(d)));
        if d + 1 < 32 {
            deep_src.push_str(&format!("    @pub {{ {} }}\n", mod_name(d + 1)));
        } else {
            deep_src.push_str("    @pub { leaf }\n");
            deep_src.push_str("    leaf :: Int -> Int\n");
            deep_src.push_str("    leaf = x -> x + 1\n");
        }
    }
    for _ in 0..32 {
        deep_src.push_str("end\n");
    }

    let deep_source = Source::named(&deep_src, "src/deep-long-prefix-dos.kk");
    let deep_analysis = analyze_document(std::sync::Arc::clone(&deep_source));
    assert!(
        deep_analysis.diagnostics.is_empty(),
        "expected zero diagnostics for deep long-prefix fixture, got {:?}",
        deep_analysis.diagnostics
    );
    let deep_root_prefix = format!("{}.", mod_name(0));
    let deep_qualified: Vec<&kikkoscript::SignatureEntry> = deep_analysis
        .signatures
        .iter()
        .filter(|s| s.name.starts_with(&deep_root_prefix))
        .collect();
    assert!(
        deep_qualified.is_empty(),
        "expected deep long-identifier nested prefix budget to stop before emitting leaf signature, got {} entries",
        deep_qualified.len()
    );
    let deep_total_sig_bytes: usize = deep_analysis
        .signatures
        .iter()
        .map(signature_entry_weight)
        .sum();
    assert!(
        deep_total_sig_bytes <= MAX_QUALIFIED_SIGNATURE_BYTES,
        "deep long-prefix total signature bytes ({}) must stay <= {}",
        deep_total_sig_bytes,
        MAX_QUALIFIED_SIGNATURE_BYTES
    );

    let deep_doc = extract_module_doc(deep_source);
    assert!(
        deep_doc.diagnostics.is_empty(),
        "expected zero diagnostics from extract_module_doc on deep long-prefix fixture, got {:?}",
        deep_doc.diagnostics
    );
}
