use std::{sync::Arc, thread};

use kikkoscript::{
    flatten_non_overlapping, CompiledGrammar, GrammarOptions, Host, HostBytecode,
    IncrementalHighlighter, RuleId, SliceContext, Source, TransitionTarget,
};

const REALISTIC_LANG_GRAMMAR_KK: &str = r#"
grammar Helix-Demo-Lang do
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
    multi token tok:sym<hopen>   { 'q:to/' <alpha + [_]> <alnum + [_]>* '/' }
    multi token tok:sym<str>     { '"' [ <esc> | <interp> | <-["\\\n]> ]*? '"' }
    multi token tok:sym<hex>     { '0x' <xdigit>+ }
    multi token tok:sym<num>     { <digit>+ [ '.' <digit>+ ]? }
    multi token tok:sym<ident>   { <alpha + [_]> <alnum + [_]>* }
    multi token tok:sym<op>      { '->' | '==' | '!=' | '<=' | '>=' | <[=+*/<>-]> }
    multi token tok:sym<punct>   { <[(){}\[\],;:]> }
    multi token tok:sym<ws>      { <space>+ }

    token bclose        { '*/' }
    token bopen-nested  { '/*' }
    token bbody         { [ <!before '/*' | '*/'> \N ]+ }
    token in-comment    { <bopen-nested> | <bclose> | <bbody> }

    token hclose($delim)     { ^^ <hspace>* $delim $$ }
    token hbody              { \N+ }
    token in-heredoc($delim) { <hclose($delim)> || <hbody> }
end
Helix-Demo-Lang
"#;

fn build_highlighter(cg: Arc<CompiledGrammar>) -> IncrementalHighlighter {
    let tok_id = cg.rule_id("tok").unwrap();
    let in_comment = cg.rule_id("in-comment").unwrap();
    let in_heredoc = cg.rule_id("in-heredoc").unwrap();
    let bopen = cg.rule_id("tok:sym<bopen>").unwrap();
    let bopen_nested = cg.rule_id("bopen-nested").unwrap();
    let bclose = cg.rule_id("bclose").unwrap();
    let hopen = cg.rule_id("tok:sym<hopen>").unwrap();
    let hclose = cg.rule_id("hclose").unwrap();

    IncrementalHighlighter::new(
        cg,
        tok_id,
        GrammarOptions::default().with_max_lookbehind_bytes(Some(256)),
    )
    .with_transition(
        bopen,
        TransitionTarget::Push {
            target_rule: in_comment,
            params: vec![],
        },
    )
    .with_transition(
        bopen_nested,
        TransitionTarget::Push {
            target_rule: in_comment,
            params: vec![],
        },
    )
    .with_transition(bclose, TransitionTarget::Pop)
    .with_transition(
        hopen,
        TransitionTarget::PushCaptureParam {
            target_rule: in_heredoc,
            strip_prefix_bytes: 5,
            strip_suffix_bytes: 1,
        },
    )
    .with_transition(hclose, TransitionTarget::Pop)
}

#[test]
fn helix_e2e_kkb_untrusted_load_send_sync_and_incremental_highlighting() {
    // 1. Compile `.kk` grammar to `.kkb` v2 bytecode and reload via untrusted verifier.
    //    This exercises G2 (`:sym<...>` persistence across `.kkb`) and G9 (`Host::eval_grammar_bytecode`).
    let compiler_host = Host::sandbox(2_000_000);
    let bc = compiler_host
        .compile_bytecode(Source::source(REALISTIC_LANG_GRAMMAR_KK))
        .expect("compile grammar to bytecode");
    let kkb_bytes = bc.to_bytes().expect("serialize .kkb v2");
    let reloaded = HostBytecode::from_bytes_untrusted(&kkb_bytes)
        .expect("untrusted .kkb v2 decode must succeed");

    let mut load_host = Host::sandbox(500_000);
    let compiled = Arc::new(
        load_host
            .eval_grammar_bytecode(reloaded)
            .expect("eval_grammar_bytecode must extract verified CompiledGrammar"),
    );

    // 2. Verify `CompiledGrammar` is `Send + Sync` across concurrent background threads.
    let tok_id = compiled.rule_id("tok").unwrap();
    let sample_line = "fn parse(x) -> let s = \"hi\\n${x}\" // note";
    let thread_spans = thread::scope(|s| {
        let g1 = Arc::clone(&compiled);
        let g2 = Arc::clone(&compiled);
        let h1 = s.spawn(move || {
            let mut b = 200_000;
            g1.scan_highlights(
                tok_id,
                sample_line,
                0,
                sample_line.len(),
                SliceContext::full_document(),
                GrammarOptions::default(),
                &mut b,
            )
            .unwrap()
        });
        let h2 = s.spawn(move || {
            let mut b = 200_000;
            g2.scan_highlights(
                tok_id,
                sample_line,
                0,
                sample_line.len(),
                SliceContext::full_document(),
                GrammarOptions::default(),
                &mut b,
            )
            .unwrap()
        });
        let r1 = h1.join().unwrap();
        let r2 = h2.join().unwrap();
        assert_eq!(r1.spans, r2.spans);
        r1.spans
    });

    let scope_of = |rid: RuleId| -> Option<u32> {
        match compiled.rule_name(rid)? {
            "tok:sym<fn>" | "tok:sym<let>" | "tok:sym<if>" | "tok:sym<else>"
            | "tok:sym<match>" | "tok:sym<return>" => Some(1), // keyword
            "tok:sym<true>" | "tok:sym<false>" => Some(2),     // constant.builtin.boolean
            "tok:sym<lcomm>" | "tok:sym<bopen>" | "bopen-nested" | "bclose" | "bbody" => Some(3), // comment
            "tok:sym<str>" | "tok:sym<hopen>" | "hclose" | "hbody" => Some(4), // string
            "esc" => Some(5),                                  // constant.character.escape
            "interp" => Some(6),                               // punctuation.special
            "tok:sym<hex>" | "tok:sym<num>" => Some(7),        // constant.numeric
            "tok:sym<ident>" | "ident-inner" => Some(8),       // variable
            "tok:sym<op>" => Some(9),                          // operator
            "tok:sym<punct>" => Some(10),                      // punctuation
            _ => None,
        }
    };

    let flat = flatten_non_overlapping(&thread_spans, scope_of);
    for w in flat.windows(2) {
        assert!(w[0].1.end <= w[1].1.start, "non-overlapping invariant violated");
    }
    let rendered: Vec<(u32, &str)> = flat
        .iter()
        .map(|(sc, r)| (*sc, &sample_line[r.clone()]))
        .collect();
    assert_eq!(
        rendered,
        vec![
            (1, "fn"),
            (8, "parse"),
            (10, "("),
            (8, "x"),
            (10, ")"),
            (9, "->"),
            (1, "let"),
            (8, "s"),
            (9, "="),
            (4, "\"hi"),
            (5, "\\n"),
            (6, "${"),
            (8, "x"),
            (6, "}"),
            (4, "\""),
            (3, "// note"),
        ]
    );

    // 3. Live-editing incremental highlighting: nested comments, heredoc, broken syntax,
    //    and O(1) convergence on a 2,000-line file.
    let mut hl = build_highlighter(Arc::clone(&compiled));
    let mut lines: Vec<String> = vec![
        "fn main() -> let ok = true".to_string(),
        "/* outer comment".to_string(),
        "  /* nested comment */".to_string(),
        "  still inside outer".to_string(),
        "*/ let broken = \"unclosed while typing".to_string(),
        "let sql = q:to/SQL/".to_string(),
        "  SELECT * FROM fn WHERE let = 0x10".to_string(),
        "  SQL".to_string(),
        "return 0xFF".to_string(),
    ];
    for i in 0..2_000 {
        lines.push(format!("let item_{} = {} + 0x{:X}", i, i, i));
    }

    let mut budget = 10_000_000usize;
    let total = lines.len();
    let vp = hl
        .highlight_viewport(total, 0, 20, |i| lines[i].as_str(), &mut budget)
        .unwrap();
    assert_eq!(vp.lines.len(), 20);
    // Line 4 has an unclosed quote, yet `*/`, `let`, `broken`, `=` still highlight via resync.
    let l4_flat = flatten_non_overlapping(&vp.lines[4].spans, scope_of);
    let l4_tokens: Vec<(u32, &str)> = l4_flat
        .iter()
        .map(|(sc, r)| (*sc, &lines[4][r.clone()]))
        .collect();
    assert!(l4_tokens.contains(&(3, "*/")));
    assert!(l4_tokens.contains(&(1, "let")));
    assert!(l4_tokens.contains(&(8, "broken")));
    assert!(!vp.lines[4].skipped.is_empty());

    // Line 6 is inside parameterized SQL heredoc; line 8 returns to ground mode and highlights `return` + `0xFF`.
    let l6_flat = flatten_non_overlapping(&vp.lines[6].spans, scope_of);
    assert!(l6_flat.iter().all(|(sc, _)| *sc == 4));
    let l8_flat = flatten_non_overlapping(&vp.lines[8].spans, scope_of);
    let l8_tokens: Vec<(u32, &str)> = l8_flat
        .iter()
        .map(|(sc, r)| (*sc, &lines[8][r.clone()]))
        .collect();
    assert_eq!(l8_tokens, vec![(1, "return"), (7, "0xFF")]);

    // Warm all 2,009 checkpoints once, then edit line 1,200 and verify 1-line convergence.
    let _ = hl
        .highlight_viewport(total, total - 1, total, |i| lines[i].as_str(), &mut budget)
        .unwrap();
    lines[1_200] = "let item_1200 = 9999 + 0xBEEF".to_string();
    hl.apply_line_edit(1_200, 1, 1);
    let patch = hl
        .update_from_edit(total, 1_200, total, |i| lines[i].as_str(), &mut budget)
        .unwrap();
    assert_eq!(patch.lines_lexed, 1);
    assert!(patch.converged_early);

    // Open a multiline comment on line 1,200 and close on line 1,203: propagation stops at line 1,204.
    lines[1_200] = "/* start comment".to_string();
    lines[1_203] = "end comment */ let back = 1".to_string();
    hl.apply_line_edit(1_200, 4, 4);
    let multi_patch = hl
        .update_from_edit(total, 1_200, total, |i| lines[i].as_str(), &mut budget)
        .unwrap();
    assert_eq!(multi_patch.lines_lexed, 4);
    assert!(multi_patch.converged_early);
    assert_eq!(
        multi_patch.lines[0].exit_state.rule,
        compiled.rule_id("in-comment").unwrap()
    );
    assert_eq!(multi_patch.lines[3].exit_state.rule, tok_id);
}

#[test]
fn raku_s05_dot_newline_and_10kb_escaped_string_from_kk_source() {
    let mut host = Host::sandbox(2_000_000);
    let ok: bool = host
        .eval_str_as(
            r#"
dot-nl = "\n" ~~ /./
not-nl = "\n" ~~ /\N/
block = "/* line1\nline2 */" ~~ /^ '/*' .*? '*/' $/
dot-nl and (not not-nl) and block
"#,
        )
        .expect("Raku S05 dot-newline script must evaluate");
    assert!(ok, "so \"\\n\" ~~ /./ must be true and multiline .*? must succeed");

    // 10 KB escaped string inside a compiled KK token grammar must not hit MAX_CPS_DEPTH.
    let cg = host
        .eval_grammar_str(REALISTIC_LANG_GRAMMAR_KK)
        .expect("eval_grammar_str must succeed");
    let tok_id = cg.rule_id("tok").unwrap();
    let mut big = String::from("\"");
    for i in 0..5_000 {
        if i % 40 == 0 {
            big.push_str("\\n");
        } else {
            big.push('a');
        }
    }
    big.push('"');
    let mut budget = 2_000_000;
    let res = cg
        .scan_highlights(
            tok_id,
            &big,
            0,
            big.len(),
            SliceContext::full_document(),
            GrammarOptions::default(),
            &mut budget,
        )
        .expect("10 KB escaped string must scan without MaxDepthExceeded");
    assert!(res.skipped.is_empty());
    assert!(res.truncated_by.is_none());
}

#[test]
fn single_quoted_sym_variants_handle_operators_kkb_roundtrip_fmt_and_reject_double_quotes() {
    let op_grammar_src = r#"grammar Op-Tokens do
    flags #{:a}
    proto token op { <*> }
    multi token op:sym('->') { <sym> }
    multi token op:sym('=>') { <sym> }
    multi token op:sym('>=') { <sym> }
    multi token op:sym('>>') { <sym> }
    multi token op:sym('>') { <sym> }
    multi token op:sym('|>') { <sym> }
    multi token op:sym('\'') { <sym> }
    multi token op:sym('\\') { <sym> }
    multi token op:sym<-> { <sym> }
    token ws { <space>* }
    rule top { ^ [ <op> ]+ $ }
end
Op-Tokens
"#;

    // 1. Formatter preserves `:sym('...')` verbatim and is idempotent.
    let fmt1 = kikkoscript::format::format_source(op_grammar_src)
        .expect("format_source must accept :sym('...') rules");
    let fmt2 = kikkoscript::format::format_source(&fmt1)
        .expect("format_source must be idempotent on :sym('...') rules");
    assert_eq!(fmt1, fmt2);
    assert!(fmt1.contains("op:sym('->')"));
    assert!(fmt1.contains("op:sym('\\'')"));
    assert!(fmt1.contains("op:sym('\\\\')"));

    // 2. `.kkb` v2 untrusted round-trip preserves every `:sym('...')` variant without aliasing.
    let compiler_host = Host::sandbox(2_000_000);
    let bc = compiler_host
        .compile_bytecode(Source::source(op_grammar_src))
        .expect("compile :sym('...') operator grammar");
    let kkb_bytes = bc.to_bytes().expect("serialize .kkb v2");
    let reloaded = HostBytecode::from_bytes_untrusted(&kkb_bytes)
        .expect("untrusted .kkb v2 decode must succeed");

    let mut load_host = Host::sandbox(500_000);
    let cg = load_host
        .eval_grammar_bytecode(reloaded)
        .expect("eval_grammar_bytecode must compile operator grammar");

    // 3. Longest-Token Matching picks `->` over `-`, `>>` and `>=` over `>`, and handles `'` and `\`.
    let input = "-> => >= >> > |> ' \\ -";
    let mut budget = 200_000;
    let tree = cg
        .parse_spans("top", input, GrammarOptions::default(), &mut budget)
        .expect("operator grammar must parse all variants");
    let matched: Vec<(&str, &str)> = tree
        .children
        .iter()
        .map(|op_node| {
            let sym_node = &op_node.children[0];
            let (s, e) = sym_node.captures["sym"];
            (sym_node.rule.as_str(), &input[s..e])
        })
        .collect();
    assert_eq!(
        matched,
        vec![
            ("op:sym<->>", "->"),
            ("op:sym<=>>", "=>"),
            ("op:sym<>=>", ">="),
            ("op:sym<>>>", ">>"),
            ("op:sym<>>", ">"),
            ("op:sym<|>>", "|>"),
            ("op:sym<'>", "'"),
            ("op:sym<\\>", "\\"),
            ("op:sym<->", "-"),
        ]
    );

    // 4. `:sym<fn>` and `:sym('fn')` canonicalize to the same rule name (caught as duplicate).
    let dup_src = r#"grammar Dup do
    proto token op { <*> }
    multi token op:sym<fn> { <sym> }
    multi token op:sym('fn') { <sym> }
end
"#;
    let dup_err = compiler_host
        .compile_bytecode(Source::source(dup_src))
        .expect_err("duplicate :sym<fn> and :sym('fn') must fail");
    assert!(
        dup_err.to_string().contains("Duplicate grammar rule `op:sym<fn>`"),
        "unexpected duplicate error: {}",
        dup_err
    );

    // 5. Reject double-quoted `:sym("->")` (interpolated strings disallowed in lex-time `:sym`).
    let dq_src = "grammar G do\n    multi token op:sym(\"->\") { <sym> }\nend\n";
    let dq_err = compiler_host
        .compile_bytecode(Source::source(dq_src))
        .expect_err("double-quoted :sym must be rejected");
    assert!(
        dq_err.to_string().contains("single-quoted raw string literal"),
        "unexpected double-quote error: {}",
        dq_err
    );

    // 6. Reject empty `:sym('')`, unterminated `:sym('->`, newline inside `:sym`, and unescaped `>` in `:sym<->>`.
    for (bad, needle) in [
        (
            "grammar G do\n    multi token op:sym('') { <sym> }\nend\n",
            "Empty `:sym('')`",
        ),
        (
            "grammar G do\n    multi token op:sym('->) { <sym> }\nend\n",
            "Unterminated `:sym('...')`",
        ),
        (
            "grammar G do\n    multi token op:sym('a\nb') { <sym> }\nend\n",
            "newlines are not allowed",
        ),
        (
            "grammar G do\n    multi token op:sym<->> { <sym> }\nend\n",
            "use single-quoted `:sym('->')`",
        ),
    ] {
        let err = compiler_host
            .compile_bytecode(Source::source(bad))
            .expect_err(&format!("invalid `:sym` must fail: {}", bad));
        assert!(
            err.to_string().contains(needle),
            "expected `{}` in error `{}`",
            needle,
            err
        );
    }
}

#[test]
fn regex_compile_match_at_and_match_from_end_to_end() {
    let mut host = Host::sandbox(2_000_000);
    let ok: bool = host
        .eval_str_as(
            r#"
;; 1. Runtime compilation with inline adverbs and multiline comments
r-ci = match regex-compile ':i:a cat' do
    | Ok rx -> rx
    | Err _ -> /never/
end
c1 = ('CAT' ~~ r-ci) and (r-ci 'cat') and (not (r-ci 'dog'))

r-multi = match regex-compile '''
    :a
    ;; match key = digits across lines
    $<k>=<ident>
    <hspace>* '=' <hspace>*
    $<v>=<digit>+
    ''' do
    | Ok rx -> rx
    | Err _ -> /never/
end
c2 = match regex-match r-multi 'port = 8080' do
    | Some m -> (map-get 'k' m.captures == Some 'port') and (map-get 'v' m.captures == Some '8080')
    | None   -> false
end

;; 2. Invalid pattern and oversized pattern return Err (never panic)
c3 = match regex-compile '[unclosed' do
    | Err msg -> str-len msg > 0
    | Ok _    -> false
end
big = str-repeat 70000 'a'
c4 = match regex-compile big do
    | Err msg -> str-contains 'exceeds maximum' msg
    | Ok _    -> false
end

;; 3. regex-match-at (anchored :p) vs regex-match-from (search :c) with full-string anchors/lookbehind
text = 'abc 123 def 456'
c5 = (regex-match-at /\d+/ 0 text == None)
c6 = match regex-match-at /\d+/ 4 text do
    | Some m -> (m.text == '123') and (m.start == 4) and (m.end == 7)
    | None   -> false
end
c7 = match regex-match-from /\d+/ 0 text do
    | Some m -> (m.text == '123') and (m.start == 4) and (m.end == 7)
    | None   -> false
end
c8 = match regex-match-from /\d+/ 7 text do
    | Some m -> (m.text == '456') and (m.start == 12) and (m.end == 15)
    | None   -> false
end

;; Full-string anchor and lookbehind fidelity at non-zero byte offset:
;; `^` must fail at offset 4, while `<?after 'abc '>` and `<<` must succeed.
c9 = (regex-match-at /^ \d+/ 4 text == None)
c10 = match regex-match-at /<?after 'abc '> << \d+ >>/ 4 text do
    | Some m -> (m.text == '123') and (m.start == 4)
    | None   -> false
end
;; Boundary safety: negative, out-of-bounds, and mid-UTF-8-scalar offsets return None cleanly.
utf = '🦀12'
c11 = (regex-match-at /\d+/ (-1) utf == None)
    and (regex-match-at /\d+/ 1 utf == None)
    and (regex-match-at /\d+/ 99 utf == None)
    and (regex-match-from /\d+/ 1 utf == None)
c12 = match regex-match-at /\d+/ 4 utf do
    | Some m -> (m.text == '12') and (m.start == 4) and (m.end == 6)
    | None   -> false
end
;; End-of-string zero-width match at offset == byte-len succeeds
c13 = match regex-match-at /$/ 6 utf do
    | Some m -> (m.text == '') and (m.start == 6) and (m.end == 6)
    | None   -> false
end

c1 and c2 and c3 and c4 and c5 and c6 and c7 and c8 and c9 and c10 and c11 and c12 and c13
"#,
        )
        .expect("regex-compile / regex-match-at / regex-match-from script must evaluate");
    assert!(ok, "all regex-compile, regex-match-at, and regex-match-from assertions must hold");
}

#[test]
fn named_rule_params_reserve_dollar_digits_and_audit_fixes() {
    let param_grammar = r#"grammar Param-Demo do
    flags #{:a}
    token wrap($open, $close) { $open ~ $close <ident> }
    rule  choose($mode) { <?eq($mode, 'hi')> <wrap('<<', '>>')> | <wrap('[', ']')> }
    rule  top { ^ <choose('hi')> <choose('lo')> $ }
end
Param-Demo
"#;

    // 1. Formatter preserves `name($p1, $p2)` verbatim and is idempotent.
    let fmt1 = kikkoscript::format::format_source(param_grammar)
        .expect("format_source must accept named rule parameters");
    let fmt2 = kikkoscript::format::format_source(&fmt1)
        .expect("format_source must be idempotent on named rule parameters");
    assert_eq!(fmt1, fmt2);
    assert!(fmt1.contains("wrap($open, $close)"));
    assert!(fmt1.contains("choose($mode)"));

    // 2. `.kkb` v2 untrusted round-trip preserves declared `params` and executes accurately.
    let compiler_host = Host::sandbox(2_000_000);
    let bc = compiler_host
        .compile_bytecode(Source::source(param_grammar))
        .expect("compile named-param grammar");
    let kkb = bc.to_bytes().expect("encode .kkb v2");
    let reloaded = HostBytecode::from_bytes_untrusted(&kkb).expect("decode untrusted .kkb v2");
    let mut run_host = Host::sandbox(500_000);
    let cg = run_host
        .eval_grammar_bytecode(reloaded)
        .expect("eval_grammar_bytecode");
    let wrap_id = cg.rule_id("wrap").unwrap();
    assert_eq!(cg.rule_params(wrap_id), &["open".to_string(), "close".to_string()]);

    let mut budget = 200_000;
    let parsed = cg
        .parse_spans("top", "<<alpha>> [beta]", GrammarOptions::default(), &mut budget)
        .expect("named-param grammar must match");
    assert_eq!(parsed.end, "<<alpha>> [beta]".len());

    // 3. `$0` / `$1` require preceding `(...)` captures in patterns and are rejected in `<?eq>` / subrule args.
    for (bad, needle) in [
        ("x = /$0/", "no `(...)` capture group precedes it"),
        ("x = /(<alpha>+) $1/", "only 1 `(...)` capture group(s) precede it"),
        ("x = /<?before (<alpha>+)> $0/", "no `(...)` capture group precedes it"),
        (
            "grammar G do\n    flags #{:a}\n    token t { $0 }\nend\n",
            "no `(...)` capture group precedes it",
        ),
        (
            "grammar G do\n    flags #{:a}\n    token t { <?eq($0, 'a')> 'x' }\nend\n",
            "reserved for capture backreferences",
        ),
        (
            "grammar G do\n    flags #{:a}\n    token t($a) { <t($0)> }\nend\n",
            "reserved for capture backreferences",
        ),
        (
            "grammar G do\n    flags #{:a}\n    token t($a) { $unknown }\nend\n",
            "Unknown rule parameter `$unknown`",
        ),
        (
            "grammar G do\n    flags #{:a}\n    token t(a) { 'x' }\nend\n",
            "must start with `$`",
        ),
        (
            "grammar G do\n    flags #{:a}\n    token t() { 'x' }\nend\n",
            "Empty parameter list `()`",
        ),
        (
            "grammar G do\n    flags #{:a}\n    token t($a, $a) { $a }\nend\n",
            "Duplicate grammar rule parameter `$a`",
        ),
        (
            "grammar G do\n    flags #{:a}\n    token op:sym<x> { <sym> }\nend\n",
            "requires the `multi` modifier",
        ),
        (
            "grammar G do\n    flags #{:a}\n    proto token op:sym<x> { <*> }\nend\n",
            "cannot declare a `:sym` variant suffix",
        ),
        (
            "grammar G do\n    flags #{:a}\n    proto token op { 'abc' }\nend\n",
            "body must contain `<*>`",
        ),
        (
            "grammar G do\n    flags #{:a}\n    token op { <*> }\nend\n",
            "requires the `proto` modifier",
        ),
        (
            "x = /<*>/\n",
            "only valid inside a `proto` grammar rule",
        ),
    ] {
        let err = compiler_host
            .compile_bytecode(Source::source(bad))
            .expect_err(&format!("invalid param syntax must fail: {}", bad));
        let msg = err.to_string();
        assert!(
            msg.contains(needle) || msg.contains("Positional") || msg.contains("Unknown"),
            "expected `{}` in error `{}`",
            needle,
            msg
        );
    }

    // 4. Audit companion fix: unbound forwarded `$delim` fails cleanly (no silent `""` coercion / infinite recursion).
    let unbound_src = r#"grammar Unbound-Loop do
    flags #{:a}
    token loop($d) { $d <loop($d)> }
    token top($d)  { <loop($d)> }
end
Unbound-Loop
"#;
    let cg_unbound = run_host
        .eval_grammar_str(unbound_src)
        .expect("compile Unbound-Loop");
    let mut b_u = 100_000;
    let err_u = cg_unbound
        .parse_spans("top", "xxxx", GrammarOptions::default(), &mut b_u)
        .expect_err("unbound param forwarding must fail cleanly rather than coercing to empty string");
    assert_eq!(err_u.kind, kikkoscript::ParseErrorKind::ParseError);

    // 5. Audit companion fix: `ProtoDispatch` inside `probe_declarative_prefix` respects `max_depth` (no native stack overflow).
    let deep_proto_src = r#"grammar Deep-Proto do
    flags #{:a}
    proto token p { 'a' <*> | 'z' }
    multi token p:sym<a> { <p> }
    token top { <p> | 'b' }
end
Deep-Proto
"#;
    let cg_deep = run_host
        .eval_grammar_str(deep_proto_src)
        .expect("compile Deep-Proto");
    let deep_input = format!("{}z", "a".repeat(200));
    let mut b_d = 1_000_000;
    let deep_err = cg_deep
        .parse_spans(
            "top",
            &deep_input,
            GrammarOptions {
                max_depth: 16,
                ..GrammarOptions::default()
            },
            &mut b_d,
        )
        .expect_err("deep consuming proto recursion in LTM probe must hit MaxDepth cleanly");
    assert_eq!(deep_err.kind, kikkoscript::ParseErrorKind::MaxDepth);

    // 6. Audit companion fix: `alt_first_sets` keys by `(RuleId, ptr)` so two rules sharing an `Arc<RegexProgram>`
    //    containing `AltLongest` wrapping `<*>` keep independent branch FirstSets.
    use kikkoscript_common::regex::{RegexFlags, RegexProgram};
    use std::collections::BTreeMap;
    let tok = RegexFlags {
        ratchet: true,
        ascii: true,
        ..RegexFlags::default()
    };
    let shared_proto = Arc::new(RegexProgram::compile("<*> | '!'", tok).unwrap());
    let mut g_shared = BTreeMap::new();
    g_shared.insert("alpha".to_string(), Arc::clone(&shared_proto));
    g_shared.insert(
        "alpha:sym<a>".to_string(),
        Arc::new(RegexProgram::compile_with_sym("<sym>", tok, Some("a")).unwrap()),
    );
    g_shared.insert("beta".to_string(), Arc::clone(&shared_proto));
    g_shared.insert(
        "beta:sym<b>".to_string(),
        Arc::new(RegexProgram::compile_with_sym("<sym>", tok, Some("b")).unwrap()),
    );
    let cg_shared = CompiledGrammar::compile(g_shared).expect("compile shared proto grammar");
    let mut b_s = 100_000;
    assert!(cg_shared
        .parse_spans("alpha", "a", GrammarOptions::default(), &mut b_s)
        .is_ok());
    assert!(cg_shared
        .parse_spans("beta", "b", GrammarOptions::default(), &mut b_s)
        .is_ok());
}

#[test]
fn grammar_polish_proto_sym_parameq_repl_fmt_doctest() {
    let mut host = Host::sandbox(500_000);

    // 1. `<.sym>`, `<?sym>`, `<!sym>` inside `:sym` variants.
    let sym_src = r#"grammar Sym-Forms do
    flags #{:a}
    proto token op { <*> }
    multi token op:sym<+>  { <.sym> <digit>+ }
    multi token op:sym<->  { <?sym> '-' <digit>+ }
    multi token op:sym<=>  { <!sym> '!' <digit>+ }
    token top { <op> }
end
Sym-Forms
"#;
    let cg_sym = host.eval_grammar_str(sym_src).expect("compile Sym-Forms");
    let mut b = 100_000;
    let s1 = cg_sym
        .parse_spans("top", "+42", GrammarOptions::default(), &mut b)
        .expect("<.sym> must consume silently");
    assert_eq!(s1.end, 3);
    assert!(
        !s1.children[0].children[0].captures.contains_key("sym"),
        "<.sym> must not emit a `sym` capture"
    );
    let s2 = cg_sym
        .parse_spans("top", "-7", GrammarOptions::default(), &mut b)
        .expect("<?sym> positive lookahead must match");
    assert_eq!(s2.end, 2);
    let s3 = cg_sym
        .parse_spans("top", "!9", GrammarOptions::default(), &mut b)
        .expect("<!sym> negative lookahead must match");
    assert_eq!(s3.end, 2);

    // 2. Parameter forwarding through `<*>` `ProtoDispatch` (both compiled single/multi-survivor LTM & uncompiled paths).
    let fwd_src = r#"grammar Proto-Fwd do
    flags #{:a}
    proto token item($mode, $other) { <*> }
    multi token item:sym<strict>($mode, $other) { <?eq($mode, $other)> 'same' }
    multi token item:sym<diff>($mode, $other)   { <!eq($mode, $other)> 'same' }
    multi token item:sym<other>($mode, $other)  { <!eq($mode, $other)> 'diff' }
    token top { <item('x', 'x')> ':' <item('x', 'y')> ':' <item('x', 'z')> }
end
Proto-Fwd
"#;
    let cg_fwd = host.eval_grammar_str(fwd_src).expect("compile Proto-Fwd");
    let parsed_fwd = cg_fwd
        .parse_spans("top", "same:same:diff", GrammarOptions::default(), &mut b)
        .expect("ProtoDispatch must forward outer params and <?eq($a, $b)> must compare them");
    assert_eq!(parsed_fwd.end, "same:same:diff".len());
    assert_eq!(parsed_fwd.children[0].children[0].rule, "item:sym<strict>");
    assert_eq!(parsed_fwd.children[1].children[0].rule, "item:sym<diff>");
    assert_eq!(parsed_fwd.children[2].children[0].rule, "item:sym<other>");
    // Also exercise uncompiled `parse_grammar_spans` path directly.
    let (uncompiled_res, _) = kikkoscript_common::regex::parse_grammar_spans(
        cg_fwd.rules_map(),
        "top",
        "same:same:diff",
        GrammarOptions::default(),
        &mut b,
        false,
    );
    assert!(uncompiled_res.is_ok(), "uncompiled ProtoDispatch must forward params too");

    // 3. `<?eq($mode, 'lit')>` and `<?eq($a, $b)>` honor `:i` (both ASCII `:a :i` and Unicode `:!a :i`).
    let ci_src = r#"grammar Case-Eq do
    flags #{:a}
    token check-ascii($m) { :i <?eq($m, 'raw')> 'ok' }
    token check-uni($a, $b) { :!a :i <?eq($a, $b)> 'uni' }
    token top { <check-ascii('RAW')> ',' <check-uni('Straße', 'STRASSE')> }
end
Case-Eq
"#;
    let cg_ci = host.eval_grammar_str(ci_src).expect("compile Case-Eq");
    let parsed_ci = cg_ci
        .parse_spans("top", "OK,UNI", GrammarOptions::default(), &mut b)
        .expect("<?eq> under :i must honor ASCII and Unicode case folding");
    assert_eq!(parsed_ci.end, "OK,UNI".len());

    // 4. `session::is_balanced_input` handles `:sym<'>`, `:sym<">`, `token end { ... }`, `token end($p) { ... }`.
    let balanced_cases = [
        "grammar G do\n    flags #{:a}\n    proto token op { <*> }\n    multi token op:sym<'> { <sym> }\n    multi token op:sym<\"> { <sym> }\n    token end { 'end' }\n    token end-p($x) { $x }\nend\n",
        "grammar G do\n    flags #{:a}\n    token end($x) { $x }\n    multi token end:sym<k> { <sym> }\nend\n",
    ];
    for case in balanced_cases {
        assert!(
            kikkoscript::session::is_balanced_input(case),
            "expected balanced input for:\n{}",
            case
        );
    }
    assert!(
        !kikkoscript::session::is_balanced_input(
            "grammar G do\n    flags #{:a}\n    token end { 'end' }\n"
        ),
        "missing closing `end` after `token end {{ ... }}` must stay unbalanced"
    );

    // 5. `doctest::extract_kk_doc_blocks` does not swallow `;;;` docs after `:sym<'>` or `token end { ... }`.
    let doc_src = r#"grammar G do
    flags #{:a}
    proto token op { <*> }
    multi token op:sym<'> { <sym> }
    token end { 'end' }
end

;;; Follow-up doc comment that must still be extracted cleanly.
x = 1
"#;
    let blocks = kikkoscript::doctest::extract_kk_doc_blocks(doc_src);
    assert_eq!(blocks.len(), 1, "expected 1 doc block, found {:?}", blocks);
    assert!(blocks[0].lines[0].contains("Follow-up doc comment"));

    // 6. `format::format_source` normalizes extra horizontal spaces in `proto   token` / `multi\t\ttoken`.
    let messy = "grammar G do\n    flags #{:a}\n    proto   token op { <*> }\n    multi\t\ttoken op:sym<+> { <sym> }\nend\n";
    let formatted = kikkoscript::format::format_source(messy).expect("format_source");
    assert!(formatted.contains("    proto token op { <*> }"), "got:\n{}", formatted);
    assert!(
        formatted.contains("    multi token op:sym<+> { <sym> }"),
        "got:\n{}",
        formatted
    );
    // Formatting must remain strictly idempotent.
    assert_eq!(
        kikkoscript::format::format_source(&formatted).expect("reformat"),
        formatted
    );
}

#[test]
fn positional_capture_backreferences_and_helix_raw_strings() {
    let mut host = Host::sandbox(1_000_000);

    // 1. Ad-hoc `/regex/` backreferences: basic, multi-capture, backtracking, `:i` ASCII/Unicode, lookaround, LTM.
    let rx_src = r####"
assert-eq (regex-match /(<alpha>+) '-' $0/ "foo-foo" |> map-option .text) (Some "foo-foo")
assert-eq (regex-match /(<alpha>+) '-' $0/ "foo-bar") None
assert-eq (regex-match /(<alpha>+) ':' (<digit>+) '=' $1 ':' $0/ "ab:42=42:ab" |> map-option .text) (Some "ab:42=42:ab")
assert-eq (regex-match /^(.*?) '-' $0$/ "ab-cd-ab-cd" |> map-option .pos) (Some [Some "ab-cd"])
assert-eq (regex-match /('a')? ('b')/ "b" |> map-option .pos) (Some [None, Some "b"])
assert-eq (regex-match /('a'*) ('b')/ "b" |> map-option .pos) (Some [Some "", Some "b"])
assert-eq (regex-match /(<digit>) ('y')?/ "1" |> map-option .pos) (Some [Some "1"])
assert-eq (regex-match /:i:a (<alpha>+) '-' $0/ "Ab-aB" |> map-option .text) (Some "Ab-aB")
assert-eq (regex-match /:i (<alpha>+) '-' $0/ "ß-SS" |> map-option .text) (Some "ß-SS")
assert-eq (regex-match /(<alpha>+) <?before '-' $0>/ "hi-hi" |> map-option .text) (Some "hi")
assert-eq (regex-match /(<alpha>+) ':' <?after $0 ':'>/ "ok:" |> map-option .text) (Some "ok:")
assert-eq (regex-match /:r ('ab') [ $0 | 'a' ]/ "abab" |> map-option .text) (Some "abab")
assert-eq (regex-match /'r' ('#'*) '"' .*? '"' $0/ 'r###"a"##b"###' |> map-option .text) (Some 'r###"a"##b"###')
assert-eq (regex-match /'r' ('#'*) '"' .*? '"' $0/ 'r"plain"' |> map-option .text) (Some 'r"plain"')
assert-eq (regex-match /'[' ('='*) '[' .*? ']' $0 ']'/ '[==[hello ]=] world]==]' |> map-option .text) (Some '[==[hello ]=] world]==]')
true
"####;
    assert_eq!(
        host.eval_str(rx_src).expect("backref ad-hoc regexes must pass"),
        kikkoscript::Data::Boolean(true)
    );

    // 2. Grammar backreferences: Rust raw strings + Lua long strings + subrule `pos_base` isolation + `.kkb` round-trip.
    let grammar_src = r#"grammar Raw-Strings do
    flags #{:a}
    token raw-rust { 'r' ('#'*) '"' .*? '"' $0 }
    token raw-lua  { '[' ('='*) '[' .*? ']' $0 ']' }
    token inner    { ('x' | 'y') $0 }
    token nested   { (<alpha>+) '(' <inner> ')' $0 }
    token goal-raw { [ 'r' ('#'*) '"' ] ~ [ '"' $0 ] <-['"']>* }
    token ws       { <[\ \t\n]>+ }
    token tok      { <raw-rust> | <raw-lua> | <nested> | <ws> }
end
Raw-Strings
"#;
    let kkb = host
        .compile_bytecode(Source::source(grammar_src))
        .expect("compile Raw-Strings")
        .to_bytes()
        .expect("serialize Raw-Strings .kkb");
    let reloaded = HostBytecode::from_bytes_untrusted(&kkb).expect("decode untrusted .kkb");
    let cg = Arc::new(
        host.eval_grammar_bytecode(reloaded)
            .expect("eval Raw-Strings"),
    );

    let line = r####"r"ok" r#"a"b"# r###"x"##y"### [==[lua ]=] end]==] tag(xx)tag"####;
    let tok_id = cg.rule_id("tok").unwrap();
    let rust_id = cg.rule_id("raw-rust").unwrap();
    let lua_id = cg.rule_id("raw-lua").unwrap();
    let nested_id = cg.rule_id("nested").unwrap();
    let inner_id = cg.rule_id("inner").unwrap();

    // 2a. `CompiledGrammar::scan_highlights` (`flat_spans = true`) must record captures for backref rules and isolate across tokens & subrules.
    let mut budget = 500_000;
    let flat = cg
        .scan_highlights(
            tok_id,
            line,
            0,
            line.len(),
            SliceContext::full_document(),
            GrammarOptions::default(),
            &mut budget,
        )
        .expect("scan_highlights with backrefs");
    assert!(flat.skipped.is_empty(), "unexpected skipped bytes: {:?}", flat.skipped);
    let rust_texts: Vec<&str> = flat
        .spans
        .iter()
        .filter(|s| s.rule_id == rust_id)
        .map(|s| &line[s.start..s.end])
        .collect();
    assert_eq!(rust_texts, vec![r#"r"ok""#, r##"r#"a"b"#"##, r####"r###"x"##y"###"####]);
    let lua_texts: Vec<&str> = flat
        .spans
        .iter()
        .filter(|s| s.rule_id == lua_id)
        .map(|s| &line[s.start..s.end])
        .collect();
    assert_eq!(lua_texts, vec!["[==[lua ]=] end]==]"]);
    let nested_texts: Vec<&str> = flat
        .spans
        .iter()
        .filter(|s| s.rule_id == nested_id)
        .map(|s| &line[s.start..s.end])
        .collect();
    assert_eq!(nested_texts, vec!["tag(xx)tag"]);
    let inner_texts: Vec<&str> = flat
        .spans
        .iter()
        .filter(|s| s.rule_id == inner_id)
        .map(|s| &line[s.start..s.end])
        .collect();
    assert_eq!(inner_texts, vec!["xx"]);

    // 2b. `IncrementalHighlighter` (`flat_spans = true`) produces identical highlights.
    let mut hl = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, GrammarOptions::default());
    let lines = [line];
    let vp = hl
        .highlight_viewport(1, 0, 1, |i| lines[i], &mut budget)
        .expect("IncrementalHighlighter with backrefs");
    assert!(vp.lines[0].skipped.is_empty());
    assert_eq!(vp.lines[0].spans, flat.spans);

    // 2c. Uncompiled `scan_grammar_highlights_prechecked` (`flat_spans = true`) agrees too.
    let mut rule_ids = std::collections::BTreeMap::new();
    for i in 0..cg.rule_count() {
        let rid = kikkoscript_common::regex::RuleId(i as u32);
        rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
    }
    let flat_uncompiled = kikkoscript_common::regex::scan_grammar_highlights_prechecked(
        cg.rules_map(),
        &rule_ids,
        "tok",
        line,
        0,
        line.len(),
        SliceContext::full_document(),
        GrammarOptions::default(),
        &mut budget,
    )
    .expect("scan_grammar_highlights_prechecked");
    assert_eq!(flat_uncompiled.spans, flat.spans);

    // 2d. `parse_spans` (`flat_spans = false`) verifies subrule `pos_base` isolation and `FAILGOAL` `$0` display.
    let nested_span = cg
        .parse_spans("nested", "abc(yy)abc", GrammarOptions::default(), &mut budget)
        .expect("nested backref parse_spans");
    assert_eq!(nested_span.end, "abc(yy)abc".len());
    assert!(cg
        .parse_spans("nested", "abc(yy)yy", GrammarOptions::default(), &mut budget)
        .is_err());

    let goal_err = cg
        .parse_spans("goal-raw", r###"r##"unterminated"###, GrammarOptions::default(), &mut budget)
        .expect_err("unterminated goal-raw must emit FAILGOAL");
    assert!(
        goal_err.message.contains("'\"##'"),
        "FAILGOAL must display resolved $0 closer '\"##', got: {}",
        goal_err.message
    );
}
