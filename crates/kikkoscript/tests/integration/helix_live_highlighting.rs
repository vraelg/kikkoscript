use std::{sync::Arc, thread};

use kikkoscript::{
    flatten_non_overlapping, CompiledGrammar, GrammarOptions, Host, HostBytecode,
    IncrementalHighlighter, RuleId, SliceContext, Source, TransitionTarget,
};

const REALISTIC_LANG_GRAMMAR_KK: &str = r#"
grammar Helix-Demo-Lang do
    token:a esc           { '\\' . }
    token:a ident-inner   { <alpha + [_]> <alnum + [_]>* }
    token:a interp        { '${' <ident-inner> '}' }

    proto token:a tok     { <*> }
    multi token:a tok:sym<fn>      { <sym> >> }
    multi token:a tok:sym<let>     { <sym> >> }
    multi token:a tok:sym<if>      { <sym> >> }
    multi token:a tok:sym<else>    { <sym> >> }
    multi token:a tok:sym<match>   { <sym> >> }
    multi token:a tok:sym<return>  { <sym> >> }
    multi token:a tok:sym<true>    { <sym> >> }
    multi token:a tok:sym<false>   { <sym> >> }
    multi token:a tok:sym<lcomm>   { '//' \N* }
    multi token:a tok:sym<bopen>   { '/*' }
    multi token:a tok:sym<hopen>   { 'q:to/' <alpha + [_]> <alnum + [_]>* '/' }
    multi token:a tok:sym<str>     { '"' [ <esc> | <interp> | <-["\\\n]> ]*? '"' }
    multi token:a tok:sym<hex>     { '0x' <xdigit>+ }
    multi token:a tok:sym<num>     { <digit>+ [ '.' <digit>+ ]? }
    multi token:a tok:sym<ident>   { <alpha + [_]> <alnum + [_]>* }
    multi token:a tok:sym<op>      { '->' | '==' | '!=' | '<=' | '>=' | <[=+*/<>-]> }
    multi token:a tok:sym<punct>   { <[(){}\[\],;:]> }
    multi token:a tok:sym<ws>      { <space>+ }

    token:a bclose        { '*/' }
    token:a bopen-nested  { '/*' }
    token:a bbody         { [ <!before '/*' | '*/'> \N ]+ }
    token:a in-comment    { <bopen-nested> | <bclose> | <bbody> }

    token:a hclose($delim)     { ^^ <hspace>* $delim $$ }
    token:a hbody              { \N+ }
    token:a in-heredoc($delim) { <hclose($delim)> || <hbody> }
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
    proto token:a op { <*> }
    multi token:a op:sym('->') { <sym> }
    multi token:a op:sym('=>') { <sym> }
    multi token:a op:sym('>=') { <sym> }
    multi token:a op:sym('>>') { <sym> }
    multi token:a op:sym('>') { <sym> }
    multi token:a op:sym('|>') { <sym> }
    multi token:a op:sym('\'') { <sym> }
    multi token:a op:sym('\\') { <sym> }
    multi token:a op:sym<-> { <sym> }
    token:a ws { <space>* }
    rule:a top { ^ [ <op> ]+ $ }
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
; 1. Runtime compilation with inline adverbs and multiline comments
r-ci = match regex-compile ':i:a cat' do
    | Ok rx -> rx
    | Err _ -> /never/
end
c1 = ('CAT' ~~ r-ci) and (r-ci 'cat') and (not (r-ci 'dog'))

r-multi = match regex-compile '''
    :a
    ; match key = digits across lines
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

; 2. Invalid pattern and oversized pattern return Err (never panic)
c3 = match regex-compile '[unclosed' do
    | Err msg -> str-len msg > 0
    | Ok _    -> false
end
big = str-repeat 70000 'a'
c4 = match regex-compile big do
    | Err msg -> str-contains 'exceeds maximum' msg
    | Ok _    -> false
end

; 3. regex-match-at (anchored :p) vs regex-match-from (search :c) with full-string anchors/lookbehind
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

; Full-string anchor and lookbehind fidelity at non-zero byte offset:
; `^` must fail at offset 4, while `<?after 'abc '>` and `<<` must succeed.
c9 = (regex-match-at /^ \d+/ 4 text == None)
c10 = match regex-match-at /<?after 'abc '> << \d+ >>/ 4 text do
    | Some m -> (m.text == '123') and (m.start == 4)
    | None   -> false
end
; Boundary safety: negative, out-of-bounds, and mid-UTF-8-scalar offsets return None cleanly.
utf = '🦀12'
c11 = (regex-match-at /\d+/ (-1) utf == None)
    and (regex-match-at /\d+/ 1 utf == None)
    and (regex-match-at /\d+/ 99 utf == None)
    and (regex-match-from /\d+/ 1 utf == None)
c12 = match regex-match-at /\d+/ 4 utf do
    | Some m -> (m.text == '12') and (m.start == 4) and (m.end == 6)
    | None   -> false
end
; End-of-string zero-width match at offset == byte-len succeeds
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
    token:a wrap($open, $close) { $open ~ $close <ident> }
    rule:a  choose($mode) { <?eq($mode, 'hi')> <wrap('<<', '>>')> | <wrap('[', ']')> }
    rule:a  top { ^ <choose('hi')> <choose('lo')> $ }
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

    // 3. `$0` / `$1` are strictly reserved for capture backreferences across patterns, `<?eq>`, and subrule args.
    for (bad, needle) in [
        ("x = /(<alpha>+) $0/", "reserved"),
        (
            "grammar G do\n    token:a t { $0 }\nend\n",
            "Positional capture backreference `$0`",
        ),
        (
            "grammar G do\n    token:a t { <?eq($0, 'a')> 'x' }\nend\n",
            "reserved for capture backreferences",
        ),
        (
            "grammar G do\n    token:a t($a) { <t($0)> }\nend\n",
            "reserved for capture backreferences",
        ),
        (
            "grammar G do\n    token:a t($a) { $unknown }\nend\n",
            "Unknown rule parameter `$unknown`",
        ),
        (
            "grammar G do\n    token:a t(a) { 'x' }\nend\n",
            "must start with `$`",
        ),
        (
            "grammar G do\n    token:a t() { 'x' }\nend\n",
            "Empty parameter list `()`",
        ),
        (
            "grammar G do\n    token:a t($a, $a) { $a }\nend\n",
            "Duplicate grammar rule parameter `$a`",
        ),
        (
            "grammar G do\n    multi token:a op:sym<x>($a) { <sym> }\nend\n",
            "Cannot declare parameters on `:sym` variant",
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
    token:a loop($d) { $d <loop($d)> }
    token:a top($d)  { <loop($d)> }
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
    proto token:a p { 'a' <*> | 'z' }
    multi token:a p:sym<a> { <p> }
    token:a top { <p> | 'b' }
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
