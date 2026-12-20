use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    sync::Arc,
    vec,
};
use super::*;

#[test]
fn raku_regex_features_separators_classes_and_captures() {
    let rx = RegexProgram::compile(
        "$<key>=<ident> '=' $<nums>=[ [ <digit>+ ]+ %% ',' ]",
        RegexFlags {
            sigspace: true,
            ..Default::default()
        },
    )
    .expect("compile raku regex");
    let mut budget = 100_000;
    let m = rx
        .find_first("  ports = 80, 443, 8080,  ", &mut budget)
        .unwrap()
        .expect("should match");
    assert_eq!(m.captures.get("key").map(String::as_str), Some("ports"));
    assert_eq!(
        m.captures.get("nums").map(String::as_str),
        Some("80, 443, 8080,  ")
    );
}

#[test]
fn redos_pattern_halts_cleanly_at_step_budget() {
    let evil = RegexProgram::compile(
        "'a'* 'a'* 'a'* 'a'* 'a'* 'b'",
        RegexFlags::default(),
    )
    .unwrap();
    let mut budget = 5_000;
    let err = evil
        .find_first("aaaaaaaaaaaaaaaaaaaaaaaaaaac", &mut budget)
        .expect_err("pathological backtracking must hit step budget");
    assert_eq!(err, RegexRuntimeError::StepBudgetExceeded);
}

#[test]
fn static_left_recursion_check_catches_cycle() {
    let mut g = BTreeMap::new();
    g.insert(
        "expr".to_string(),
        Arc::new(RegexProgram::compile("<expr> '+' <digit>", RegexFlags::default()).unwrap()),
    );
    let err = check_grammar_left_recursion(&g).expect_err("must reject left recursion");
    assert!(matches!(err, RegexRuntimeError::LeftRecursion(_)));
}

#[test]
fn round_5_regex_capture_backtracking_lazy_perf_case_range_and_depth_cap() {
    // 1. Named & positional captures backtrack across suffix `'s'` / `'0'`.
    let rx_named =
        RegexProgram::compile("$<stem>=<alpha>+ 's'", RegexFlags::default()).unwrap();
    let mut budget = 10_000;
    let m = rx_named
        .find_first("cats", &mut budget)
        .unwrap()
        .expect("must backtrack inside named capture");
    assert_eq!(m.captures.get("stem").map(String::as_str), Some("cat"));

    let rx_pos = RegexProgram::compile("(<digit>+) '0'", RegexFlags::default()).unwrap();
    let m2 = rx_pos
        .find_first("100", &mut budget)
        .unwrap()
        .expect("must backtrack inside pos capture");
    assert_eq!(m2.pos, vec![Some("10".to_string())]);

    // 2. Quantified group backtracks inside alternation (`['ab' | 'a']+ 'b'` on `"ab"`).
    let rx_grp = RegexProgram::compile("['ab' | 'a']+ 'b'", RegexFlags::default()).unwrap();
    let m3 = rx_grp
        .find_first("ab", &mut budget)
        .unwrap()
        .expect("must backtrack inside quantified group");
    assert_eq!(m3.text, "ab");

    // 3. True lazy quantifier finishes in O(1) steps on a 50k string.
    let rx_lazy = RegexProgram::compile(".*? 'x'", RegexFlags::default()).unwrap();
    let mut big = String::from("x");
    big.push_str(&"a".repeat(50_000));
    let mut tight_budget = 200;
    let m4 = rx_lazy
        .find_first(&big, &mut tight_budget)
        .unwrap()
        .expect("lazy .*? must match immediately");
    assert_eq!(m4.text, "x");

    // 4. Case-insensitive `:i` cross-case range `<[Z..a]>` and Unicode folding.
    let rx_ci = RegexProgram::compile(
        "<[Z..a]>",
        RegexFlags {
            ignore_case: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(rx_ci.find_first("A", &mut budget).unwrap().is_some());
    assert!(rx_ci.find_first("z", &mut budget).unwrap().is_some());

    // 5. Deeply nested groups fail cleanly at compile time (no stack overflow).
    let deep = format!("{}{}", "(".repeat(100), ")".repeat(100));
    assert!(RegexProgram::compile(&deep, RegexFlags::default()).is_err());
}

#[test]
fn raku_s05_ltm_longest_token_literal_specificity_declarative_prefix_and_ratchet() {
    let mut budget = 100_000;

    // 1. `|` (LTM) picks longest match `'ab'`, whereas `||` (ordered) picks `'a'`.
    let rx_ltm = RegexProgram::compile("'a' | 'ab'", RegexFlags::default()).unwrap();
    let rx_ord = RegexProgram::compile("'a' || 'ab'", RegexFlags::default()).unwrap();
    assert_eq!(
        rx_ltm.find_first("ab", &mut budget).unwrap().unwrap().text,
        "ab"
    );
    assert_eq!(
        rx_ord.find_first("ab", &mut budget).unwrap().unwrap().text,
        "a"
    );

    // 2. Literal specificity tie-break: exact literal `'ifdef'` beats `<ident>` and
    //    `'if' <alpha>+` on equal-length matches regardless of branch order.
    let rx_spec =
        RegexProgram::compile("$<id>=<ident> | $<kw>='ifdef'", RegexFlags::default()).unwrap();
    let m_spec = rx_spec.find_first("ifdef", &mut budget).unwrap().unwrap();
    assert_eq!(
        m_spec.captures.get("kw").map(String::as_str),
        Some("ifdef")
    );
    assert!(!m_spec.captures.contains_key("id"));

    let rx_partial_lit = RegexProgram::compile(
        "$<gen>=['if' <alpha>+] | $<exact>='ifdef'",
        RegexFlags::default(),
    )
    .unwrap();
    let m_part = rx_partial_lit
        .find_first("ifdef", &mut budget)
        .unwrap()
        .unwrap();
    assert_eq!(
        m_part.captures.get("exact").map(String::as_str),
        Some("ifdef")
    );

    // 3. Declarative prefix stops at frugal/lazy quantifier `.+?`:
    //    `'abcd'` (decl=4, lit=4) beats `'a' .+? 'z'` (decl=1, lit=1) on `"abcdz"`.
    let rx_decl =
        RegexProgram::compile("'a' .+? 'z' | 'abcd'", RegexFlags::default()).unwrap();
    let m_decl = rx_decl.find_first("abcdz", &mut budget).unwrap().unwrap();
    assert_eq!(m_decl.text, "abcd");

    // 4. Grammar subrule LTM specificity: `<kw>` ('return') beats `<id>` (<alpha>+)
    //    even when `<id>` is declared first.
    let mut g = BTreeMap::new();
    g.insert(
        "id".to_string(),
        Arc::new(RegexProgram::compile("<alpha>+", RegexFlags::default()).unwrap()),
    );
    g.insert(
        "kw".to_string(),
        Arc::new(RegexProgram::compile("'return'", RegexFlags::default()).unwrap()),
    );
    g.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("^ [ <id> | <kw> ] $", RegexFlags::default()).unwrap()),
    );
    let (node, events) = parse_grammar(&g, "top", "return", &mut budget, true).unwrap();
    let root = node.expect("grammar must match");
    assert_eq!(root.children.len(), 1);
    assert_eq!(root.children[0].rule, "kw");
    assert!(
        events.iter().any(|ev| ev.kind == TraceEventKind::Ltm),
        "trace must record LTM decision event"
    );

    // 5. CPS continuation backtracking vs `:r` ratchet cut on LTM `|`.
    let rx_bt = RegexProgram::compile("[ 'a' | 'ab' ] 'b'", RegexFlags::default()).unwrap();
    assert_eq!(
        rx_bt.find_first("ab", &mut budget).unwrap().unwrap().text,
        "ab"
    );

    let rx_ratchet = RegexProgram::compile(
        "[ 'a' | 'ab' ] 'b'",
        RegexFlags {
            ratchet: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(
        rx_ratchet.find_first("ab", &mut budget).unwrap().is_none(),
        ":r ratchet must not backtrack out of LTM winner `'ab'`"
    );

    // 6. Deepest-offset failure diagnostic and live trace captures.
    let mut g_fail = BTreeMap::new();
    g_fail.insert(
        "pair".to_string(),
        Arc::new(
            RegexProgram::compile(
                "$<k>=<ident> '=' $<v>=<digit>+",
                RegexFlags {
                    sigspace: true,
                    ..Default::default()
                },
            )
            .unwrap(),
        ),
    );
    g_fail.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("^ <pair> $", RegexFlags::default()).unwrap()),
    );
    let (ok_node, ok_events) =
        parse_grammar(&g_fail, "top", "port = 8080", &mut budget, true).unwrap();
    assert!(ok_node.is_some());
    let pair_match = ok_events
        .iter()
        .find(|e| e.kind == TraceEventKind::Match && e.rule == "pair")
        .expect("pair match event");
    assert_eq!(pair_match.captures.get("k").map(String::as_str), Some("port"));
    assert_eq!(pair_match.captures.get("v").map(String::as_str), Some("8080"));

    let (fail_node, fail_events) =
        parse_grammar(&g_fail, "top", "port = abc", &mut budget, true).unwrap();
    assert!(fail_node.is_none());
    let pair_fail = fail_events
        .iter()
        .find(|e| e.kind == TraceEventKind::Fail && e.rule == "pair")
        .expect("pair fail event");
    assert_eq!(pair_fail.end, 7, "must pinpoint byte 7 where <digit> failed");
    assert!(
        pair_fail.detail.contains("<digit>"),
        "expected <digit> in failure detail, got: {}",
        pair_fail.detail
    );
}

#[test]
fn kikko_alpha_custom_ws_ascii_cut_lookahead_params_large_linear_and_bounds() {
    let mut budget = 1_000_000;

    // 1. Custom `<ws>` override skips ASCII space/LF + `#` comments, rejects `\r` and NBSP.
    let rule_a = RegexFlags::parse_adverbs(":rule:a").unwrap();
    let token_a = RegexFlags::parse_adverbs(":token:a").unwrap();
    assert!(rule_a.ratchet && rule_a.sigspace && rule_a.ascii);
    assert!(token_a.ratchet && !token_a.sigspace && token_a.ascii);

    let mut g = BTreeMap::new();
    g.insert(
        "ws".to_string(),
        Arc::new(RegexProgram::compile("[ <[\\ \\t\\n]> | '#' <-[\\n\\r]>* ]*", token_a).unwrap()),
    );
    g.insert(
        "keyword".to_string(),
        Arc::new(RegexProgram::compile("[ 'import' | 'let' ] <!before <alnum>>", token_a).unwrap()),
    );
    g.insert(
        "ident".to_string(),
        Arc::new(RegexProgram::compile("<!keyword> <alpha + [_]> <alnum + [_ -]>*", token_a).unwrap()),
    );
    g.insert(
        "scalar".to_string(),
        Arc::new(
            RegexProgram::compile(
                "\"'\" <[\\x20.. \\x7E] - ['\\\\]>* \"'\" | <digit>+ | 'true' | 'false'",
                token_a,
            )
            .unwrap(),
        ),
    );
    g.insert(
        "val".to_string(),
        Arc::new(
            RegexProgram::compile_with_params(
                " <?eq($mode, 'lambda')> <ident> ':' :: '[' [ <ident> ]* ']' | 'lib.mkDefault' :: <scalar> | <scalar> ",
                rule_a,
                &["mode"],
            )
            .unwrap(),
        ),
    );
    g.insert(
        "attr".to_string(),
        Arc::new(
            RegexProgram::compile_with_params(
                " $<k>=<ident> '=' :: [ <?eq($ctx, 'pkgs')> <val('lambda')> | <val('scalar')> ] ';' ",
                rule_a,
                &["ctx"],
            )
            .unwrap(),
        ),
    );
    g.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(
                " ^ '{' :: <attr('scalar')>* '}' $ ",
                rule_a,
            )
            .unwrap(),
        ),
    );

    // Valid input with comments & custom `<ws>` parses cleanly to SpanNode.
    let ok_src = "# leading comment\n{\n  host = lib.mkDefault 'kikko'; # inline\n  port = 443;\n}\n";
    let (ok_res, _) =
        parse_grammar_spans(&g, "top", ok_src, GrammarOptions::default(), &mut budget, false);
    let root = ok_res.expect("custom ws + rule:a + parameterized rules must succeed");
    assert_eq!(root.children.len(), 2);
    assert_eq!(&ok_src[root.children[0].captures["k"].0..root.children[0].captures["k"].1], "host");

    // Cut (`::`) after `lib.mkDefault` commits and pinpoints exact line:col & expected tokens.
    let bad_functor = "{\n  host = lib.mkDefault { __functor = 1; };\n}\n";
    let (err_res, _) = parse_grammar_spans(
        &g,
        "top",
        bad_functor,
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let err = err_res.expect_err("lib.mkDefault { __functor } must fail after :: cut");
    assert!(err.committed, "failure after :: must be marked committed");
    assert_eq!(err.line, 2);
    assert_eq!(err.rule, "scalar");
    assert!(err.found.contains('{'), "expected '{{' in found, got: {}", err.found);

    // `:a` / `:ascii` rejects Unicode NBSP (`\u{00A0}`), Arabic-Indic digits, and BiDi overrides.
    let bad_nbsp = "{\n  host =\u{00A0}'kikko';\n}\n";
    let (nbsp_res, _) = parse_grammar_spans(
        &g,
        "top",
        bad_nbsp,
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let nbsp_err = nbsp_res.expect_err("NBSP must be rejected under custom ASCII ws");
    assert!(nbsp_err.found.contains("U+00A0"), "got: {:?}", nbsp_err);

    let bad_bidi = "{\n  host = '\u{202E}evil';\n}\n";
    let (bidi_res, _) = parse_grammar_spans(
        &g,
        "top",
        bad_bidi,
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let bidi_err = bidi_res.expect_err("BiDi override must be rejected");
    assert!(bidi_err.found.contains("U+202E"), "got: {:?}", bidi_err);

    let rx_ascii_ws = RegexProgram::compile("^ \\s+ $", RegexFlags::parse_adverbs(":a").unwrap()).unwrap();
    assert!(rx_ascii_ws.find_first(" \t\n", &mut budget).unwrap().is_some());
    assert!(rx_ascii_ws.find_first("\u{00A0}", &mut budget).unwrap().is_none());
    assert!(rx_ascii_ws.find_first("\u{2028}", &mut budget).unwrap().is_none());

    // `<!keyword>` rejects `import = 1;` while allowing `imported = 1;`.
    let bad_kw = "{ import = 1; }";
    assert!(parse_grammar_spans(&g, "top", bad_kw, GrammarOptions::default(), &mut budget, false).0.is_err());
    let ok_kw_prefix = "{ imported = 1; }";
    assert!(parse_grammar_spans(&g, "top", ok_kw_prefix, GrammarOptions::default(), &mut budget, false).0.is_ok());

    // Parameterized rule allows lambda only when arg == 'lambda'.
    let mut g_pkg = g.clone();
    g_pkg.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(" ^ '{' :: <attr('pkgs')>* '}' $ ", rule_a).unwrap()),
    );
    assert!(parse_grammar_spans(&g_pkg, "top", "{ packages = p: [ firefox git ]; }", GrammarOptions::default(), &mut budget, false).0.is_ok());
    assert!(parse_grammar_spans(&g, "top", "{ packages = p: [ firefox git ]; }", GrammarOptions::default(), &mut budget, false).0.is_err());

    // 1,000-entry file parses cleanly in linear time (proving the 384-item cap is gone).
    let mut big_nix = String::from("{\n");
    for i in 0..1000 {
        big_nix.push_str(&format!("  key_{} = {};\n", i, i));
    }
    big_nix.push_str("}\n");
    let mut big_budget = 2_000_000;
    let (big_res, _) = parse_grammar_spans(
        &g,
        "top",
        &big_nix,
        GrammarOptions::default(),
        &mut big_budget,
        false,
    );
    let big_node = big_res.expect("1,000-entry grammar must parse cleanly with no 384 cap");
    assert_eq!(big_node.children.len(), 1000);

    // Configurable `max_depth` and `max_bytes` fail cleanly with structured `ParseError`.
    let mut g_nest = BTreeMap::new();
    g_nest.insert(
        "list".to_string(),
        Arc::new(RegexProgram::compile("'[' <list>? ']'", token_a).unwrap()),
    );
    let deep_brackets = format!("{}{}", "[".repeat(120), "]".repeat(120));
    let (depth_err, _) = parse_grammar_spans(
        &g_nest,
        "list",
        &deep_brackets,
        GrammarOptions {
            max_depth: 32,
            ..Default::default()
        },
        &mut budget,
        false,
    );
    assert_eq!(depth_err.unwrap_err().kind, ParseErrorKind::MaxDepth);

    let (bytes_err, _) = parse_grammar_spans(
        &g,
        "top",
        &big_nix,
        GrammarOptions {
            max_bytes: 128,
            ..Default::default()
        },
        &mut budget,
        false,
    );
    assert_eq!(bytes_err.unwrap_err().kind, ParseErrorKind::InputTooLarge);

    // Left-recursion check catches `ws: rx:rule{ 'a'? 'b' }` nullable-prefix self-cycle statically,
    // while allowing `ws: rx:rule{ 'a' 'b' }` which consumes `'a'` before `<ws>`.
    let mut g_bad_ws = BTreeMap::new();
    g_bad_ws.insert(
        "ws".to_string(),
        Arc::new(RegexProgram::compile("'a'? 'b'", rule_a).unwrap()),
    );
    let err_ws = check_grammar_left_recursion(&g_bad_ws)
        .expect_err("nullable-prefix sigspace ws calling itself must be rejected statically");
    assert!(matches!(err_ws, RegexRuntimeError::LeftRecursion(_)));

    let mut g_ok_ws = BTreeMap::new();
    g_ok_ws.insert(
        "ws".to_string(),
        Arc::new(RegexProgram::compile("'a' 'b'", rule_a).unwrap()),
    );
    assert!(check_grammar_left_recursion(&g_ok_ws).is_ok());

    // Silent consuming `<.ident>` omits child nodes while still consuming tokens.
    let mut g_silent = g.clone();
    g_silent.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(" ^ <.ident> '=' <ident> $ ", rule_a).unwrap()),
    );
    let (silent_res, _) = parse_grammar_spans(
        &g_silent,
        "top",
        "lhs = rhs",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let silent_root = silent_res.expect("<.ident> must consume silently");
    assert_eq!(silent_root.children.len(), 1);
    assert_eq!(
        &"lhs = rhs"[silent_root.children[0].start..silent_root.children[0].end],
        "rhs"
    );
}

#[test]
fn raku_s05_conjunction_amp_and_double_amp_ltm_captures_and_left_recursion() {
    let mut budget = 500_000;
    let dflt = RegexFlags::default();

    // Basic `&` same-span conjunction: 4..8 lowercase alnum containing a digit.
    let rx_pw = RegexProgram::compile(
        "^ <[a..z0..9]> ** 4..8 & .* <digit> .* $",
        dflt,
    )
    .unwrap();
    assert!(rx_pw.find_first("abc12", &mut budget).unwrap().is_some());
    assert!(rx_pw.find_first("abcdef", &mut budget).unwrap().is_none());
    assert!(rx_pw.find_first("ab1", &mut budget).unwrap().is_none());
    assert!(rx_pw.find_first("Abc12", &mut budget).unwrap().is_none());

    // Precedence: `&` binds tighter than `|`, so `a & b | c & d` == `(a & b) | (c & d)`.
    let rx_prec = RegexProgram::compile(
        "^ [ 'ab' & <alpha>+ | '12' & <digit>+ ] $",
        dflt,
    )
    .unwrap();
    assert!(rx_prec.find_first("ab", &mut budget).unwrap().is_some());
    assert!(rx_prec.find_first("12", &mut budget).unwrap().is_some());
    assert!(rx_prec.find_first("a1", &mut budget).unwrap().is_none());

    // Declarative `&` vs sequential `&&` on lazy + greedy conjuncts.
    let rx_decl = RegexProgram::compile("'a'+? & 'a'+", dflt).unwrap();
    let rx_seq = RegexProgram::compile("'a'+? && 'a'+", dflt).unwrap();
    assert_eq!(
        rx_decl.find_first("aaa", &mut budget).unwrap().unwrap().text,
        "aaa"
    );
    assert_eq!(
        rx_seq.find_first("aaa", &mut budget).unwrap().unwrap().text,
        "a"
    );

    // Captures across both conjuncts preserve left-to-right order even with tight RHS driver.
    let rx_caps = RegexProgram::compile(
        "$<left>=[.*] & $<right>='hello'",
        dflt,
    )
    .unwrap();
    let m = rx_caps
        .find_first("hello world", &mut budget)
        .unwrap()
        .expect("conjunction with tight literal RHS must match");
    assert_eq!(m.text, "hello");
    assert_eq!(m.captures.get("left").map(String::as_str), Some("hello"));
    assert_eq!(m.captures.get("right").map(String::as_str), Some("hello"));

    // Outer continuation backtracking across both branches of `&&` and `&`.
    let rx_bt = RegexProgram::compile(
        "[ 'a'+ && .* ] 'a'",
        dflt,
    )
    .unwrap();
    assert_eq!(
        rx_bt.find_first("aaaa", &mut budget).unwrap().unwrap().text,
        "aaaa"
    );

    // LTM specificity: `<ident> & 'while'` wins over `<ident>` on `"while"`,
    // while `<ident>` wins on `"whilex"`.
    let mut g_ltm = BTreeMap::new();
    g_ltm.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(
                "$<kw>=[<ident> & 'while'] | $<id>=<ident>",
                RegexFlags::parse_adverbs(":r").unwrap(),
            )
            .unwrap(),
        ),
    );
    let (res_kw, _) = parse_grammar_spans(
        &g_ltm,
        "top",
        "while",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let kw_node = res_kw.unwrap();
    assert!(kw_node.captures.contains_key("kw"));
    assert!(!kw_node.captures.contains_key("id"));

    let (res_id, _) = parse_grammar_spans(
        &g_ltm,
        "top",
        "whilex",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let id_node = res_id.unwrap();
    assert!(id_node.captures.contains_key("id"));
    assert!(!id_node.captures.contains_key("kw"));

    // Compile error on `&&&`.
    assert!(RegexProgram::compile("'a' &&& 'a'", dflt).is_err());

    // Static left-recursion catches cycle in the second branch of `&` and `&&`.
    let mut g_lr = BTreeMap::new();
    g_lr.insert(
        "expr".to_string(),
        Arc::new(RegexProgram::compile("'x' & <expr>", dflt).unwrap()),
    );
    assert!(matches!(
        check_grammar_left_recursion(&g_lr),
        Err(RegexRuntimeError::LeftRecursion(_))
    ));
}

#[test]
fn raku_s05_goal_matching_tilde_diagnostics_sigspace_nesting_and_traces() {
    let mut budget = 500_000;
    let dflt = RegexFlags::default();
    let rule_flags = RegexFlags::parse_adverbs(":rule").unwrap();
    let tok_flags = RegexFlags::parse_adverbs(":token").unwrap();

    // Grammar with nested goal-matching delimiters (`(` ~ `)` and `[` ~ `]`).
    let mut g = BTreeMap::new();
    g.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(" ^ <expr> $ ", rule_flags).unwrap()),
    );
    g.insert(
        "expr".to_string(),
        Arc::new(
            RegexProgram::compile(" <paren> | <bracket> | <ident> | <digit>+ ", rule_flags)
                .unwrap(),
        ),
    );
    g.insert(
        "paren".to_string(),
        Arc::new(RegexProgram::compile(" '(' ~ ')' <expr>* ", rule_flags).unwrap()),
    );
    g.insert(
        "bracket".to_string(),
        Arc::new(RegexProgram::compile(" '[' ~ ']' <expr>* ", rule_flags).unwrap()),
    );

    // Valid nested sigspace input matches cleanly.
    let (ok_res, ok_trace) = parse_grammar_spans(
        &g,
        "top",
        "( foo [ 1 2 ] )",
        GrammarOptions::default(),
        &mut budget,
        true,
    );
    assert!(ok_res.is_ok(), "nested goal match failed: {:?}", ok_res);
    assert!(
        ok_trace.iter().any(|ev| ev.kind == TraceEventKind::Goal),
        "goal trace events must be recorded"
    );

    // Missing outer closer pinpoints opener line/col and EOF.
    let (miss_outer, miss_trace) = parse_grammar_spans(
        &g,
        "top",
        "(a (b c)",
        GrammarOptions::default(),
        &mut budget,
        true,
    );
    let err_outer = miss_outer.expect_err("unclosed outer paren must fail");
    assert!(err_outer.committed);
    assert_eq!(err_outer.offset, 8);
    assert_eq!(err_outer.line, 1);
    assert_eq!(err_outer.col, 9);
    assert_eq!(err_outer.rule, "paren");
    assert_eq!(err_outer.expected, vec!["')'".to_string()]);
    assert!(
        err_outer.message.contains("Expected closing ')'")
            && err_outer.message.contains("to match '(' at line 1:1"),
        "unexpected goal error: {}",
        err_outer.message
    );
    assert!(
        miss_trace
            .iter()
            .any(|ev| ev.kind == TraceEventKind::Goal && ev.detail.contains("missing closing ')'")),
        "trace must record missing closing goal event"
    );

    // Mismatched inner closer `([1 2)` reports missing `']'` opened at line 1:2, found `')'`.
    let (mismatch_res, _) = parse_grammar_spans(
        &g,
        "top",
        "([1 2)",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let err_mm = mismatch_res.expect_err("mismatched bracket must fail");
    assert_eq!(err_mm.offset, 5);
    assert_eq!(err_mm.rule, "bracket");
    assert!(
        err_mm.message.contains("Expected closing ']'")
            && err_mm.message.contains("to match '[' at line 1:2")
            && err_mm.found.contains(')'),
        "unexpected mismatch error: {}",
        err_mm.message
    );

    // Inner body failure must NOT falsely report missing closer when closer is present.
    let mut g_num = BTreeMap::new();
    g_num.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("^ '(' ~ ')' <digit>+ $", tok_flags).unwrap()),
    );
    let (inner_fail, _) = parse_grammar_spans(
        &g_num,
        "top",
        "(abc)",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let err_inner = inner_fail.expect_err("non-digit body must fail");
    assert_eq!(err_inner.offset, 1);
    assert!(
        !err_inner.message.contains("Expected closing ')'"),
        "inner body failure must not be misreported as missing closer: {}",
        err_inner.message
    );

    // Post-goal continuation failure must NOT falsely report missing closer.
    let mut g_semi = BTreeMap::new();
    g_semi.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("^ '(' ~ ')' <ident> ';' $", tok_flags).unwrap()),
    );
    let (semi_fail, _) = parse_grammar_spans(
        &g_semi,
        "top",
        "(foo)",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let err_semi = semi_fail.expect_err("missing semicolon must fail");
    assert_eq!(err_semi.offset, 5);
    assert!(
        err_semi.message.contains("';'"),
        "expected semicolon failure, got: {}",
        err_semi.message
    );

    // Greedy inner backtracking (`'"' ~ '"' .*`) finds closing quote and still
    // scans past broken openers in `regex-match`.
    let rx_q = RegexProgram::compile("'\"' ~ '\"' .*", dflt).unwrap();
    assert_eq!(
        rx_q.find_first("\"hello\" world", &mut budget)
            .unwrap()
            .unwrap()
            .text,
        "\"hello\""
    );
    let rx_p = RegexProgram::compile("'(' ~ ')' <digit>+", dflt).unwrap();
    assert_eq!(
        rx_p.find_first("broken (123 valid (456)", &mut budget)
            .unwrap()
            .unwrap()
            .text,
        "(456)"
    );

    // Consecutive and right-associative nested `~`, plus parameterized `$0 ~ $1`.
    let rx_consec =
        RegexProgram::compile("'if' '(' ~ ')' <ident> '{' ~ '}' <digit>+", rule_flags).unwrap();
    assert!(rx_consec
        .find_first("if ( ok ) { 42 }", &mut budget)
        .unwrap()
        .is_some());
    let rx_nested = RegexProgram::compile("'(' ~ ')' '[' ~ ']' <ident>", tok_flags).unwrap();
    assert_eq!(
        rx_nested.find_first("([hi])", &mut budget).unwrap().unwrap().text,
        "([hi])"
    );

    let mut g_param = BTreeMap::new();
    g_param.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("^ <wrap('<<', '>>')> $", tok_flags).unwrap()),
    );
    g_param.insert(
        "wrap".to_string(),
        Arc::new(
            RegexProgram::compile_with_params("$open ~ $close <ident>", tok_flags, &["open", "close"])
                .unwrap(),
        ),
    );
    let (p_err, _) = parse_grammar_spans(
        &g_param,
        "top",
        "<<hello",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let err_p = p_err.expect_err("missing parameterized closer must fail");
    assert!(
        err_p.message.contains("Expected closing '>>'")
            && err_p.message.contains("to match '<<' at line 1:1"),
        "parameterized goal error must resolve $0/$1: {}",
        err_p.message
    );

    // Compile-time rejections for malformed `~` forms.
    assert!(RegexProgram::compile("~ ')' <ident>", dflt).is_err());
    assert!(RegexProgram::compile("'(' ~", dflt).is_err());
    assert!(RegexProgram::compile("'(' ~ ')'", dflt).is_err());
    assert!(RegexProgram::compile(":: ~ ')' <ident>", dflt).is_err());
    assert!(RegexProgram::compile("'(' ~ :: <ident>", dflt).is_err());

    // `Cut` trace event recorded for `::` and `:::`.
    let mut g_cut = BTreeMap::new();
    g_cut.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("'let' :: <ident> | 'let'", rule_flags).unwrap()),
    );
    let (cut_res, cut_trace) = parse_grammar_spans(
        &g_cut,
        "top",
        "let 123",
        GrammarOptions::default(),
        &mut budget,
        true,
    );
    assert!(cut_res.is_err());
    assert!(
        cut_trace.iter().any(|ev| ev.kind == TraceEventKind::Cut),
        "cut trace event must be recorded"
    );
}

#[test]
fn wave6_r1_audit_regressions_cuts_driver_diagnostics_goal_leaks_ltm_and_sanitization() {
    let mut budget = 1_000_000;
    let dflt = RegexFlags::default();
    let tok = RegexFlags::parse_adverbs(":token").unwrap();

    // H1: `&` and `&&` under `:r` must preserve `::` and `:::` cuts and `committed_fail`
    // (across both `||` and LTM `|` tiebreaks, plus `driver_idx == 0` and `driver_idx != 0`).
    for pat in [
        "[ ['a' :: 'b' && 'a' 'b'] 'c' ] || 'a' 'b' 'X'",
        "[ ['a' ::: 'b' && 'a' 'b'] 'c' ] || 'a' 'b' 'X'",
        "[ ['a' :: 'b' & 'a' 'b'] 'c' ] || 'a' 'b' 'X'",
        "[ ['a' 'b' & 'a' :: 'b'] 'c' ] || 'a' 'b' 'X'",
        "[ [.+? & 'a' :: 'b'] 'c' ] || 'a' 'b' 'X'",
        "[ ['a' :: 'b' & 'a' 'b'] 'c' ] | ['a' .+? 'X']",
    ] {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(pat, tok).unwrap()));
        let (res, _) = parse_grammar_spans(&g, "top", "abX", GrammarOptions::default(), &mut budget, false);
        let err = res.expect_err("cut inside ratcheted conjunction must block fallback branch");
        assert!(err.committed, "pat `{}` must record committed_fail: {:?}", pat, err);
        assert_eq!(err.offset, 2, "pat `{}` must point at offset 2: {:?}", pat, err);
        assert!(err.expected.contains(&"'c'".to_string()), "got {:?}", err);
    }

    // H2: `&` with `driver_idx != 0` preserves FAILGOAL, `::` cuts, furthest expected, and Goal traces.
    let mut g_h2a = BTreeMap::new();
    g_h2a.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(".+? & '(' ~ ')' 'a'", dflt).unwrap()),
    );
    let (h2a_res, h2a_trace) =
        parse_grammar_spans(&g_h2a, "top", "(a", GrammarOptions::default(), &mut budget, true);
    let h2a_err = h2a_res.expect_err("missing closer in RHS driver must fail");
    assert!(h2a_err.committed);
    assert_eq!(h2a_err.offset, 2);
    assert!(h2a_err.message.contains("Expected closing ')'"));
    assert!(
        h2a_trace
            .iter()
            .any(|ev| ev.kind == TraceEventKind::Goal && ev.detail.contains("missing closing ')'")),
        "trace must record Goal failure from RHS driver"
    );

    let mut g_h2b = BTreeMap::new();
    g_h2b.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("\\w+? & ['a' 'b' :: 'c']", dflt).unwrap()),
    );
    let (h2b_res, _) =
        parse_grammar_spans(&g_h2b, "top", "ab", GrammarOptions::default(), &mut budget, false);
    let h2b_err = h2b_res.expect_err("cut in RHS driver must fail");
    assert!(h2b_err.committed);
    assert_eq!(h2b_err.offset, 2);
    assert!(h2b_err.expected.contains(&"'c'".to_string()));

    let mut g_h2c = BTreeMap::new();
    g_h2c.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(".+? & ['a' .+? 'z']", dflt).unwrap()),
    );
    let (h2c_res, _) =
        parse_grammar_spans(&g_h2c, "top", "ab", GrammarOptions::default(), &mut budget, false);
    let h2c_err = h2c_res.expect_err("failed RHS driver must report furthest expected");
    assert_eq!(h2c_err.offset, 2);
    assert!(h2c_err.expected.contains(&"'z'".to_string()));

    // H3: Abandoned `goal_fail` must not override strictly deeper failures or taint backtracked subrule traces.
    for pat in [
        "^ ['(' ~ ')' 'a']? '(' 'a' 'b' ';' $",
        "^ [ ['(' ~ ')' 'a'] | ['(' 'a'] ] 'b' ';' $",
    ] {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(pat, dflt).unwrap()));
        let (res, _) = parse_grammar_spans(&g, "top", "(ab?", GrammarOptions::default(), &mut budget, false);
        let err = res.expect_err("must fail on '?' instead of ';'");
        assert_eq!(err.offset, 3, "pat `{}` reported stale offset: {:?}", pat, err);
        assert!(err.expected.contains(&"';'".to_string()), "got {:?}", err);
    }

    let mut g_h3_trace = BTreeMap::new();
    g_h3_trace.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("[ 'a'+ <paren> ] | [ 'a' <paren> ]", dflt).unwrap()),
    );
    g_h3_trace.insert(
        "paren".to_string(),
        Arc::new(RegexProgram::compile("'(' ~ ')' '1'", tok).unwrap()),
    );
    let (_, h3_trace) =
        parse_grammar_spans(&g_h3_trace, "top", "aa(1", GrammarOptions::default(), &mut budget, true);
    for ev in &h3_trace {
        if ev.kind == TraceEventKind::Fail && ev.rule == "paren" && ev.offset == 1 {
            assert!(
                !ev.detail.contains("expected closing ')'"),
                "backtracked paren failure at offset 1 must not reuse stale goal_fail: {:?}",
                ev
            );
        }
    }

    // H4: Multi-yield `Quant` inside `Seq` under `ConjLongest` under `AltLongest` must not drop valid matches.
    let rx_h4 = RegexProgram::compile("[ ['a'+ 'a' & 'a'+ 'a'] 'a' ] | 'x'", dflt).unwrap();
    assert_eq!(
        rx_h4.find_first("aaa", &mut budget).unwrap().unwrap().text,
        "aaa"
    );

    // M1: Wrapped lazy/ordered branches in `&` still select the greedy driver.
    for (pat, input, expected) in [
        ("('a'+?) & 'a'+", "aaa", "aaa"),
        ("$<x>='a'+? & 'a'+", "aaa", "aaa"),
        ("['a' .+? 'a'] & ['a' ['a' | 'aa'] 'a']", "aaaa", "aaaa"),
        ("['a' .+? 'b'] & ['a' .+ 'b']", "abxb", "abxb"),
    ] {
        let rx = RegexProgram::compile(pat, dflt).unwrap();
        assert_eq!(
            rx.find_first(input, &mut budget).unwrap().unwrap().text,
            expected,
            "pat `{}` must match longest",
            pat
        );
    }

    // M2: Control chars, ANSI ESC, newlines, and BiDi overrides in opener/closer are sanitized.
    let mut g_bidi = BTreeMap::new();
    g_bidi.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("'\x1b[31m\n\u{202E}' ~ ']' 'a'", tok).unwrap()),
    );
    let (bidi_res, _) = parse_grammar_spans(
        &g_bidi,
        "top",
        "\x1b[31m\n\u{202E}a",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let bidi_err = bidi_res.expect_err("unclosed opener must fail");
    assert!(!bidi_err.message.contains('\x1b'), "ESC leaked: {:?}", bidi_err.message);
    assert!(!bidi_err.message.contains('\n'), "newline leaked: {:?}", bidi_err.message);
    assert!(!bidi_err.message.contains('\u{202E}'), "BiDi leaked: {:?}", bidi_err.message);
    assert!(bidi_err.message.contains("\\u{202E}"));

    // L2: Bare `::` / `:::` rejected as `~` body.
    assert!(RegexProgram::compile("'(' ~ ')' ::", dflt).is_err());
    assert!(RegexProgram::compile("'(' ~ ')' :::", dflt).is_err());

    // R2-H1: `ConjLongest` (`driver_idx != 0`) unwinds with `CutRule` so `::` inside
    // `branches[driver_idx]` cannot downgrade an outer `:::` cut to `Fail` and overwrite
    // `exact_override`.
    let mut g_r2h1 = BTreeMap::new();
    g_r2h1.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(
                "[ .+? & [ [ 'a' 'b' :: 'c' | 'z' ] | 'a' ] ] [ 'b' 'c' :: 'W' | '' ::: 'Y' ] || 'a' 'b' 'c'",
                tok,
            )
            .unwrap(),
        ),
    );
    let (r2h1_res, _) = parse_grammar_spans(
        &g_r2h1,
        "top",
        "abc",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let r2h1_err = r2h1_res.expect_err("outer ::: cut must not be downgraded by driver ::");
    assert!(r2h1_err.committed, "must remain committed: {:?}", r2h1_err);
    assert_eq!(r2h1_err.offset, 3, "must report EOF cut: {:?}", r2h1_err);
    assert!(r2h1_err.expected.contains(&"'Y'".to_string()), "got {:?}", r2h1_err);

    // R2-M1: `node_is_non_greedy_driver` inspects through `Goal`, `AltLongest`, and `Quant`.
    for (pat, input, expected) in [
        ("['(' ~ ')' .*?] & ['(' .* ')']", "(a)b)", "(a)b)"),
        ("['a'+? | 'b'] & 'a'+", "aaa", "aaa"),
        ("['a'+?]+ & 'a'+", "aaa", "aaa"),
    ] {
        let rx = RegexProgram::compile(pat, dflt).unwrap();
        assert_eq!(
            rx.find_first(input, &mut budget).unwrap().unwrap().text,
            expected,
            "pat `{}` must choose greedy driver",
            pat
        );
    }

    // R2-L1: Driver trace replay preserves subrule `Fail` `end` and `detail` symmetrically.
    let mut g_r2l1 = BTreeMap::new();
    g_r2l1.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(".+? & <paren>", dflt).unwrap()),
    );
    g_r2l1.insert(
        "paren".to_string(),
        Arc::new(RegexProgram::compile("'(' ~ ')' 'a'", dflt).unwrap()),
    );
    let (r2l1_res, r2l1_trace) = parse_grammar_spans(
        &g_r2l1,
        "top",
        "(a",
        GrammarOptions::default(),
        &mut budget,
        true,
    );
    let r2l1_err = r2l1_res.expect_err("missing closer in RHS subrule driver must fail");
    assert!(r2l1_err.committed);
    assert_eq!(r2l1_err.offset, 2);
    let paren_fail = r2l1_trace
        .iter()
        .find(|ev| ev.kind == TraceEventKind::Fail && ev.rule == "paren")
        .expect("replayed driver trace must include Fail event for <paren>");
    assert_eq!(paren_fail.end, 2, "paren Fail end must match offset 2: {:?}", paren_fail);
    assert!(
        paren_fail.detail.contains("expected closing ')'"),
        "paren Fail detail must match <paren> & .+? symmetrically: {:?}",
        paren_fail
    );
}

#[test]
fn raku_s05_anychar_matches_newline_and_crlf_end_of_line() {
    let mut budget = 100_000;
    let dflt = RegexFlags::default();
    let tok = RegexFlags {
        ratchet: true,
        ..Default::default()
    };

    // Raku S05: `so "\n" ~~ /./` is `True`; `\N` excludes newlines.
    let dot = RegexProgram::compile(".", dflt).unwrap();
    let m_nl = dot
        .find_first("\n", &mut budget)
        .unwrap()
        .expect("`.` must match `\\n` per Raku S05");
    assert_eq!(m_nl.text, "\n");
    assert_eq!((m_nl.start, m_nl.end), (0, 1));

    let not_nl = RegexProgram::compile("\\N", dflt).unwrap();
    assert!(
        not_nl.find_first("\n", &mut budget).unwrap().is_none(),
        "`\\N` must continue rejecting `\\n`"
    );

    // Idiomatic multiline block comment `'/*' .*? '*/'` works across LF and CRLF.
    let block_comment = RegexProgram::compile("'/*' .*? '*/'", tok).unwrap();
    let m_lf = block_comment
        .find_first("/* line 1\nline 2 */ tail", &mut budget)
        .unwrap()
        .expect("multiline `.*?` block comment must match across LF");
    assert_eq!(m_lf.text, "/* line 1\nline 2 */");

    let m_crlf = block_comment
        .find_first("/* line 1\r\nline 2 */ tail", &mut budget)
        .unwrap()
        .expect("multiline `.*?` block comment must match across CRLF");
    assert_eq!(m_crlf.text, "/* line 1\r\nline 2 */");

    // `$$` (`Anchor::EndOfLine`) matches before `\r\n`, before `\n`, and at EOF.
    let line_rx = RegexProgram::compile("^^ \\N* $$", tok).unwrap();
    let all = line_rx.find_all("alpha\r\nbeta\ngamma", &mut budget).unwrap();
    let texts: alloc::vec::Vec<&str> = all.iter().map(|m| m.text.as_str()).collect();
    assert_eq!(texts, alloc::vec!["alpha", "beta", "gamma"]);
}

#[test]
fn ratchet_quantified_alternations_avoid_cps_depth_overflow_and_preserve_cuts() {
    let mut budget = 2_000_000;
    let tok = RegexFlags {
        ratchet: true,
        ascii: true,
        ..Default::default()
    };

    // 1. 10 KB escaped string with lazy alternation (`[ '\\' . | <-["]> ]*?`)
    //    previously hit MAX_CPS_DEPTH = 128 after ~128 characters.
    let str_rx = RegexProgram::compile("'\"' [ '\\\\' . | <-[\"]> ]*? '\"'", tok).unwrap();
    let mut long_str = String::from("\"");
    for i in 0..5_000 {
        if i % 50 == 0 {
            long_str.push_str("\\\"");
        } else {
            long_str.push('a');
        }
    }
    long_str.push('"');
    let m = str_rx
        .find_first(&long_str, &mut budget)
        .expect("10 KB escaped string must not hit MAX_CPS_DEPTH")
        .expect("escaped string must match");
    assert_eq!(m.start, 0);
    assert_eq!(m.end, long_str.len());

    // 2. 10 KB nested multiline block comment in a grammar.
    let mut g = BTreeMap::new();
    g.insert(
        "block".to_string(),
        Arc::new(RegexProgram::compile("'/*' [ <block> || . ]*? '*/'", tok).unwrap()),
    );
    let mut big_comment = String::from("/* ");
    big_comment.push_str(&"x\n".repeat(2_000));
    big_comment.push_str("/* inner */ ");
    big_comment.push_str(&"y".repeat(2_000));
    big_comment.push_str(" */");
    let (res, _) = parse_grammar_spans(
        &g,
        "block",
        &big_comment,
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let node = res.expect("large nested multiline block comment must parse without MaxDepthExceeded");
    assert_eq!((node.start, node.end), (0, big_comment.len()));

    // 3. Inline `[:!r ...]` inside a `:r` token still backtracks properly.
    let inline_bt = RegexProgram::compile("[:!r 'ab' | 'a' ] 'b'", tok).unwrap();
    let m_bt = inline_bt
        .find_first("ab", &mut budget)
        .unwrap()
        .expect("inline [:!r ...] alternation must still backtrack");
    assert_eq!(m_bt.text, "ab");

    let inline_bt_quant = RegexProgram::compile("[:!r ['ab' | 'a']+ ] 'b'", tok).unwrap();
    let m_bt_q = inline_bt_quant
        .find_first("ab", &mut budget)
        .unwrap()
        .expect("inline [:!r ...+] quantifier must still backtrack");
    assert_eq!(m_bt_q.text, "ab");

    // 4. Cut `::` inside a ratchet alternation still reports committed failure
    //    when the outer continuation fails.
    let mut g_cut = BTreeMap::new();
    g_cut.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("[ 'a' :: 'b' | 'a' 'c' ] 'd'", tok).unwrap()),
    );
    let (cut_res, _) = parse_grammar_spans(
        &g_cut,
        "top",
        "abX",
        GrammarOptions::default(),
        &mut budget,
        false,
    );
    let cut_err = cut_res.expect_err("cut failure expected");
    assert!(cut_err.committed, "cut inside ratchet alt must stay committed: {:?}", cut_err);
    assert_eq!(cut_err.offset, 2);
}

#[test]
fn lookbehind_streaming_and_max_lookbehind_bytes_cap() {
    let mut budget = 2_000_000;
    let tok = RegexFlags {
        ratchet: true,
        ascii: true,
        ..Default::default()
    };

    // Large prefix (~64 KiB) followed by a variable-length lookbehind `<?after 'pre' \d+ > '!'`.
    let mut g = BTreeMap::new();
    g.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("'a'+ 'pre123' <?after 'pre' \\d+> '!'", tok).unwrap()),
    );
    let mut input = "a".repeat(65_536);
    input.push_str("pre123!");

    // 1. With tight `max_lookbehind_bytes = Some(16)`, succeeds cleanly with minimal steps.
    let mut tight_budget = 200_000;
    let opts_ok = GrammarOptions::default().with_max_lookbehind_bytes(Some(16));
    let (res_ok, _) = parse_grammar_spans(&g, "top", &input, opts_ok, &mut tight_budget, false);
    assert!(
        res_ok.is_ok(),
        "lookbehind within 16-byte cap must succeed: {:?}",
        res_ok
    );

    // 2. With `max_lookbehind_bytes = Some(4)` (too small for "pre123" = 6 bytes),
    //    the lookbehind cleanly fails without scanning back across the 64 KiB prefix.
    let opts_small = GrammarOptions::default().with_max_lookbehind_bytes(Some(4));
    let (res_miss, _) = parse_grammar_spans(&g, "top", &input, opts_small, &mut budget, false);
    assert!(
        res_miss.is_err(),
        "lookbehind exceeding max_lookbehind_bytes cap must fail"
    );

    // 3. Literal lookbehind fast path also honors `max_lookbehind_bytes`.
    let mut g_lit = BTreeMap::new();
    g_lit.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("'abcdef' <?after 'abcdef'> '!'", tok).unwrap()),
    );
    let opts_lit_miss = GrammarOptions::default().with_max_lookbehind_bytes(Some(5));
    let (lit_miss, _) = parse_grammar_spans(&g_lit, "top", "abcdef!", opts_lit_miss, &mut budget, false);
    assert!(lit_miss.is_err());
    let opts_lit_ok = GrammarOptions::default().with_max_lookbehind_bytes(Some(6));
    let (lit_ok, _) = parse_grammar_spans(&g_lit, "top", "abcdef!", opts_lit_ok, &mut budget, false);
    assert!(lit_ok.is_ok());
}

#[test]
fn slice_context_start_offset_and_resync_partial_scanning() {
    let mut budget = 500_000;
    let tok = RegexFlags {
        ratchet: true,
        ascii: true,
        ..Default::default()
    };

    // 1. SliceContext preserves `^`, `^^`, `$`, `$$`, and `\b` on viewport subslices.
    let mut g_anchor = BTreeMap::new();
    g_anchor.insert("bos".to_string(), Arc::new(RegexProgram::compile("^ 'foo'", tok).unwrap()));
    g_anchor.insert("bol".to_string(), Arc::new(RegexProgram::compile("^^ 'foo'", tok).unwrap()));
    g_anchor.insert("wb".to_string(), Arc::new(RegexProgram::compile("\\b 'foo' \\b", tok).unwrap()));

    let mid_line_ctx = SliceContext::subslice(10, false, false, Some('x'), Some('y'));
    assert!(
        match_grammar_rule_at(&g_anchor, "bos", "foo", 0, mid_line_ctx, GrammarOptions::default(), &mut budget, true)
            .unwrap()
            .is_none(),
        "`^` must not match when at_doc_start is false"
    );
    assert!(
        match_grammar_rule_at(&g_anchor, "bol", "foo", 0, mid_line_ctx, GrammarOptions::default(), &mut budget, true)
            .unwrap()
            .is_none(),
        "`^^` must not match mid-line when prev_char is 'x'"
    );
    assert!(
        match_grammar_rule_at(&g_anchor, "wb", "foo", 0, mid_line_ctx, GrammarOptions::default(), &mut budget, true)
            .unwrap()
            .is_none(),
        "`\\b` must respect prev_char='x' and next_char='y' across slice boundary"
    );

    let line_start_ctx = SliceContext::subslice(10, false, false, Some('\n'), Some(' '));
    assert!(
        match_grammar_rule_at(&g_anchor, "bol", "foo", 0, line_start_ctx, GrammarOptions::default(), &mut budget, true)
            .unwrap()
            .is_some(),
        "`^^` must match when prev_char is '\\n'"
    );
    assert!(
        match_grammar_rule_at(&g_anchor, "wb", "foo", 0, line_start_ctx, GrammarOptions::default(), &mut budget, true)
            .unwrap()
            .is_some(),
        "`\\b` must match between '\\n' and ' '"
    );

    // 2. Resynchronizing scan preserves valid tokens around malformed/unclosed syntax.
    let mut g_lex = BTreeMap::new();
    g_lex.insert("kw".to_string(), Arc::new(RegexProgram::compile("[ 'let' | 'fn' ] >>", tok).unwrap()));
    g_lex.insert("str".to_string(), Arc::new(RegexProgram::compile("'\"' [ '\\\\' . | <-[\"\n]> ]* '\"'", tok).unwrap()));
    g_lex.insert("num".to_string(), Arc::new(RegexProgram::compile("<digit>+", tok).unwrap()));
    g_lex.insert("ident".to_string(), Arc::new(RegexProgram::compile("<alpha + [_]> <alnum + [_]>*", tok).unwrap()));
    g_lex.insert("ws".to_string(), Arc::new(RegexProgram::compile("<space>+", tok).unwrap()));
    g_lex.insert(
        "tok".to_string(),
        Arc::new(RegexProgram::compile("<kw> | <str> | <num> | <ident> | <ws>", tok).unwrap()),
    );

    // Live-editing input with an unclosed string on line 1 followed by valid line 2.
    let broken = "let x = \"unclosed\nfn ok 42";
    let scan = scan_grammar_spans(
        &g_lex,
        "tok",
        broken,
        0,
        broken.len(),
        SliceContext::full_document(),
        GrammarOptions::default(),
        &mut budget,
    )
    .expect("scan_grammar_spans must recover from malformed syntax");
    assert!(scan.truncated_by.is_none());
    assert_eq!(scan.end_offset, broken.len());
    // Must still have matched `let`, `x`, `fn`, `ok`, `42` even though `=` and `"` failed.
    let child_rules: alloc::vec::Vec<(&str, &str)> = scan
        .nodes
        .iter()
        .filter_map(|n| n.children.first())
        .map(|c| (c.rule.as_str(), &broken[c.start..c.end]))
        .collect();
    assert!(child_rules.contains(&("kw", "let")));
    assert!(child_rules.contains(&("ident", "x")));
    assert!(child_rules.contains(&("kw", "fn")));
    assert!(child_rules.contains(&("ident", "ok")));
    assert!(child_rules.contains(&("num", "42")));
    assert!(!scan.skipped.is_empty(), "unmatched '=' and '\"' must be recorded in skipped");

    // 3. Budget exhaustion mid-scan preserves already-matched spans and sets `truncated_by`.
    let mut tiny_budget = 60;
    let partial = scan_grammar_spans_prechecked(
        &g_lex,
        "tok",
        broken,
        0,
        broken.len(),
        SliceContext::full_document(),
        GrammarOptions::default(),
        &mut tiny_budget,
    )
    .expect("budget truncation returns partial spans instead of dropping them");
    assert!(
        matches!(partial.truncated_by, Some(RegexRuntimeError::StepBudgetExceeded)),
        "expected StepBudgetExceeded truncation, got {:?}",
        partial.truncated_by
    );
    assert!(
        !partial.nodes.is_empty(),
        "already-matched spans before budget exhaustion must be preserved"
    );
}

#[test]
fn flat_highlight_span_sink_and_non_overlapping_flattening() {
    let mut budget = 500_000;
    let tok = RegexFlags {
        ratchet: true,
        ascii: true,
        ..Default::default()
    };

    // Grammar with nested escape & interpolation tokens inside a string literal.
    let mut g = BTreeMap::new();
    g.insert("esc".to_string(), Arc::new(RegexProgram::compile("'\\\\' .", tok).unwrap()));
    g.insert("ident".to_string(), Arc::new(RegexProgram::compile("<alpha + [_]> <alnum + [_]>*", tok).unwrap()));
    g.insert("interp".to_string(), Arc::new(RegexProgram::compile("'${' <ident> '}'", tok).unwrap()));
    g.insert(
        "str".to_string(),
        Arc::new(RegexProgram::compile("'\"' [ <esc> | <interp> | <-[\"\\\\]> ]*? '\"'", tok).unwrap()),
    );
    g.insert("ws".to_string(), Arc::new(RegexProgram::compile("<space>+", tok).unwrap()));
    g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<str> | <ident> | <ws>", tok).unwrap()));

    let mut rule_ids = BTreeMap::new();
    rule_ids.insert("tok".to_string(), RuleId(0));
    rule_ids.insert("str".to_string(), RuleId(1));
    rule_ids.insert("esc".to_string(), RuleId(2));
    rule_ids.insert("interp".to_string(), RuleId(3));
    rule_ids.insert("ident".to_string(), RuleId(4));
    rule_ids.insert("ws".to_string(), RuleId(5));

    let src = "x \"a\\n${var}z\"";
    let res = scan_grammar_highlights_prechecked(
        &g,
        &rule_ids,
        "tok",
        src,
        0,
        src.len(),
        SliceContext::full_document(),
        GrammarOptions::default(),
        &mut budget,
    )
    .expect("flat highlight scan must succeed");
    assert!(res.skipped.is_empty());
    assert!(res.truncated_by.is_none());

    // Map rules to Helix-style scope IDs (0 = transparent container `tok` / `ws`).
    let flat = flatten_non_overlapping(&res.spans, |rid| match rid.0 {
        1 => Some(10), // string
        2 => Some(20), // constant.character.escape
        3 => Some(30), // punctuation.special (interpolation delimiters)
        4 => Some(40), // variable
        _ => None,     // transparent (`tok`, `ws`)
    });

    // Verify strictly sorted, non-overlapping intervals with exact nested splitting.
    for pair in flat.windows(2) {
        assert!(
            pair[0].1.end <= pair[1].1.start,
            "flattened spans must be strictly non-overlapping: {:?}",
            flat
        );
    }
    let rendered: alloc::vec::Vec<(u32, &str)> = flat
        .iter()
        .map(|(sc, r)| (*sc, &src[r.clone()]))
        .collect();
    assert_eq!(
        rendered,
        alloc::vec![
            (40, "x"),
            (10, "\"a"),
            (20, "\\n"),
            (30, "${"),
            (40, "var"),
            (30, "}"),
            (10, "z\""),
        ]
    );
}

#[test]
fn compiled_grammar_first_set_pruning_proto_dispatch_and_ltm_parity() {
    let tok = RegexFlags {
        ratchet: true,
        ascii: true,
        ..Default::default()
    };

    let mut g = BTreeMap::new();
    g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", tok).unwrap()));
    g.insert(
        "tok:sym<comment>".to_string(),
        Arc::new(RegexProgram::compile("'//' \\N*", tok).unwrap()),
    );
    g.insert(
        "tok:sym<block>".to_string(),
        Arc::new(RegexProgram::compile("'/*' .*? '*/'", tok).unwrap()),
    );
    g.insert(
        "tok:sym<str>".to_string(),
        Arc::new(RegexProgram::compile("'\"' [ '\\\\' . | <-[\"]> ]*? '\"'", tok).unwrap()),
    );
    g.insert(
        "tok:sym<hex>".to_string(),
        Arc::new(RegexProgram::compile("'0x' <xdigit>+", tok).unwrap()),
    );
    g.insert(
        "tok:sym<num>".to_string(),
        Arc::new(RegexProgram::compile("<digit>+", tok).unwrap()),
    );
    g.insert(
        "tok:sym<fn>".to_string(),
        Arc::new(RegexProgram::compile_with_sym("<sym> >>", tok, Some("fn")).unwrap()),
    );
    g.insert(
        "tok:sym<for>".to_string(),
        Arc::new(RegexProgram::compile_with_sym("<sym> >>", tok, Some("for")).unwrap()),
    );
    g.insert(
        "tok:sym<ident>".to_string(),
        Arc::new(RegexProgram::compile("<alpha + [_]> <alnum + [_]>*", tok).unwrap()),
    );
    g.insert(
        "tok:sym<ws>".to_string(),
        Arc::new(RegexProgram::compile("<space>+", tok).unwrap()),
    );

    let cg = CompiledGrammar::compile(g.clone()).expect("CompiledGrammar::compile must succeed");
    let tok_id = cg.rule_id("tok").unwrap();
    assert_eq!(cg.proto_candidates(tok_id).len(), 9);

    // Verify FirstSet accurately includes `\n` for `.` and prunes disjoint tokens.
    let block_id = cg.rule_id("tok:sym<block>").unwrap();
    let block_fs = cg.first_set(block_id).unwrap();
    assert!(block_fs.may_match_at("/*", 0));
    assert!(!block_fs.may_match_at("fn", 0));

    let src = "fn foo 0xFF 42 \"hi\\n\" /* a\nb */ // end\nfor foo2";

    // Compare step counts: CompiledGrammar pruning uses strictly fewer steps than uncompiled scan.
    let mut rule_ids = BTreeMap::new();
    for (idx, k) in g.keys().enumerate() {
        rule_ids.insert(k.clone(), RuleId(idx as u32));
    }
    let mut uncompiled_budget = 500_000usize;
    let uncompiled = scan_grammar_highlights_prechecked(
        &g,
        &rule_ids,
        "tok",
        src,
        0,
        src.len(),
        SliceContext::full_document(),
        GrammarOptions::default(),
        &mut uncompiled_budget,
    )
    .unwrap();
    let uncompiled_steps = 500_000 - uncompiled_budget;

    let mut compiled_budget = 500_000usize;
    let compiled = cg
        .scan_highlights(
            tok_id,
            src,
            0,
            src.len(),
            SliceContext::full_document(),
            GrammarOptions::default(),
            &mut compiled_budget,
        )
        .unwrap();
    let compiled_steps = 500_000 - compiled_budget;

    assert!(
        compiled_steps < uncompiled_steps,
        "CompiledGrammar FirstSet pruning must reduce steps ({} vs {})",
        compiled_steps,
        uncompiled_steps
    );

    // Exact LTM tie-breaking parity: `fn` wins over `ident`, `0xFF` wins over `num`,
    // `foo2` matches `ident` (not `for`), and flattened spans match identically.
    let map_scope = |rid: RuleId| -> Option<u32> {
        match cg.rule_name(rid)? {
            "tok:sym<comment>" | "tok:sym<block>" => Some(1),
            "tok:sym<str>" => Some(2),
            "tok:sym<hex>" | "tok:sym<num>" => Some(3),
            "tok:sym<fn>" | "tok:sym<for>" => Some(4),
            "tok:sym<ident>" => Some(5),
            _ => None,
        }
    };
    let flat_compiled = flatten_non_overlapping(&compiled.spans, map_scope);
    let flat_uncompiled = flatten_non_overlapping(&uncompiled.spans, map_scope);
    assert_eq!(flat_compiled, flat_uncompiled);

    let tokens: alloc::vec::Vec<(u32, &str)> = flat_compiled
        .iter()
        .map(|(sc, r)| (*sc, &src[r.clone()]))
        .collect();
    assert_eq!(
        tokens,
        alloc::vec![
            (4, "fn"),
            (5, "foo"),
            (3, "0xFF"),
            (3, "42"),
            (2, "\"hi\\n\""),
            (1, "/* a\nb */"),
            (1, "// end"),
            (4, "for"),
            (5, "foo2"),
        ]
    );
}

#[test]
fn incremental_highlighter_multiline_nested_comments_heredocs_and_early_convergence() {
    let tok = RegexFlags {
        ratchet: true,
        ascii: true,
        ..Default::default()
    };

    // Language grammar with:
    // - ground mode (keywords, numbers, idents, nested block comment open `/*`, heredoc open `q:to/TAG/`)
    // - in_comment mode (nested `/*` Push, `*/` Pop, comment text)
    // - in_heredoc mode (parameterized closing tag `$0` Pop, heredoc body)
    let mut g = BTreeMap::new();
    g.insert("kw".to_string(), Arc::new(RegexProgram::compile("[ 'let' | 'fn' ] >>", tok).unwrap()));
    g.insert("num".to_string(), Arc::new(RegexProgram::compile("<digit>+", tok).unwrap()));
    g.insert("ident".to_string(), Arc::new(RegexProgram::compile("<alpha + [_]> <alnum + [_]>*", tok).unwrap()));
    g.insert("ws".to_string(), Arc::new(RegexProgram::compile("<space>+", tok).unwrap()));
    g.insert("comment_open".to_string(), Arc::new(RegexProgram::compile("'/*'", tok).unwrap()));
    g.insert("comment_close".to_string(), Arc::new(RegexProgram::compile("'*/'", tok).unwrap()));
    g.insert(
        "comment_body".to_string(),
        Arc::new(RegexProgram::compile("[ <!before '/*' | '*/'> \\N ]+", tok).unwrap()),
    );
    g.insert(
        "heredoc_open".to_string(),
        Arc::new(RegexProgram::compile("'q:to/' <alpha + [_]> <alnum + [_]>* '/'", tok).unwrap()),
    );
    g.insert(
        "heredoc_close".to_string(),
        Arc::new(RegexProgram::compile_with_params("^^ <hspace>* $delim $$", tok, &["delim"]).unwrap()),
    );
    g.insert(
        "heredoc_body".to_string(),
        Arc::new(RegexProgram::compile("\\N+", tok).unwrap()),
    );
    g.insert(
        "ground".to_string(),
        Arc::new(
            RegexProgram::compile(
                "<comment_open> | <heredoc_open> | <kw> | <num> | <ident> | <ws>",
                tok,
            )
            .unwrap(),
        ),
    );
    g.insert(
        "in_comment".to_string(),
        Arc::new(
            RegexProgram::compile("<comment_open> | <comment_close> | <comment_body>", tok)
                .unwrap(),
        ),
    );
    g.insert(
        "in_heredoc".to_string(),
        Arc::new(
            RegexProgram::compile_with_params("<heredoc_close($delim)> || <heredoc_body>", tok, &["delim"])
                .unwrap(),
        ),
    );

    let cg = Arc::new(CompiledGrammar::compile(g).expect("compile incremental grammar"));
    let ground_id = cg.rule_id("ground").unwrap();
    let in_comment_id = cg.rule_id("in_comment").unwrap();
    let in_heredoc_id = cg.rule_id("in_heredoc").unwrap();
    let comment_open_id = cg.rule_id("comment_open").unwrap();
    let comment_close_id = cg.rule_id("comment_close").unwrap();
    let heredoc_open_id = cg.rule_id("heredoc_open").unwrap();
    let heredoc_close_id = cg.rule_id("heredoc_close").unwrap();

    let mut hl = IncrementalHighlighter::new(Arc::clone(&cg), ground_id, GrammarOptions::default())
        .with_transition(
            comment_open_id,
            TransitionTarget::Push {
                target_rule: in_comment_id,
                params: alloc::vec![],
            },
        )
        .with_transition(comment_close_id, TransitionTarget::Pop)
        .with_transition(
            heredoc_open_id,
            TransitionTarget::PushCaptureParam {
                target_rule: in_heredoc_id,
                strip_prefix_bytes: 5, // "q:to/"
                strip_suffix_bytes: 1, // "/"
            },
        )
        .with_transition(heredoc_close_id, TransitionTarget::Pop);

    let mut lines: alloc::vec::Vec<String> = alloc::vec![
        "let a = 1".to_string(),
        "/* outer".to_string(),
        "  /* inner */".to_string(),
        "  still comment".to_string(),
        "*/ let b = 2".to_string(),
        "let h = q:to/END/".to_string(),
        "  let not_a_keyword 999".to_string(),
        "  END".to_string(),
        "fn after 42".to_string(),
    ];

    let mut budget = 1_000_000;
    let initial = hl
        .highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i].as_str(), &mut budget)
        .unwrap();
    assert_eq!(initial.lines.len(), lines.len());
    // Line 1 enters comment -> exit is in_comment (stack depth 1).
    assert_eq!(initial.lines[1].exit_state.rule, in_comment_id);
    assert_eq!(initial.lines[1].exit_state.stack.len(), 1);
    // Line 2 opens & closes nested inner comment -> still in_comment (stack depth 1).
    assert_eq!(initial.lines[2].exit_state.rule, in_comment_id);
    assert_eq!(initial.lines[2].exit_state.stack.len(), 1);
    // Line 4 closes outer comment and lexes `let b = 2` in ground mode.
    assert_eq!(initial.lines[4].exit_state.rule, ground_id);
    assert!(initial.lines[4].exit_state.stack.is_empty());
    // Line 5 enters parameterized heredoc with `$0 = "END"`.
    assert_eq!(initial.lines[5].exit_state.rule, in_heredoc_id);
    assert_eq!(initial.lines[5].exit_state.params, alloc::vec!["END".to_string()]);
    // Line 6 stays in heredoc (body, not keywords).
    assert_eq!(initial.lines[6].exit_state.rule, in_heredoc_id);
    // Line 7 matches `  END` via `$0` and pops back to ground.
    assert_eq!(initial.lines[7].exit_state.rule, ground_id);
    // Line 8 lexes `fn after 42` in ground mode.
    assert_eq!(initial.lines[8].entry_state.rule, ground_id);
    let line8_rules: alloc::vec::Vec<&str> = initial.lines[8]
        .spans
        .iter()
        .filter_map(|sp| cg.rule_name(sp.rule_id))
        .filter(|&n| n != "ground" && n != "ws")
        .collect();
    assert_eq!(line8_rules, alloc::vec!["kw", "ident", "num"]);

    // Now test O(1) early convergence on a 1,000-line file after editing line 500.
    for i in 0..1_000 {
        lines.push(format!("let v_{} = {}", i, i));
    }
    let total = lines.len();
    let _ = hl
        .highlight_viewport(total, 0, total, |i| lines[i].as_str(), &mut budget)
        .unwrap();

    // Edit a single line in the middle without changing its exit state.
    lines[500] = "let edited = 777".to_string();
    hl.apply_line_edit(500, 1, 1);
    let patch = hl
        .update_from_edit(total, 500, total, |i| lines[i].as_str(), &mut budget)
        .unwrap();
    assert_eq!(
        patch.lines_lexed, 1,
        "single-line ground edit must converge immediately after 1 line"
    );
    assert!(patch.converged_early);
    assert_eq!(patch.lines.len(), 1);
    assert_eq!(patch.lines[0].line_index, 500);
}

#[test]
fn pathological_budget_fixes_unicode_fold_lookbehind_and_proto_params() {
    use alloc::vec;

    // 1. Streaming zero-alloc `<?eq($a, $b)>` under Unicode `:i` charges step_budget and allocates 0 bytes.
    let ci = RegexFlags {
        ignore_case: true,
        ratchet: true,
        ..Default::default()
    };
    let mut g1 = BTreeMap::new();
    let big_lig = "\u{FB03}".repeat(2_000); // 2000 × 'ﬃ' -> folds to 6000 ASCII chars ("ffi" * 2000)
    let big_ascii = "FFI".repeat(2_000);
    g1.insert(
        "check".to_string(),
        Arc::new(
            RegexProgram::compile_with_params("<?eq($a, $b)> 'ok'", ci, &["a", "b"]).unwrap(),
        ),
    );
    g1.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(&format!("<check('{}', '{}')>", big_lig, big_ascii), ci).unwrap(),
        ),
    );
    let cg1 = CompiledGrammar::compile(g1).expect("compile Unicode ParamEq grammar");

    // Tight step budget must trip StepBudgetExceeded (cannot compare 6000 folded chars for 1 tick).
    let mut tiny_steps = 40usize;
    let err_steps = cg1
        .parse_spans(
            "top",
            "OK",
            GrammarOptions {
                max_steps: 40,
                ..Default::default()
            },
            &mut tiny_steps,
        )
        .expect_err("huge Unicode :i <?eq> must respect step budget");
    assert_eq!(err_steps.kind, ParseErrorKind::StepBudget);

    // Sufficient steps + tight alloc budget succeeds (allocates only the initial param frame, 0 bytes inside <?eq>).
    let mut ok_steps = 50_000usize;
    let ok = cg1
        .parse_spans(
            "top",
            "OK",
            GrammarOptions {
                max_alloc_bytes: big_lig.len() + big_ascii.len() + 4_096,
                ..Default::default()
            },
            &mut ok_steps,
        )
        .expect("Unicode :i <?eq> with streaming fold must succeed");
    assert_eq!(ok.end, 2);

    // 2. Streaming zero-alloc `match_literal` under Unicode `:i` on huge `$0` backreference + scalar-boundary safety.
    let rx_ci = RegexProgram::compile(
        "(<-[:]>+) ':' $0",
        RegexFlags {
            ignore_case: true,
            ratchet: true,
            ..Default::default()
        },
    )
    .unwrap();
    let big_input = format!("{}:{}", "\u{FB03}".repeat(1_000), "FFI".repeat(1_000));
    let mut b_lit = 100_000usize;
    // Output `RegexMatch` needs `text` (6001 B) + `pos[0]` (3000 B) + 24 B = 9025 B;
    // streaming `match_literal` adds 0 heap bytes, so 10 KB budget easily succeeds.
    let m = rx_ci
        .find_first_bounded(&big_input, &mut b_lit, 10_240)
        .expect("streaming :i backref must succeed within tight alloc budget")
        .expect("should match ligature-to-ASCII backref");
    assert_eq!(m.end, big_input.len());

    let mut b_tiny = 20usize;
    let err_lit = rx_ci.find_first_bounded(&big_input, &mut b_tiny, 1024 * 1024);
    assert!(matches!(err_lit, Err(RegexRuntimeError::StepBudgetExceeded)));

    // Scalar boundary soundness: `'s'` must NOT match half of `'ß'`, `'ff'` must NOT match prefix of `'ﬃ'`.
    let rx_half = RegexProgram::compile("'s'", RegexFlags { ignore_case: true, ..Default::default() }).unwrap();
    let mut b_h = 10_000;
    assert!(rx_half.find_first("\u{00DF}", &mut b_h).unwrap().is_none());
    let rx_half2 = RegexProgram::compile("'ff'", RegexFlags { ignore_case: true, ..Default::default() }).unwrap();
    assert!(rx_half2.find_first("\u{FB03}", &mut b_h).unwrap().is_none());
    let rx_full = RegexProgram::compile("'ffi'", RegexFlags { ignore_case: true, ..Default::default() }).unwrap();
    assert_eq!(
        rx_full.find_first("\u{FB03}", &mut b_h).unwrap().map(|x| x.end),
        Some("\u{FB03}".len())
    );

    // 3. Lookbehind with `$0` after many preceding captures copies only `max_backref + 1` once before loop.
    let rx_lb = RegexProgram::compile("('a')*: <?after $0>", RegexFlags::default()).unwrap();
    let many_a = "a".repeat(300);
    let mut b_lb = 50_000;
    // With 300 captures in pos_trail (~7.2 KB), per-iteration cloning would cost 300 * 4.8 KB = 1.4 MB;
    // hoisted single copy of `needed_pos = 1` (16 bytes) fits easily inside 16 KB.
    let m_lb = rx_lb
        .find_first_bounded(&many_a, &mut b_lb, 16_384)
        .expect("hoisted lookbehind backref must fit within 16 KB alloc budget")
        .expect("should match");
    assert_eq!(m_lb.end, 300);

    // 4. `ProtoDispatch` forwarding 16 large params (16 KB) across 40 `:sym` variants uses O(1) Arc::clone.
    let tok = RegexFlags {
        ratchet: true,
        ascii: true,
        ..Default::default()
    };
    let pnames: alloc::vec::Vec<String> = (0..16).map(|i| format!("p{}", i)).collect();
    let p_refs: alloc::vec::Vec<&str> = pnames.iter().map(String::as_str).collect();
    let mut g_proto = BTreeMap::new();
    g_proto.insert(
        "p".to_string(),
        Arc::new(RegexProgram::compile_with_params("<*>", tok, &p_refs).unwrap()),
    );
    for i in 0..40 {
        let vname = format!("p:sym<v{}>", i);
        let body = if i == 39 {
            "<?eq($p0, $p15)> 'hit'"
        } else {
            "<!eq($p0, $p15)> 'hit'"
        };
        g_proto.insert(
            vname,
            Arc::new(
                RegexProgram::compile_full(body, tok, Some(&format!("v{}", i)), &pnames).unwrap(),
            ),
        );
    }
    let cg_proto = CompiledGrammar::compile(g_proto).expect("compile 40-variant proto grammar");
    let big_params: alloc::vec::Vec<String> = vec!["X".repeat(1_024); 16]; // 16 KB frame
    let p_id = cg_proto.rule_id("p").unwrap();
    let mut spans = alloc::vec::Vec::new();
    let mut b_p = 200_000;
    // 40 variants * 16 KB = 640 KB if cloned per variant; with Arc<[String]> forwarding, 8 KB alloc budget suffices.
    let hit = cg_proto
        .match_rule_highlights_at(
            p_id,
            &big_params,
            "hit",
            0,
            SliceContext::full_document(),
            GrammarOptions {
                max_alloc_bytes: 8_192,
                ..Default::default()
            },
            &mut b_p,
            &mut spans,
        )
        .expect("Arc<[String]> ProtoDispatch forwarding must not clone param strings per variant");
    assert_eq!(hit, Some(3));

    // Constructing a brand-new param frame exceeding `max_alloc_bytes` must fail with OutputLimitExceeded.
    let mut g_alloc = BTreeMap::new();
    g_alloc.insert(
        "callee".to_string(),
        Arc::new(RegexProgram::compile_with_params("$a", tok, &["a"]).unwrap()),
    );
    g_alloc.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(&format!("<callee('{}')>", "Z".repeat(4_096)), tok).unwrap(),
        ),
    );
    let cg_alloc = CompiledGrammar::compile(g_alloc).expect("compile alloc-check grammar");
    let mut b_a = 100_000;
    let err_alloc = cg_alloc
        .parse_spans(
            "top",
            &"Z".repeat(4_096),
            GrammarOptions {
                max_alloc_bytes: 512,
                ..Default::default()
            },
            &mut b_a,
        )
        .expect_err("oversized new param frame must fail with OutputLimit");
    assert_eq!(err_alloc.kind, ParseErrorKind::OutputLimit);
}

#[test]
fn raku_s05_static_positional_capture_slots_and_nqp_backref_semantics() {
    let mut b = 100_000usize;
    let d = RegexFlags::default();

    // 1. Optional skipped capture keeps static slot index (`None`, never shifts $1 into $0)
    //    and stays distinct from a matched empty capture (`Some("")`).
    let rx_opt_fail = RegexProgram::compile("('a')? ('b') $0", d).unwrap();
    assert!(rx_opt_fail.find_first("bb", &mut b).unwrap().is_none());
    let rx_opt_ok = RegexProgram::compile("('a')? ('b') $1", d).unwrap();
    let m_opt = rx_opt_ok.find_first("bb", &mut b).unwrap().unwrap();
    assert_eq!(m_opt.text, "bb");
    assert_eq!(m_opt.pos, alloc::vec![None, Some("b".to_string())]);
    let rx_empty_vs_nil = RegexProgram::compile("('a'*) ('b')", d).unwrap();
    let m_emp = rx_empty_vs_nil.find_first("b", &mut b).unwrap().unwrap();
    assert_eq!(
        m_emp.pos,
        alloc::vec![Some("".to_string()), Some("b".to_string())]
    );
    let rx_opt_repl = RegexProgram::compile("('a')? ('b')", d).unwrap();
    assert_eq!(
        rx_opt_repl.replace_all("b", "[$0|$1]", &mut b).unwrap(),
        "[|b]"
    );
    // Trailing unset optional slot is trimmed from `pos` (`visible_len`).
    let rx_trail = RegexProgram::compile("(<digit>) ('y')?", d).unwrap();
    let m_trail = rx_trail.find_first("1", &mut b).unwrap().unwrap();
    assert_eq!(m_trail.pos, alloc::vec![Some("1".to_string())]);

    // 2. Alternation (`|` and `||`) resets branch numbering and resumes at max branch width.
    let rx_alt_b2 = RegexProgram::compile("[ ('a') ('b') | ('c') ] ('d') $0 $2", d).unwrap();
    let m_b2 = rx_alt_b2.find_first("cdcd", &mut b).unwrap().unwrap();
    assert_eq!(m_b2.text, "cdcd");
    assert_eq!(
        m_b2.pos,
        alloc::vec![Some("c".to_string()), None, Some("d".to_string())]
    );
    let rx_alt_b2_unset = RegexProgram::compile("[ ('a') ('b') | ('c') ] ('d') $1", d).unwrap();
    assert!(rx_alt_b2_unset.find_first("cdd", &mut b).unwrap().is_none());
    let rx_alt_b1 = RegexProgram::compile("[ ('a') ('b') | ('c') ] ('d') $0 $1 $2", d).unwrap();
    let m_b1 = rx_alt_b1.find_first("abdabd", &mut b).unwrap().unwrap();
    assert_eq!(m_b1.text, "abdabd");
    assert_eq!(
        m_b1.pos,
        alloc::vec![
            Some("a".to_string()),
            Some("b".to_string()),
            Some("d".to_string())
        ]
    );
    let rx_ord = RegexProgram::compile("[ ('a') || ('b') ] $0", d).unwrap();
    assert_eq!(
        rx_ord.find_first("bb", &mut b).unwrap().map(|m| m.text),
        Some("bb".to_string())
    );

    // 3. Conjunctions (`&` / `&&`) number monotonically left-to-right (no branch reset).
    let rx_conj = RegexProgram::compile("[ (<alpha>+) & (<[a..z]>+) ] '-' $0 '-' $1", d).unwrap();
    let m_conj = rx_conj.find_first("hi-hi-hi", &mut b).unwrap().unwrap();
    assert_eq!(m_conj.text, "hi-hi-hi");
    assert_eq!(
        m_conj.pos,
        alloc::vec![Some("hi".to_string()), Some("hi".to_string())]
    );

    // 4. Nested `(...)` opens a fresh hierarchical capture scope (Raku S05).
    let rx_nested = RegexProgram::compile("( ('a') 'b' ) ('c') $0 $1", d).unwrap();
    let m_nested = rx_nested.find_first("abcabc", &mut b).unwrap().unwrap();
    assert_eq!(m_nested.text, "abcabc");
    assert_eq!(
        m_nested.pos,
        alloc::vec![Some("ab".to_string()), Some("c".to_string())]
    );
    let rx_inner_br = RegexProgram::compile("( ('a') $0 )", d).unwrap();
    let m_inner = rx_inner_br.find_first("aa", &mut b).unwrap().unwrap();
    assert_eq!(m_inner.text, "aa");
    assert_eq!(m_inner.pos, alloc::vec![Some("aa".to_string())]);
    // Outer `$0` is not visible inside a nested capture scope (S05-capture/dot.t).
    assert!(RegexProgram::compile("('a') ( $0 )", d).is_err());

    // 5. Exact NQP `BACKREF` contiguous-run coalescing on quantified captures.
    // S05-capture/dot.t line 55: `'aaaaa' ~~ /(\w)+ $0/` matches `'aaaa'` with `$0 = 'aa'`.
    let rx_contig = RegexProgram::compile("(\\w)+ $0", d).unwrap();
    let m_contig = rx_contig.find_first("aaaaa", &mut b).unwrap().unwrap();
    assert_eq!(m_contig.text, "aaaa");
    assert_eq!(m_contig.pos, alloc::vec![Some("aa".to_string())]);

    let rx_alt_quant = RegexProgram::compile("('a' | 'b')+ $0", d).unwrap();
    let m_aq = rx_alt_quant.find_first("abab", &mut b).unwrap().unwrap();
    assert_eq!(m_aq.text, "abab");
    assert_eq!(m_aq.pos, alloc::vec![Some("ab".to_string())]);

    // Non-contiguous repeated capture stops at the last contiguous run.
    let rx_noncontig = RegexProgram::compile("[ (<alpha>) ',' ]+ $0", d).unwrap();
    let m_nc = rx_noncontig.find_first("a,b,b", &mut b).unwrap().unwrap();
    assert_eq!(m_nc.text, "a,b,b");
    assert_eq!(m_nc.pos, alloc::vec![Some("b".to_string())]);

    // 0-iteration `*` leaves slot unset so `$0` fails cleanly (exact NQP BACKREF).
    let rx_zero_star = RegexProgram::compile("('a')* $0", d).unwrap();
    assert!(rx_zero_star.find_first("b", &mut b).unwrap().is_none());
}

#[test]
fn full_unicode_casefolding_and_literal_first_set_soundness() {
    let ic = RegexFlags {
        ignore_case: true,
        ..RegexFlags::default()
    };
    let mut b = 500_000usize;

    // Previously omitted CaseFolding.txt C+F mappings (1-to-1, 1-to-2, 1-to-3, Cherokee).
    let pairs: &[(&str, &str)] = &[
        ("\u{0345}", "\u{03B9}"),         // combining Greek ypogegrammeni -> ι
        ("\u{017F}", "S"),                // Latin long s -> s/S
        ("\u{00B5}", "\u{039C}"),         // micro sign -> μ/Μ
        ("\u{212A}", "k"),                // Kelvin sign -> k
        ("\u{1E96}", "H\u{0331}"),        // ẖ -> h + combining macron below
        ("\u{1F82}", "\u{1F02}\u{0399}"), // Greek extended 1-to-2 + uppercase iota
        ("\u{1FB7}", "\u{0391}\u{0342}\u{0399}"), // Greek extended 1-to-3
        ("\u{13A0}", "\u{AB70}"),         // Cherokee uppercase <-> lowercase
        ("\u{13F5}", "\u{13FD}"),         // Cherokee 13F8..=13FD -> cp - 8
        ("\u{1C80}", "\u{0412}"),         // Cyrillic rounded ve -> в/В
        ("\u{FB01}", "FI"),               // ﬁ -> fi/FI
        ("\u{FB04}", "FFL"),              // ﬄ -> ffl/FFL
        ("\u{FB13}", "\u{0544}\u{0546}"), // Armenian ligature mn
        ("\u{0130}", "I\u{0307}"),        // Turkish dotted I
    ];
    for &(pat, hay) in pairs {
        let rx = RegexProgram::compile(&format!("'{}'", pat), ic).unwrap();
        let m = rx
            .find_first(hay, &mut b)
            .unwrap()
            .unwrap_or_else(|| panic!("expected :i literal '{}' to match '{}'", pat, hay));
        assert_eq!(m.text, hay);

        let rx_rev = RegexProgram::compile(&format!("'{}'", hay), ic).unwrap();
        let m_rev = rx_rev
            .find_first(pat, &mut b)
            .unwrap()
            .unwrap_or_else(|| panic!("expected :i literal '{}' to match '{}'", hay, pat));
        assert_eq!(m_rev.text, pat);
    }

    // Character classes and ranges honor full 1-to-1 CaseFolding.txt C+F.
    let rx_cls = RegexProgram::compile("<[\u{017F}\u{00B5}\u{13A0}]>", ic).unwrap();
    assert_eq!(rx_cls.find_first("S", &mut b).unwrap().map(|m| m.text), Some("S".to_string()));
    assert_eq!(rx_cls.find_first("\u{039C}", &mut b).unwrap().map(|m| m.text), Some("\u{039C}".to_string()));
    assert_eq!(rx_cls.find_first("\u{AB70}", &mut b).unwrap().map(|m| m.text), Some("\u{AB70}".to_string()));
    let rx_rng = RegexProgram::compile("<[a..z]>", ic).unwrap();
    assert_eq!(rx_rng.find_first("\u{017F}", &mut b).unwrap().map(|m| m.text), Some("\u{017F}".to_string()));
    assert_eq!(rx_rng.find_first("\u{212A}", &mut b).unwrap().map(|m| m.text), Some("\u{212A}".to_string()));

    // CompiledGrammar AltLongest & ProtoDispatch must not falsely prune non-ASCII
    // `:i` literals whose folded lead scalar is ASCII (`ﬁ` -> `fi`, `ß` -> `ss`, etc.).
    let mut g = BTreeMap::new();
    g.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(
                "'\u{FB01}' | '\u{00DF}' | '\u{017F}' | '\u{212A}' | '\u{1E96}' | '\u{FB04}' | 'zzz'",
                ic,
            )
            .unwrap(),
        ),
    );
    g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", ic).unwrap()));
    g.insert(
        "tok:sym<\u{FB01}>".to_string(),
        Arc::new(RegexProgram::compile_with_sym("<sym>", ic, Some("\u{FB01}")).unwrap()),
    );
    g.insert(
        "tok:sym<zzz>".to_string(),
        Arc::new(RegexProgram::compile_with_sym("<sym>", ic, Some("zzz")).unwrap()),
    );
    let cg = CompiledGrammar::compile(g).expect("compile :i FirstSet grammar");
    for hay in ["fi", "FI", "ss", "SS", "s", "S", "k", "K", "h\u{0331}", "H\u{0331}", "ffl", "FFL"] {
        let mut step_b = 50_000usize;
        let span = cg
            .parse_spans("top", hay, GrammarOptions::default(), &mut step_b)
            .unwrap_or_else(|e| panic!("CompiledGrammar pruned :i match for '{}': {:?}", hay, e));
        assert_eq!((span.start, span.end), (0, hay.len()));
    }
    for hay in ["fi", "FI", "\u{FB01}"] {
        let mut step_b = 50_000usize;
        let span = cg
            .parse_spans("tok", hay, GrammarOptions::default(), &mut step_b)
            .unwrap_or_else(|e| panic!("ProtoDispatch pruned :i match for '{}': {:?}", hay, e));
        assert_eq!((span.start, span.end), (0, hay.len()));
    }

    // Exhaustive soundness check across all 1,112,064 Unicode scalars:
    // if a scalar's folded prefix starts with an ASCII letter/byte `f0`, a compiled
    // `:i` literal rule for that scalar must accept both lowercase and uppercase `f0`
    // in its `FirstSet` (zero false pruning).
    for cp in 0u32..=0x10FFFF {
        let Some(ch) = char::from_u32(cp) else {
            continue;
        };
        if ch.is_ascii() {
            continue;
        }
        let mut fc = super::unicode::FoldedChars::of(ch);
        if let Some(f0) = fc.next_char() {
            if f0.is_ascii() {
                let mut map = BTreeMap::new();
                let mut lit = String::new();
                lit.push('\'');
                lit.push(ch);
                lit.push('\'');
                map.insert("r".to_string(), Arc::new(RegexProgram::compile(&lit, ic).unwrap()));
                let compiled = CompiledGrammar::compile(map).unwrap();
                let fs = compiled
                    .first_set(compiled.rule_id("r").unwrap())
                    .expect("first_set for rule r");
                let lo = f0.to_ascii_lowercase();
                let hi = f0.to_ascii_uppercase();
                assert!(
                    fs.may_match_at(&lo.to_string(), 0),
                    "FirstSet falsely pruned U+{:04X} against '{}'",
                    cp,
                    lo
                );
                assert!(
                    fs.may_match_at(&hi.to_string(), 0),
                    "FirstSet falsely pruned U+{:04X} against '{}'",
                    cp,
                    hi
                );
            }
        }
    }
}

#[test]
fn raku_s05_grapheme_atomic_and_nfc_canonical_regex_parity() {
    let u = RegexFlags::default();
    let ic = RegexFlags {
        ignore_case: true,
        ..Default::default()
    };
    let ascii = RegexFlags {
        ascii: true,
        ..Default::default()
    };
    let mut b = 500_000usize;

    // 1. `.` (`AnyChar`) and `\N` (`NotNewline`) are grapheme-atomic in Unicode mode
    //    and scalar-oriented under `:a`.
    let dot = RegexProgram::compile(".", u).unwrap();
    let dot_a = RegexProgram::compile(".", ascii).unwrap();
    assert_eq!(dot.find_all("e\u{0301}x", &mut b).unwrap().len(), 2);
    assert_eq!(dot.find_first("e\u{0301}x", &mut b).unwrap().unwrap().text, "e\u{0301}");
    assert_eq!(dot.find_first("👨‍👩‍👧‍👦z", &mut b).unwrap().unwrap().text, "👨‍👩‍👧‍👦");
    assert_eq!(dot.find_first("\r\nx", &mut b).unwrap().unwrap().text, "\r\n");
    assert_eq!(dot_a.find_all("e\u{0301}x", &mut b).unwrap().len(), 3);
    assert_eq!(dot_a.find_first("\r\nx", &mut b).unwrap().unwrap().text, "\r");

    let not_nl = RegexProgram::compile(r"\N", u).unwrap();
    assert_eq!(not_nl.find_first("e\u{0301}", &mut b).unwrap().unwrap().text, "e\u{0301}");
    assert!(not_nl.find_first("\r\n", &mut b).unwrap().is_none());

    // 2. Literals honor NFC canonical equivalence and never split atomic graphemes.
    let rx_e_acute = RegexProgram::compile("'\u{00E9}'", u).unwrap();
    assert_eq!(
        rx_e_acute.find_first("cafe\u{0301}", &mut b).unwrap().unwrap().text,
        "e\u{0301}"
    );
    let rx_e_nfd = RegexProgram::compile("'e\u{0301}'", u).unwrap();
    assert_eq!(
        rx_e_nfd.find_first("caf\u{00E9}", &mut b).unwrap().unwrap().text,
        "\u{00E9}"
    );
    let rx_plain_e = RegexProgram::compile("'e'", u).unwrap();
    assert!(rx_plain_e.find_first("e\u{0301}", &mut b).unwrap().is_none());
    assert!(rx_plain_e.find_first("\u{00E9}", &mut b).unwrap().is_none());
    let rx_comb = RegexProgram::compile("'\u{0301}'", u).unwrap();
    assert!(rx_comb.find_first("e\u{0301}", &mut b).unwrap().is_none());
    assert_eq!(rx_comb.find_first("\u{0301}", &mut b).unwrap().unwrap().text, "\u{0301}");

    // Canonical singletons (`U+212A` <-> 'K', `U+037E` <-> ';', `U+1FEF` <-> '`', `U+212B` <-> 'Å')
    for (pat, hay) in [
        ("K", "\u{212A}"),
        ("\u{212A}", "K"),
        (";", "\u{037E}"),
        ("\u{037E}", ";"),
        ("`", "\u{1FEF}"),
        ("\u{1FEF}", "`"),
        ("\u{00C5}", "\u{212B}"),
        ("A\u{030A}", "\u{212B}"),
    ] {
        let rx = RegexProgram::compile(&format!("'{}'", pat), u).unwrap();
        assert_eq!(
            rx.find_first(hay, &mut b).unwrap().map(|m| m.text),
            Some(hay.to_string()),
            "expected '{}' to canonically match '{}'",
            pat,
            hay
        );
    }

    // 3. Unicode §3.13 canonical caseless matching under `:i` (`U+0390` <-> `U+03AA U+0301`,
    //    `U+1F80` <-> `α U+0345 U+0313`, `É` <-> `e U+0301`).
    let rx_0390 = RegexProgram::compile("'\u{0390}'", ic).unwrap();
    assert_eq!(
        rx_0390.find_first("\u{03AA}\u{0301}", &mut b).unwrap().unwrap().text,
        "\u{03AA}\u{0301}"
    );
    let rx_1f80 = RegexProgram::compile("'\u{1F80}'", ic).unwrap();
    assert_eq!(
        rx_1f80.find_first("\u{03B1}\u{0345}\u{0313}", &mut b).unwrap().unwrap().text,
        "\u{03B1}\u{0345}\u{0313}"
    );
    let rx_cap_e_acute = RegexProgram::compile("'\u{00C9}'", ic).unwrap();
    assert_eq!(
        rx_cap_e_acute.find_first("e\u{0301}", &mut b).unwrap().unwrap().text,
        "e\u{0301}"
    );
    let rx_e_ic = RegexProgram::compile("'e'", ic).unwrap();
    assert!(rx_e_ic.find_first("E\u{0301}", &mut b).unwrap().is_none());

    // 4. Character classes, built-in classes, `<ident>`, word boundaries, `$0` backrefs, and lookbehind.
    let rx_cls_e = RegexProgram::compile("<[\u{00E9}]>", u).unwrap();
    assert_eq!(rx_cls_e.find_first("e\u{0301}", &mut b).unwrap().unwrap().text, "e\u{0301}");
    let rx_cls_az = RegexProgram::compile("<[a..z]>", u).unwrap();
    assert!(rx_cls_az.find_first("e\u{0301}", &mut b).unwrap().is_none());
    let rx_cls_hangul = RegexProgram::compile("<[\u{AC00}..\u{D7A3}]>", u).unwrap();
    assert_eq!(
        rx_cls_hangul.find_first("\u{1100}\u{1161}", &mut b).unwrap().unwrap().text,
        "\u{1100}\u{1161}"
    );
    let rx_ident = RegexProgram::compile("^ <ident> $", u).unwrap();
    assert_eq!(
        rx_ident.find_first("cafe\u{0301}", &mut b).unwrap().unwrap().text,
        "cafe\u{0301}"
    );
    let rx_wb = RegexProgram::compile("<< 'caf\u{00E9}' >>", u).unwrap();
    assert_eq!(
        rx_wb.find_first("cafe\u{0301} ok", &mut b).unwrap().unwrap().text,
        "cafe\u{0301}"
    );
    // `$0` backreference matches canonically across NFC and NFD.
    let rx_br = RegexProgram::compile("^ (.) '-' $0 $", u).unwrap();
    assert_eq!(
        rx_br.find_first("\u{00E9}-e\u{0301}", &mut b).unwrap().unwrap().text,
        "\u{00E9}-e\u{0301}"
    );
    // Lookbehind respects grapheme boundaries and canonical NFC equivalence.
    let rx_lb = RegexProgram::compile("<?after '\u{00E9}'> 'x'", u).unwrap();
    assert_eq!(
        rx_lb.find_first("e\u{0301}x", &mut b).unwrap().unwrap().text,
        "x"
    );
    let rx_lb_no_split = RegexProgram::compile("<?after 'e'> .", u).unwrap();
    assert!(rx_lb_no_split.find_first("e\u{0301}x", &mut b).unwrap().is_none());

    // 5. CompiledGrammar FirstSet must never falsely prune NFD inputs or canonical singletons.
    let mut g = BTreeMap::new();
    g.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile("'\u{00E9}' | 'K' | ';' | '`' | 'zzz'", u).unwrap(),
        ),
    );
    let cg = CompiledGrammar::compile(g).unwrap();
    for hay in ["e\u{0301}", "\u{212A}", "\u{037E}", "\u{1FEF}"] {
        let mut sb = 50_000usize;
        let sp = cg
            .parse_spans("top", hay, GrammarOptions::default(), &mut sb)
            .unwrap_or_else(|e| panic!("CompiledGrammar falsely pruned '{}': {:?}", hay, e));
        assert_eq!((sp.start, sp.end), (0, hay.len()));
    }
}
