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

    // Bare `::` / `:::` rejected as `~` body.
    assert!(RegexProgram::compile("'(' ~ ')' ::", dflt).is_err());
    assert!(RegexProgram::compile("'(' ~ ')' :::", dflt).is_err());

    // `ConjLongest` (`driver_idx != 0`) unwinds with `CutRule` so `::` inside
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

    // `node_is_non_greedy_driver` inspects through `Goal`, `AltLongest`, and `Quant`.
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

    // Driver trace replay preserves subrule `Fail` `end` and `detail` symmetrically.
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

#[test]
fn deep_nesting_over_200_succeeds_on_vm_while_recursive_rules_enforce_max_depth() {
    let d = RegexFlags::default();
    let opts = GrammarOptions {
        max_steps: 2_000_000,
        max_alloc_bytes: 8 * 1024 * 1024,
        ..GrammarOptions::default()
    };

    // 1. 250-iteration compound greedy and lazy backtracking quantifiers.
    let input_250 = format!("{}b", "a".repeat(250));
    let mut g_bt = BTreeMap::new();
    g_bt.insert(
        "greedy".to_string(),
        Arc::new(RegexProgram::compile("['ab' | 'a']+ 'b'", d).unwrap()),
    );
    g_bt.insert(
        "lazy".to_string(),
        Arc::new(RegexProgram::compile("['ab' | 'a']+? 'b'", d).unwrap()),
    );
    let cg_bt = CompiledGrammar::compile(g_bt.clone()).unwrap();
    let cg_bt_nd = cg_bt.without_ltm_dfa();

    for rule in ["greedy", "lazy"] {
        let mut b_unc = 2_000_000usize;
        let (unc_res, _) = parse_grammar_spans(&g_bt, rule, &input_250, opts, &mut b_unc, false);
        let unc_node = unc_res.unwrap_or_else(|e| panic!("VM parse_grammar_spans `{rule}` failed: {e:?}"));
        assert_eq!((unc_node.start, unc_node.end), (0, input_250.len()));

        let mut b_pg = 2_000_000usize;
        let (pg_node, _) = parse_grammar(&g_bt, rule, &input_250, &mut b_pg, false).unwrap();
        assert_eq!(pg_node.unwrap().end, input_250.len());

        let mut b_cg = 2_000_000usize;
        let cg_node = cg_bt.parse_spans(rule, &input_250, opts, &mut b_cg).unwrap();
        assert_eq!((cg_node.start, cg_node.end), (0, input_250.len()));

        let mut b_nd = 2_000_000usize;
        let nd_node = cg_bt_nd.parse_spans(rule, &input_250, opts, &mut b_nd).unwrap();
        assert_eq!(cg_node, nd_node);
        assert_eq!(cg_node, unc_node);
    }

    // 2. Standalone `RegexProgram::{find_first_bounded, match_at_bounded, replace_all_bounded}` beyond 250 depth.
    let rx_deep = RegexProgram::compile("['ab' | 'a']+ 'b'", d).unwrap();
    let mut b_vm_rx = 2_000_000usize;
    let m_vm = rx_deep
        .find_first_bounded(&input_250, &mut b_vm_rx, 8 * 1024 * 1024)
        .unwrap()
        .unwrap();
    assert_eq!((m_vm.start, m_vm.end), (0, input_250.len()));

    let mut b_at = 2_000_000usize;
    let m_at = rx_deep
        .match_at_bounded(&input_250, 0, &mut b_at, 8 * 1024 * 1024)
        .unwrap()
        .unwrap();
    assert_eq!((m_at.start, m_at.end), (0, input_250.len()));

    let mut b_rep = 2_000_000usize;
    assert_eq!(
        rx_deep
            .replace_all_bounded(&format!("x{input_250}y"), "OK", &mut b_rep, 8 * 1024 * 1024)
            .unwrap(),
        "xOKy"
    );

    // 3. Escaped string > 10 KB across DFA, no-DFA, and uncompiled VM.
    let mut escaped_10k = String::with_capacity(11_500);
    escaped_10k.push('"');
    for i in 0..8_500 {
        escaped_10k.push_str(if i % 4 == 0 { "\\\"" } else { "a" });
    }
    escaped_10k.push('"');
    assert!(escaped_10k.len() > 10 * 1024);
    let mut g_str = BTreeMap::new();
    g_str.insert(
        "str".to_string(),
        Arc::new(RegexProgram::compile(r#"'"' [ '\\' . | <-["\\]> ]* '"'"#, d).unwrap()),
    );
    let cg_str = CompiledGrammar::compile(g_str.clone()).unwrap();
    let cg_str_nd = cg_str.without_ltm_dfa();
    let (mut bs_u, mut bs_c, mut bs_n) = (2_000_000usize, 2_000_000usize, 2_000_000usize);
    let (s_unc, _) = parse_grammar_spans(&g_str, "str", &escaped_10k, opts, &mut bs_u, false);
    let s_unc = s_unc.expect("uncompiled VM must match >10 KB escaped string");
    let s_cmp = cg_str.parse_spans("str", &escaped_10k, opts, &mut bs_c).expect("DFA VM must match >10 KB escaped string");
    let s_nd = cg_str_nd.parse_spans("str", &escaped_10k, opts, &mut bs_n).expect("no-DFA VM must match >10 KB escaped string");
    assert_eq!((s_cmp.start, s_cmp.end), (0, escaped_10k.len()));
    assert_eq!(s_cmp, s_nd);
    assert_eq!(s_cmp, s_unc);

    // 4. 220-branch alternation and 220-item compound alternation + separator quantifier (`%`).
    let mut wide_alt = String::new();
    for i in 0..220 {
        if i > 0 {
            wide_alt.push_str(" | ");
        }
        wide_alt.push_str(&format!("'branch_{i:03}'"));
    }
    let mut g_wide = BTreeMap::new();
    g_wide.insert("top".to_string(), Arc::new(RegexProgram::compile(&wide_alt, d).unwrap()));
    let cg_wide = CompiledGrammar::compile(g_wide.clone()).unwrap();
    let cg_wide_nd = cg_wide.without_ltm_dfa();
    let (mut bw_u, mut bw_c, mut bw_n) = (500_000usize, 500_000usize, 500_000usize);
    let (w_unc, _) = parse_grammar_spans(&g_wide, "top", "branch_219", opts, &mut bw_u, false);
    let w_cmp = cg_wide.parse_spans("top", "branch_219", opts, &mut bw_c).unwrap();
    let w_nd = cg_wide_nd.parse_spans("top", "branch_219", opts, &mut bw_n).unwrap();
    assert_eq!((w_cmp.start, w_cmp.end), (0, 10));
    assert_eq!(w_cmp, w_nd);
    assert_eq!(w_cmp, w_unc.unwrap());

    let nested_sep = format!("{};", (0..220).map(|_| "aa").collect::<alloc::vec::Vec<_>>().join(","));
    let mut g_sep = BTreeMap::new();
    g_sep.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("[ 'aa' | 'a' ]+ % [ ',' | ';' ] ';'", d).unwrap()),
    );
    let cg_sep = CompiledGrammar::compile(g_sep.clone()).unwrap();
    let cg_sep_nd = cg_sep.without_ltm_dfa();
    let (mut b_sep_u, mut b_sep_c, mut b_sep_n) = (2_000_000usize, 2_000_000usize, 2_000_000usize);
    let (sep_vm, _) = parse_grammar_spans(&g_sep, "top", &nested_sep, opts, &mut b_sep_u, false);
    let sep_node = sep_vm.expect("VM must match 220-item compound separator quantifier");
    let sep_cmp = cg_sep.parse_spans("top", &nested_sep, opts, &mut b_sep_c).unwrap();
    let sep_nd = cg_sep_nd.parse_spans("top", &nested_sep, opts, &mut b_sep_n).unwrap();
    assert_eq!((sep_node.start, sep_node.end), (0, nested_sep.len()));
    assert_eq!(sep_cmp, sep_nd);
    assert_eq!(sep_cmp, sep_node);

    // 5. Nested outer/inner compound backtracking quantifiers (> 240 combined iterations).
    let mut nested_in = String::new();
    for _ in 0..40 {
        nested_in.push_str("aaaaaa,");
    }
    nested_in.push_str("end");
    let mut g_nest = BTreeMap::new();
    g_nest.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("[ [ 'aa' | 'a' ]+ ',' ]+ 'end'", d).unwrap()),
    );
    let cg_nest = CompiledGrammar::compile(g_nest.clone()).unwrap();
    let cg_nest_nd = cg_nest.without_ltm_dfa();
    let (mut b_nv, mut b_nc, mut b_nn) = (2_000_000usize, 2_000_000usize, 2_000_000usize);
    let (nv, _) = parse_grammar_spans(&g_nest, "top", &nested_in, opts, &mut b_nv, false);
    let nc = cg_nest.parse_spans("top", &nested_in, opts, &mut b_nc).unwrap();
    let nn = cg_nest_nd.parse_spans("top", &nested_in, opts, &mut b_nn).unwrap();
    assert_eq!(nc.end, nested_in.len());
    assert_eq!(nc, nn);
    assert_eq!(nc, nv.unwrap());

    // 6. Recursive rule `max_depth` enforcement remains intact on the VM.
    let mut g_rec = BTreeMap::new();
    g_rec.insert(
        "expr".to_string(),
        Arc::new(RegexProgram::compile("'(' <expr> ')' | 'x'", d).unwrap()),
    );
    let cg_rec = CompiledGrammar::compile(g_rec.clone()).unwrap();
    let cg_rec_nd = cg_rec.without_ltm_dfa();
    let deep_parens = format!("{}x{}", "(".repeat(25), ")".repeat(25));
    let rec_opts = GrammarOptions {
        max_depth: 16,
        ..GrammarOptions::default()
    };
    let (mut b_rec, mut b_rec_c, mut b_rec_n) = (200_000usize, 200_000usize, 200_000usize);
    let (rec_err, _) = parse_grammar_spans(&g_rec, "expr", &deep_parens, rec_opts, &mut b_rec, false);
    assert_eq!(rec_err.unwrap_err().kind, ParseErrorKind::MaxDepth);
    assert_eq!(cg_rec.parse_spans("expr", &deep_parens, rec_opts, &mut b_rec_c).unwrap_err().kind, ParseErrorKind::MaxDepth);
    assert_eq!(cg_rec_nd.parse_spans("expr", &deep_parens, rec_opts, &mut b_rec_n).unwrap_err().kind, ParseErrorKind::MaxDepth);
}

#[test]
fn full_differential_parity_dfa_vs_nodfa_and_uncompiled_tricky_s05_matrix() {
    let d = RegexFlags::default();
    let tok = RegexFlags {
        ratchet: true,
        ..d
    };
    let rule = RegexFlags {
        ratchet: true,
        sigspace: true,
        ..d
    };
    let ic = RegexFlags {
        ignore_case: true,
        ..d
    };

    // Comprehensive Raku S05 grammar covering:
    // - local `::` and rule `:::` cuts across `|`, `||`, `&`, `&&`, and quantifiers,
    // - goal matching `~` with both `$param` and `$0` delimiters (hit and missing closer),
    // - LTM `|` and `<*>` `:sym<...>` tie-breaking plus procedural barriers,
    // - conjunctions `&` / `&&` with positional and named captures,
    // - custom `<ws>` override, lookahead/lookbehind, `<(` `)>` markers,
    // - Unicode 17.0 NFC canonical equivalence and `:i` CaseFolding C+F.
    let mut g = BTreeMap::new();
    g.insert("ws".to_string(), Arc::new(RegexProgram::compile(r#"[ \s | '#' \N* \n? ]*"#, tok).unwrap()));
    g.insert("top".to_string(), Arc::new(RegexProgram::compile("<item>+ % ';' <.ws> $", d).unwrap()));
    g.insert("item".to_string(), Arc::new(RegexProgram::compile("<*>", d).unwrap()));
    g.insert("item:sym<let>".to_string(), Arc::new(RegexProgram::compile("'let' :: $<var>=<ident> '=' <val>", rule).unwrap()));
    g.insert("item:sym<cut>".to_string(), Arc::new(RegexProgram::compile("'cut' [ 'a' ::: '1' || 'a' '2' ] || 'cut' 'fallback'", rule).unwrap()));
    g.insert("item:sym<delim>".to_string(), Arc::new(RegexProgram::compile("<pgoal('{{', '}}')> | <bgoal>", d).unwrap()));
    g.insert("item:sym<conj>".to_string(), Arc::new(RegexProgram::compile("[ $<w>=(<alpha>+) & [ <!before 'end'> (<alnum>+) ] ] && [ (<alpha>) <alnum>* ]", d).unwrap()));
    g.insert("item:sym<uni>".to_string(), Arc::new(RegexProgram::compile("'caf\u{00E9}' | 'stra\u{00DF}e' | '\u{FB03}'", ic).unwrap()));
    g.insert("ident".to_string(), Arc::new(RegexProgram::compile("<alpha> [ <alnum> | '_' ]*", tok).unwrap()));
    g.insert("val".to_string(), Arc::new(RegexProgram::compile("<?before 'fn'> 'fn' 'x'? | [ 'a' :: 'x' | 'a' 'y' ] | <digit>+", d).unwrap()));
    g.insert(
        "pgoal".to_string(),
        Arc::new(RegexProgram::compile_with_params("$open ~ $close [ <alnum> | ' ' ]*", d, &["open", "close"]).unwrap()),
    );
    g.insert(
        "bgoal".to_string(),
        Arc::new(RegexProgram::compile("(<['|\"/']>) ~ $0 [ <alpha> | ' ' ]*", d).unwrap()),
    );

    let cg = CompiledGrammar::compile(g.clone()).expect("compile S05 parity grammar");
    let cg_nd = cg.without_ltm_dfa();
    let opts = GrammarOptions::default();

    let inputs: &[(&str, bool)] = &[
        ("let x = 42 ; {{hello world}} ; |foo bar| ; abc ; CAFE\u{0301}", false),
        ("let x = 42;{{hello world}};|foo bar|;abc;CAFE\u{0301}", true),
        ("let f = fnx ; STRASSE ; FFI", false),
        ("let f = fnx;STRASSE;FFI", true),
        ("let bad = end", false),
        ("let = 1", false),
        ("let k = ay", true),
        ("cut a 2", false),
        ("cut a 1", true),
        ("{{unclosed goal", false),
        ("|missing backref closer", false),
        ("let z = # comment\n 99 ; /alpha beta/", false),
        ("let z = # comment\n 99;/alpha beta/", true),
    ];

    for &(input, expect_ok) in inputs {
        let (mut b_vm, mut b_cg, mut b_nd, mut b_cgt, mut b_ndt) =
            (500_000usize, 500_000usize, 500_000usize, 500_000usize, 500_000usize);
        let (vm_res, vm_trace) = parse_grammar_spans(&g, "top", input, opts, &mut b_vm, true);
        let cg_res = cg.parse_spans("top", input, opts, &mut b_cg).map_err(|b| *b);
        let nd_res = cg_nd.parse_spans("top", input, opts, &mut b_nd).map_err(|b| *b);
        let (cgt_res, cgt_trace) = cg.parse_spans_traced("top", input, opts, &mut b_cgt, true);
        let (ndt_res, ndt_trace) = cg_nd.parse_spans_traced("top", input, opts, &mut b_ndt, true);

        assert_eq!(cg_res.is_ok(), expect_ok, "unexpected parse outcome on `{input}`: {cg_res:?}");
        assert_eq!(cg_res, nd_res, "CompiledGrammar DFA vs no-DFA mismatch on `{input}`");
        assert_eq!(cg_res, vm_res, "CompiledGrammar vs uncompiled mismatch on `{input}`");
        assert_eq!(cgt_res.map_err(|b| *b), vm_res, "CompiledGrammar traced mismatch on `{input}`");
        assert_eq!(ndt_res.map_err(|b| *b), vm_res, "CompiledGrammar(no-DFA) traced mismatch on `{input}`");
        let strip_metrics =
            |tr: &[crate::regex::TraceEvent]| -> alloc::vec::Vec<crate::regex::TraceEvent> {
            tr.iter()
                .map(|ev| {
                    let mut e = ev.clone();
                    e.steps_used = 0;
                    e.alloc_bytes = 0;
                    e
                })
                .collect()
        };
        assert_eq!(
            strip_metrics(&cgt_trace),
            strip_metrics(&ndt_trace),
            "DFA vs no-DFA TraceEvent semantic mismatch on `{input}`"
        );
        assert_eq!(
            strip_metrics(&cgt_trace),
            strip_metrics(&vm_trace),
            "compiled vs uncompiled TraceEvent semantic mismatch on `{input}`"
        );

        // Also check materialized `parse_grammar` (traced vs untraced).
        let (mut bp_t, mut bp_u) = (500_000usize, 500_000usize);
        let (pg_t, pg_tr) = parse_grammar(&g, "top", input, &mut bp_t, true).expect("vm parse_grammar(traced)");
        let (pg_u, pg_ur) = parse_grammar(&g, "top", input, &mut bp_u, false).expect("vm parse_grammar(untraced)");
        assert_eq!(pg_t, pg_u, "parse_grammar traced vs untraced ParseNode mismatch on `{input}`");
        assert_eq!(pg_t.is_some(), expect_ok, "parse_grammar outcome mismatch on `{input}`");
        assert!(pg_ur.is_empty());
        assert!(!pg_tr.is_empty());
    }

    // Highlight scanning parity (full and partial SliceContext) with non-alphabetical caller `rule_ids`.
    let mut custom_ids = BTreeMap::new();
    custom_ids.insert("item".to_string(), RuleId(100));
    custom_ids.insert("item:sym<let>".to_string(), RuleId(101));
    custom_ids.insert("item:sym<delim>".to_string(), RuleId(102));
    custom_ids.insert("item:sym<uni>".to_string(), RuleId(103));
    custom_ids.insert("ident".to_string(), RuleId(104));
    // Deliberately omit `val` and `item:sym<conj>` to test partial caller `rule_ids` filtering.

    let scan_src = "let a = 1 ; {{ok}} ; CAFE\u{0301} ; ??? ; |hi|";
    let mut bs_vm = 500_000usize;
    let s_vm = scan_grammar_highlights_prechecked(
        &g,
        &custom_ids,
        "item",
        scan_src,
        0,
        scan_src.len(),
        SliceContext::full_document(),
        opts,
        &mut bs_vm,
    )
    .unwrap();
    assert!(s_vm.truncated_by.is_none());
    assert!(s_vm.spans.iter().all(|sp| custom_ids.values().any(|&rid| rid == sp.rule_id)));
    assert!(s_vm.spans.iter().any(|sp| sp.rule_id == RuleId(101)));
    assert!(s_vm.spans.iter().any(|sp| sp.rule_id == RuleId(103)));

    // Full and partial SliceContext parity across DFA, no-DFA, and uncompiled VM.
    let mut cg_ids = BTreeMap::new();
    for i in 0..cg.rule_count() {
        let rid = RuleId(i as u32);
        if let Some(name) = cg.rule_name(rid) {
            cg_ids.insert(name.to_string(), rid);
        }
    }
    let item_id = cg.rule_id("item").unwrap();
    let (mut bf_u, mut bf_c, mut bf_n) = (500_000usize, 500_000usize, 500_000usize);
    let f_u = scan_grammar_highlights_prechecked(
        &g, &cg_ids, "item", scan_src, 0, scan_src.len(), SliceContext::full_document(), opts, &mut bf_u,
    ).unwrap();
    let f_c = cg.scan_highlights(item_id, scan_src, 0, scan_src.len(), SliceContext::full_document(), opts, &mut bf_c).unwrap();
    let f_n = cg_nd.scan_highlights(item_id, scan_src, 0, scan_src.len(), SliceContext::full_document(), opts, &mut bf_n).unwrap();
    assert_eq!(f_c, f_n, "full SliceContext DFA vs no-DFA highlight parity failed");
    assert_eq!(f_c, f_u, "full SliceContext compiled vs uncompiled highlight parity failed");

    let win_start = 12;
    let win_end = scan_src.len() - 4;
    let slice = &scan_src[win_start..win_end];
    let sctx = SliceContext {
        doc_byte_offset: win_start,
        at_doc_start: false,
        at_doc_end: false,
        prev_char: scan_src[..win_start].chars().next_back(),
        next_char: scan_src[win_end..].chars().next(),
    };
    let (mut bp_u, mut bp_cg, mut bp_nd) = (500_000usize, 500_000usize, 500_000usize);
    let p_u = scan_grammar_highlights_prechecked(
        &g,
        &cg_ids,
        "item",
        slice,
        0,
        slice.len(),
        sctx,
        opts,
        &mut bp_u,
    )
    .unwrap();
    let p_cg = cg
        .scan_highlights(item_id, slice, 0, slice.len(), sctx, opts, &mut bp_cg)
        .unwrap();
    let p_nd = cg_nd
        .scan_highlights(item_id, slice, 0, slice.len(), sctx, opts, &mut bp_nd)
        .unwrap();
    assert_eq!(p_cg, p_nd, "partial SliceContext DFA vs no-DFA highlight parity failed");
    assert_eq!(p_cg, p_u, "partial SliceContext compiled vs uncompiled highlight parity failed");

    // Standalone `RegexProgram::{find_first_bounded, match_at_bounded, replace_all_bounded}` assertions.
    let standalone_matrix = [
        (r#"(\w+) '=' $0"#, ic, "xx Ab=aB yy cd=CD", "[$0]", 3usize, Some((3, 8)), "xx [Ab] yy [cd]"),
        (r#"'<' <( $<tag>=(\w+) )> '>'"#, d, "a <foo> b <bar>", "($0:$<tag>)", 2usize, Some((3, 6)), "a <(foo:foo)> b <(bar:bar)>"),
        (r#"['a' :: 'x' | 'a' 'y'] || 'a' 'y'"#, d, "ay ax ay", "HIT", 0usize, Some((0, 2)), "HIT HIT HIT"),
        (r#"[ 'a' | 'aa' ] & [ 'a'+ ]"#, d, "aaa b a", "[$0]", 0usize, Some((0, 2)), "[][] b []"),
        (r#"(<['|']> ) ~ $0 <alpha>+"#, d, "pre |hello| mid 'world' post", "($0)", 4usize, Some((4, 11)), "pre (|) mid (') post"),
        ("'caf\u{00E9}' | 'stra\u{00DF}e' | '\u{FB03}'", ic, "CAFE\u{0301} STRASSE FFI", "U", 0usize, Some((0, 6)), "U U U"),
    ];
    for (pat, flags, hay, rep, at_off, want_first, want_rep) in standalone_matrix {
        let rx = RegexProgram::compile(pat, flags).unwrap();
        let mut b1 = 200_000usize;
        let v_ff = rx.find_first_bounded(hay, &mut b1, 1024 * 1024).unwrap();
        assert_eq!(v_ff.as_ref().map(|m| (m.start, m.end)), want_first, "standalone find_first_bounded mismatch for `{pat}`");

        let mut b3 = 200_000usize;
        let v_at = rx.match_at_bounded(hay, at_off, &mut b3, 1024 * 1024).unwrap();
        assert_eq!(v_at.map(|m| (m.start, m.end)), want_first, "standalone match_at_bounded mismatch at {at_off} for `{pat}`");

        let mut b5 = 200_000usize;
        let v_rep = rx.replace_all_bounded(hay, rep, &mut b5, 1024 * 1024).unwrap();
        assert_eq!(v_rep, want_rep, "standalone replace_all_bounded mismatch for `{pat}`");
    }
}

#[test]
fn wave11b_soak_regression_missing_rule_unwind_furthest_pos_parity() {
    let opts = GrammarOptions::default();

    let cases: [(&str, &str, RegexFlags, &str, usize); 4] = [
        (
            ";; rule comment\n'let' <sub> '=' <digit>+",
            "<dlpha>+",
            RegexFlags { sigspace: true, ..RegexFlags::default() },
            "let foo",
            0,
        ),
        (
            "'(' ~ ')' <sub>",
            "<alphc>+",
            RegexFlags::default(),
            "(hello)",
            0,
        ),
        (
            "<sub>+ % ','",
            "<alpha>+ | <dighu>+",
            RegexFlags { ratchet: true, ..RegexFlags::default() },
            "a,1,b,2",
            0,
        ),
        (
            "'let' ' ' :: <sub>",
            "<missing_inner>+",
            RegexFlags::default(),
            "let foo",
            4,
        ),
    ];

    for (top_pat, sub_pat, flags, input, expected_offset) in cases {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(top_pat, flags).unwrap()));
        g.insert("sub".to_string(), Arc::new(RegexProgram::compile(sub_pat, flags).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();

        for traced in [false, true] {
            let (mut bv, mut bc, mut bnd) = (200_000usize, 200_000usize, 200_000usize);
            let (vm_res, vm_tr) = parse_grammar_spans(&g, "top", input, opts, &mut bv, traced);
            let (cg_res, cg_tr) = cg.parse_spans_traced("top", input, opts, &mut bc, traced);
            let (nd_res, nd_tr) = cg_nd.parse_spans_traced("top", input, opts, &mut bnd, traced);
            let cg_res = cg_res.map_err(|b| *b);
            let nd_res = nd_res.map_err(|b| *b);
            assert_eq!(cg_res, nd_res, "DFA vs no-DFA(traced={traced}) diverged for `{top_pat}`");
            assert_eq!(cg_res, vm_res, "compiled vs uncompiled(traced={traced}) diverged for `{top_pat}`");
            let err = vm_res.unwrap_err();
            assert_eq!(err.kind, ParseErrorKind::MissingRule);
            assert_eq!(err.offset, expected_offset, "unexpected MissingRule offset for `{top_pat}`");
            if traced {
                assert_eq!(cg_tr, nd_tr, "DFA vs no-DFA trace mismatch for `{top_pat}`");
                assert_eq!(cg_tr, vm_tr, "compiled vs uncompiled trace mismatch for `{top_pat}`");
            }
        }
    }
}

#[test]
fn wave11b_soak_regression_compiled_grammar_missing_rule_first_set_parity() {
    let d = RegexFlags::default();
    let opts = GrammarOptions::default();

    let cases: [(&str, &str); 3] = [
        (
            "[ $<w>=(<alpha>+) $ [ <!before 'end'> (<alnum>+) ] ] && [ (<alxha>) <alnum>* ] | [ ('a' | 'aa') & ('a'+) ]",
            "hello end aaa abcdef",
        ),
        (
            "[ $<w>=(<alpha>+) $ [ <!before 'end'> (<alnum>+) ] ] && [ (<alxha>) <alnum>* ] | [ ('a' | 'aa') & ('a'+) ]",
            "hello end",
        ),
        (
            "'a' | [ <missing_conj_rule> & 'b' ]",
            "a",
        ),
    ];

    for (top_pat, input) in cases {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(top_pat, d).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let top_id = cg.rule_id("top").unwrap();
        let mut rule_ids = BTreeMap::new();
        rule_ids.insert("top".to_string(), top_id);

        let (mut bv, mut bc, mut bnd) = (200_000usize, 200_000usize, 200_000usize);
        let (vm_ps, _) = parse_grammar_spans(&g, "top", input, opts, &mut bv, false);
        let cg_ps = cg.parse_spans("top", input, opts, &mut bc).map_err(|b| *b);
        let nd_ps = cg_nd.parse_spans("top", input, opts, &mut bnd).map_err(|b| *b);
        assert_eq!(cg_ps, nd_ps, "DFA vs no-DFA parse_spans diverged on `{top_pat}` / `{input}`");
        assert_eq!(cg_ps, vm_ps, "CompiledGrammar vs uncompiled diverged on `{top_pat}` / `{input}`");
        assert_eq!(cg_ps.unwrap_err().kind, ParseErrorKind::MissingRule);

        let (mut su, mut sc, mut snd) = (200_000usize, 200_000usize, 200_000usize);
        let scan_u = scan_grammar_highlights_prechecked(
            &g, &rule_ids, "top", input, 0, input.len(), SliceContext::full_document(), opts, &mut su,
        ).unwrap();
        let scan_c = cg.scan_highlights(
            top_id, input, 0, input.len(), SliceContext::full_document(), opts, &mut sc,
        ).unwrap();
        let scan_nd = cg_nd.scan_highlights(
            top_id, input, 0, input.len(), SliceContext::full_document(), opts, &mut snd,
        ).unwrap();
        assert_eq!(scan_c, scan_nd, "DFA vs no-DFA scan diverged on `{top_pat}` / `{input}`");
        assert_eq!(scan_c, scan_u, "CompiledGrammar vs uncompiled scan diverged on `{top_pat}` / `{input}`");
        assert!(matches!(scan_c.truncated_by, Some(RegexRuntimeError::MissingRule(_))));
    }
}

#[test]
fn wave11b_soak_regression_repeat_ratchet_atom_ltm_ambiguity_parity() {
    let ratchet = RegexFlags { ratchet: true, ..RegexFlags::default() };
    let opts = GrammarOptions::default();

    let cases: [(&str, &str, &str, bool); 2] = [
        (
            "^<sub>^ <-[\\n]>+ $$ | .",
            "<alpha>+",
            "firsu\r\nsecond\nthird\r\nfourth",
            true,
        ),
        (
            "[ <sub> & [ 'f' <alpha>+ ] ] | '.'",
            "<alpha>+",
            "firsu",
            true,
        ),
    ];

    for (top_pat, sub_pat, input, expect_ok) in cases {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(top_pat, ratchet).unwrap()));
        g.insert("sub".to_string(), Arc::new(RegexProgram::compile(sub_pat, ratchet).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();

        let (mut bv, mut bc, mut bnd, mut bct, mut bndt) =
            (200_000usize, 200_000usize, 200_000usize, 200_000usize, 200_000usize);
        let (vm_res, vm_tr) = parse_grammar_spans(&g, "top", input, opts, &mut bv, true);
        let cg_res = cg.parse_spans("top", input, opts, &mut bc).map_err(|b| *b);
        let nd_res = cg_nd.parse_spans("top", input, opts, &mut bnd).map_err(|b| *b);
        let (cgt_res, cg_tr) = cg.parse_spans_traced("top", input, opts, &mut bct, true);
        let (ndt_res, nd_tr) = cg_nd.parse_spans_traced("top", input, opts, &mut bndt, true);

        assert_eq!(cg_res.is_ok(), expect_ok, "unexpected match outcome on `{top_pat}`");
        assert_eq!(cg_res, nd_res, "DFA vs no-DFA diverged on `{top_pat}`");
        assert_eq!(cg_res, vm_res, "CompiledGrammar vs uncompiled diverged on `{top_pat}`");
        assert_eq!(cgt_res.map_err(|b| *b), vm_res);
        assert_eq!(ndt_res.map_err(|b| *b), vm_res);
        assert_eq!(cg_tr, nd_tr, "DFA vs no-DFA TraceEvent sequence diverged on `{top_pat}`");
        assert_eq!(cg_tr, vm_tr, "compiled vs uncompiled TraceEvent sequence diverged on `{top_pat}`");

        let (mut pt, mut pu) = (200_000usize, 200_000usize);
        let (pg_t, pg_tr) = parse_grammar(&g, "top", input, &mut pt, true).unwrap();
        let (pg_u, _) = parse_grammar(&g, "top", input, &mut pu, false).unwrap();
        assert_eq!(pg_t, pg_u, "parse_grammar traced vs untraced ParseNode diverged on `{top_pat}`");
        assert_eq!(pg_t.is_some(), expect_ok);
        assert!(!pg_tr.is_empty());
    }
}

#[test]
fn wave11b_soak_regression_alt_longest_single_survivor_cut_rule_parity() {
    let d = RegexFlags::default();
    let opts = GrammarOptions {
        max_steps: 20_000,
        max_alloc_bytes: 64 * 1024,
        ..GrammarOptions::default()
    };

    // Minimal leading, non-leading, and >64-branch `:::` / `::` conjunction cases inside `AltLongest`.
    let mut wide_alt = String::from("[ ");
    for _ in 0..64 {
        wide_alt.push_str("'z' | ");
    }
    wide_alt.push_str("[ 'c' ::: '1' && 'c' '2' ] ] || 'c' '3'");

    let cases: [(&str, &str, &str, usize); 6] = [
        (
            "[ 'a' :: 'x' | 'a' 'y' ]0|| [ \u{00E9}'b' ::: 'z' || 'b' 'w' ] || [ ::: [ 'c' :: '1' & 'c1' ] && [ 'c' '1' ] ] |t [ [ 'd' :: 'e' ]+ 'f' ] || <sub> || 'fallback'",
            "<alpha>+",
            "'p' ::: 'q' | 'p' allback",
            8,
        ),
        (
            "[ 'a' :: 'x' | 'a' 'y' ]0|| [ \u{00E9}'b' ::: 'z' || 'b' 'w' ] || [ ::: [ 'c' :: '1' & 'c1' ] && [ 'c' '1' ] ] |t [ [ 'd' :: 'e' ]+ 'f' ] || <sub> || 'fallback'",
            "<alpha>+",
            "p",
            2,
        ),
        (
            "[ [ ::: 'a' && 'b' ] | 't' ] || 'p'",
            "<alpha>+",
            "p",
            1,
        ),
        (
            "[ [ 'c' ::: '1' && 'c' '2' ] | 't' ] || 'c' '3'",
            "<alpha>+",
            "c3",
            1,
        ),
        (
            "[ [ :: 'a' && 'b' ] | 't' ] || 'p'",
            "<alpha>+",
            "x p",
            1,
        ),
        (
            wide_alt.as_str(),
            "<alpha>+",
            "c3",
            1,
        ),
    ];

    for (top_pat, sub_pat, input, expected_spans) in cases {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(top_pat, d).unwrap()));
        g.insert("sub".to_string(), Arc::new(RegexProgram::compile(sub_pat, d).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let top_id = cg.rule_id("top").unwrap();
        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            if let Some(name) = cg.rule_name(rid) {
                rule_ids.insert(name.to_string(), rid);
            }
        }

        let (mut su, mut sc, mut snd) = (20_000usize, 20_000usize, 20_000usize);
        let scan_u = scan_grammar_highlights_prechecked(
            &g,
            &rule_ids,
            "top",
            input,
            0,
            input.len(),
            SliceContext::full_document(),
            opts,
            &mut su,
        )
        .unwrap();
        let scan_c = cg
            .scan_highlights(
                top_id,
                input,
                0,
                input.len(),
                SliceContext::full_document(),
                opts,
                &mut sc,
            )
            .unwrap();
        let scan_nd = cg_nd
            .scan_highlights(
                top_id,
                input,
                0,
                input.len(),
                SliceContext::full_document(),
                opts,
                &mut snd,
            )
            .unwrap();

        assert_eq!(scan_c, scan_nd, "DFA vs no-DFA scan diverged on `{top_pat}` / `{input}`");
        assert_eq!(scan_c, scan_u, "CompiledGrammar vs uncompiled scan diverged on `{top_pat}` / `{input}`");
        assert_eq!(
            scan_c.spans.len(),
            expected_spans,
            "unexpected highlight span count on `{top_pat}` / `{input}`"
        );

        let (mut bv, mut bc, mut bnd) = (20_000usize, 20_000usize, 20_000usize);
        let (vm_ps, _) = parse_grammar_spans(&g, "top", input, opts, &mut bv, false);
        let cg_ps = cg.parse_spans("top", input, opts, &mut bc).map_err(|b| *b);
        let nd_ps = cg_nd.parse_spans("top", input, opts, &mut bnd).map_err(|b| *b);
        assert_eq!(cg_ps, nd_ps, "DFA vs no-DFA parse_spans diverged on `{top_pat}` / `{input}`");
        assert_eq!(cg_ps, vm_ps, "CompiledGrammar vs uncompiled parse_spans diverged on `{top_pat}` / `{input}`");

        let bounds: alloc::vec::Vec<usize> = input
            .char_indices()
            .map(|(i, _)| i)
            .chain(core::iter::once(input.len()))
            .collect();
        if bounds.len() >= 3 {
            let win_start = bounds[bounds.len() / 3];
            let win_end = bounds[(bounds.len() * 2) / 3];
            let slice = &input[win_start..win_end];
            let sctx = SliceContext {
                doc_byte_offset: win_start,
                at_doc_start: win_start == 0,
                at_doc_end: win_end == input.len(),
                prev_char: input[..win_start].chars().next_back(),
                next_char: input[win_end..].chars().next(),
            };
            let (mut pu_b, mut pc_b, mut pnd_b) = (20_000usize, 20_000usize, 20_000usize);
            let pu = scan_grammar_highlights_prechecked(
                &g, &rule_ids, "top", slice, 0, slice.len(), sctx, opts, &mut pu_b,
            )
            .unwrap();
            let pc = cg
                .scan_highlights(top_id, slice, 0, slice.len(), sctx, opts, &mut pc_b)
                .unwrap();
            let pnd = cg_nd
                .scan_highlights(top_id, slice, 0, slice.len(), sctx, opts, &mut pnd_b)
                .unwrap();
            assert_eq!(pc, pnd, "partial SliceContext DFA vs no-DFA diverged on `{top_pat}`");
            assert_eq!(pc, pu, "partial SliceContext CompiledGrammar vs uncompiled diverged on `{top_pat}`");
        }
    }
}

#[test]
fn wave11b_r1_c1_builtin_ident_first_set_parity() {
    for ascii in [false, true] {
        let f = RegexFlags {
            ascii,
            ..RegexFlags::default()
        };
        // Grammar deliberately defines NO custom `"ident"` rule so built-in `<ident>` is used.
        let mut g = BTreeMap::new();
        g.insert("id_sub".to_string(), Arc::new(RegexProgram::compile("<ident>", f).unwrap()));
        g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", f).unwrap()));
        g.insert("tok:sym<id>".to_string(), Arc::new(RegexProgram::compile("<ident>", f).unwrap()));
        g.insert("tok:sym<num>".to_string(), Arc::new(RegexProgram::compile("<digit>+", f).unwrap()));
        g.insert(
            "alt_top".to_string(),
            Arc::new(RegexProgram::compile("'let' | <ident> | <digit>+", f).unwrap()),
        );
        g.insert(
            "sub_top".to_string(),
            Arc::new(RegexProgram::compile("<id_sub> | <digit>+", f).unwrap()),
        );
        g.insert(
            "proto_top".to_string(),
            Arc::new(RegexProgram::compile("<tok> | ':'", f).unwrap()),
        );

        let cg = Arc::new(CompiledGrammar::compile(g.clone()).unwrap());
        let cg_nd = cg.without_ltm_dfa();
        let id_sub_fs = cg.first_set(cg.rule_id("id_sub").unwrap()).unwrap();
        assert!(id_sub_fs.may_match_at("foo_1", 0));
        assert!(id_sub_fs.may_match_at("_bar", 0));
        assert!(!id_sub_fs.may_match_at("9abc", 0));
        assert_eq!(id_sub_fs.matches_non_ascii, !ascii);

        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            if let Some(name) = cg.rule_name(rid) {
                rule_ids.insert(name.to_string(), rid);
            }
        }
        let opts = GrammarOptions::default();

        for start_rule in ["alt_top", "sub_top", "proto_top"] {
            let start_id = cg.rule_id(start_rule).unwrap();
            for input in ["foo_bar", "_x1", "let", "letter", "123", "café", "---"] {
                let (mut bv, mut bc, mut bnd) = (100_000usize, 100_000usize, 100_000usize);
                let (vm_ps, _) = parse_grammar_spans(&g, start_rule, input, opts, &mut bv, false);
                let cg_ps = cg.parse_spans(start_rule, input, opts, &mut bc).map_err(|b| *b);
                let nd_ps = cg_nd.parse_spans(start_rule, input, opts, &mut bnd).map_err(|b| *b);
                assert_eq!(cg_ps, nd_ps, "DFA vs no-DFA parse_spans mismatch (ascii={ascii}, rule={start_rule}, input={input})");
                assert_eq!(cg_ps, vm_ps, "CompiledGrammar vs uncompiled parse_spans mismatch (ascii={ascii}, rule={start_rule}, input={input})");
                if matches!(input, "foo_bar" | "_x1" | "let" | "letter" | "123") {
                    assert!(cg_ps.is_ok(), "expected match for `{input}` in `{start_rule}`");
                }
            }

            let line = "foo_bar _x1 let letter 123 café :";
            let (mut su, mut sc, mut snd) = (100_000usize, 100_000usize, 100_000usize);
            let scan_u = scan_grammar_highlights_prechecked(
                &g, &rule_ids, start_rule, line, 0, line.len(), SliceContext::full_document(), opts, &mut su,
            ).unwrap();
            let scan_c = cg
                .scan_highlights(start_id, line, 0, line.len(), SliceContext::full_document(), opts, &mut sc)
                .unwrap();
            let scan_nd = cg_nd
                .scan_highlights(start_id, line, 0, line.len(), SliceContext::full_document(), opts, &mut snd)
                .unwrap();
            assert_eq!(scan_c, scan_nd, "DFA vs no-DFA scan mismatch (ascii={ascii}, rule={start_rule})");
            assert_eq!(scan_c, scan_u, "compiled vs uncompiled scan mismatch (ascii={ascii}, rule={start_rule})");
            assert!(!scan_c.spans.is_empty());

            let mut hl = IncrementalHighlighter::new(Arc::clone(&cg), start_id, opts);
            let mut bhl = 100_000usize;
            let vp = hl.highlight_viewport(1, 0, 1, |_| line, &mut bhl).unwrap();
            assert!(!vp.truncated && vp.lines.len() == 1);
            assert_eq!(vp.lines[0].spans, scan_c.spans);
        }
    }
}

#[test]
fn wave11b_r1_c2_nested_group_ltm_end_pc_o1_efficiency() {
    // 24 nested positional capture groups followed by 400 `.` atoms inside an LTM
    // alternation branch repeated 300 times. Without precomputed `end_pc`, each
    // probe step scanned O(depth * body_len) unbudgeted ops.
    let mut pat = String::from("[ [ ");
    for _ in 0..24 {
        pat.push('(');
    }
    pat.push_str("'x'");
    for _ in 0..24 {
        pat.push(')');
    }
    for _ in 0..400 {
        pat.push_str(" .");
    }
    pat.push_str(" ] | 'a' ]+");

    let mut g = BTreeMap::new();
    g.insert("top".to_string(), Arc::new(RegexProgram::compile(&pat, RegexFlags::default()).unwrap()));
    let cg = CompiledGrammar::compile(g.clone()).unwrap();
    let cg_nd = cg.without_ltm_dfa();

    let input_a = "a".repeat(300);
    let opts = GrammarOptions {
        max_steps: 200_000,
        max_alloc_bytes: 2 * 1024 * 1024,
        ..GrammarOptions::default()
    };
    let mut b_vm = 200_000usize;
    let node = cg.parse_spans("top", &input_a, opts, &mut b_vm).expect("must match 300 a's");
    assert_eq!((node.start, node.end), (0, input_a.len()));
    assert!(b_vm > 100_000, "O(1) end_pc probe should leave ample step budget, remaining={b_vm}");

    let input_mix = format!("ax{}a", "b".repeat(400));
    let (mut b1, mut b2, mut b3) = (200_000usize, 200_000usize, 200_000usize);
    let (unc, _) = parse_grammar_spans(&g, "top", &input_mix, opts, &mut b1, false);
    let vm = cg.parse_spans("top", &input_mix, opts, &mut b2).map_err(|b| *b);
    let nd = cg_nd.parse_spans("top", &input_mix, opts, &mut b3).map_err(|b| *b);
    assert_eq!(vm, nd);
    assert_eq!(vm, unc);
    let mix_node = vm.unwrap();
    assert_eq!((mix_node.start, mix_node.end), (0, input_mix.len()));
}

#[test]
fn wave11b_r1_h1_arc_diag_snapshots_prevent_payload_clone_dos() {
    // Branch 0 commits and fails expecting a 16 KiB parameter string, populating
    // `committed_fail`. Branch 1 then executes 2,000 quantifier iterations (each
    // pushing an Alt frame that snapshots `SavedDiag`) before failing at `'z'`.
    // Without `Arc`, 2,000 snapshots of a 16 KiB payload would allocate >32 MiB.
    let big_param = "P".repeat(16 * 1024);
    let mut g = BTreeMap::new();
    g.insert(
        "fail_big".to_string(),
        Arc::new(RegexProgram::compile_with_params("'' :: $p", RegexFlags::default(), &["p"]).unwrap()),
    );
    g.insert(
        "top_ratchet".to_string(),
        Arc::new(
            RegexProgram::compile(
                &format!("<fail_big('{}')> || [ 'a' || 'b' ]+: 'z'", big_param),
                RegexFlags::default(),
            )
            .unwrap(),
        ),
    );
    g.insert(
        "top_compound".to_string(),
        Arc::new(
            RegexProgram::compile(
                &format!("<fail_big('{}')> || [ 'a' || 'b' ]+ 'z'", big_param),
                RegexFlags::default(),
            )
            .unwrap(),
        ),
    );

    let cg = CompiledGrammar::compile(g.clone()).unwrap();
    let cg_nd = cg.without_ltm_dfa();
    let input = "a".repeat(2_000);

    // 1. Tight 64 KiB cap across 2,000 ratchet quantifier iterations with Alt snapshots.
    let tight_opts = GrammarOptions {
        max_steps: 500_000,
        max_alloc_bytes: 64 * 1024,
        ..GrammarOptions::default()
    };
    let mut b1 = 500_000usize;
    let err1 = cg.parse_spans("top_ratchet", &input, tight_opts, &mut b1).unwrap_err();
    assert_eq!(err1.kind, ParseErrorKind::ParseError);
    assert!(err1.committed);
    assert_eq!(err1.offset, 0);
    assert_eq!(err1.expected.len(), 1);
    assert_eq!(err1.expected[0].len(), 16 * 1024 + 2);

    // 2. 2 MiB cap across 2,000 compound quantifier iterations (frames ~1 MiB vs >32 MiB
    //    if `committed_fail` were deep-cloned on every Alt snapshot).
    let comp_opts = GrammarOptions {
        max_steps: 1_000_000,
        max_alloc_bytes: 2 * 1024 * 1024,
        ..GrammarOptions::default()
    };
    let mut b2 = 1_000_000usize;
    let err2 = cg.parse_spans("top_compound", &input, comp_opts, &mut b2).unwrap_err();
    assert_eq!(err2.kind, ParseErrorKind::ParseError);
    assert!(err2.committed);
    assert_eq!(err2.expected.len(), 1);
    assert_eq!(err2.expected[0].len(), 16 * 1024 + 2);

    // 3. Verify exact 3-way parity across DFA, no-DFA, and uncompiled VM.
    let short_in = "a".repeat(32);
    let (mut bu, mut bc, mut bnd) = (200_000usize, 200_000usize, 200_000usize);
    let (unc, _) = parse_grammar_spans(&g, "top_compound", &short_in, comp_opts, &mut bu, false);
    let cmp = cg.parse_spans("top_compound", &short_in, comp_opts, &mut bc).map_err(|b| *b);
    let nd = cg_nd.parse_spans("top_compound", &short_in, comp_opts, &mut bnd).map_err(|b| *b);
    assert_eq!(cmp, nd);
    assert_eq!(cmp, unc);
    assert!(cmp.unwrap_err().committed);
}

#[test]
fn wave11b_r1_h2_commit_guard_count_o1_nested_compound_quantifiers() {
    // 1. Nested compound quantifier on 5,000 `'a'`s must hit `StepBudget` cleanly
    //    without O(N^2) `has_commit_guard_above` stack scanning.
    let mut g = BTreeMap::new();
    g.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("[ [ 'a' | 'aa' ]* ] ** 1..2 'z'", RegexFlags::default()).unwrap()),
    );
    let cg = CompiledGrammar::compile(g).unwrap();
    let input = "a".repeat(5_000);
    let opts = GrammarOptions {
        max_steps: 80_000,
        max_alloc_bytes: 2 * 1024 * 1024,
        ..GrammarOptions::default()
    };
    let mut b = 80_000usize;
    let err = cg.parse_spans("top", &input, opts, &mut b).unwrap_err();
    assert_eq!(err.kind, ParseErrorKind::StepBudget);
    assert_eq!(b, 0);

    // 2. Zero-progress quantifiers with an explicit `::` commit inside the body
    //    must preserve exact 3-way parity (disabling fast-forward when
    //    `commit_guard_count != entry_commit_guards`).
    for (pat, hay, expect_ok) in [
        ("[ '' :: 'a' | '' ] ** 2", "a", false),
        ("[ '' :: 'a' | '' ] ** 2", "", false),
        ("[ '' :: '' ] ** 3 'x'", "x", true),
        ("[ '' :: 'b' || '' ] ** 2..4 'x'", "x", false),
    ] {
        let mut gc = BTreeMap::new();
        gc.insert("top".to_string(), Arc::new(RegexProgram::compile(pat, RegexFlags::default()).unwrap()));
        let cgc = CompiledGrammar::compile(gc.clone()).unwrap();
        let cgc_nd = cgc.without_ltm_dfa();
        let (mut bv, mut bc, mut bnd) = (50_000usize, 50_000usize, 50_000usize);
        let (unc, _) = parse_grammar_spans(&gc, "top", hay, GrammarOptions::default(), &mut bv, false);
        let cmp = cgc.parse_spans("top", hay, GrammarOptions::default(), &mut bc).map_err(|b| *b);
        let nd = cgc_nd.parse_spans("top", hay, GrammarOptions::default(), &mut bnd).map_err(|b| *b);
        assert_eq!(cmp.is_ok(), expect_ok, "unexpected commit-quant outcome for `{pat}` on `{hay}`: {cmp:?}");
        assert_eq!(cmp, nd, "DFA vs no-DFA commit-quant parity failed for `{pat}` on `{hay}`");
        assert_eq!(cmp, unc, "compiled vs uncompiled commit-quant parity failed for `{pat}` on `{hay}`");
    }
}

#[test]
fn wave11b_r1_h5_diag_parity_single_survivor_and_ltm_first_set() {
    let d = RegexFlags::default();
    let opts = GrammarOptions::default();

    // Counterexample 1: Goal inside `&&` inside `|`
    {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("[ '(' ~ ')' 'x' && 'a' ] | 'z'", d).unwrap()),
        );
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bv, mut bc, mut bnd) = (100_000usize, 100_000usize, 100_000usize);
        let (unc, _) = parse_grammar_spans(&g, "top", "(y", opts, &mut bv, false);
        let cmp = cg.parse_spans("top", "(y", opts, &mut bc).map_err(|b| *b);
        let nd = cg_nd.parse_spans("top", "(y", opts, &mut bnd).map_err(|b| *b);
        assert_eq!(cmp, nd);
        assert_eq!(cmp, unc);
        assert!(!cmp.unwrap_err().committed, "Goal inside failed && must not leak committed goal_fail");
    }

    // Counterexample 2: Subrule `:::` / `::` inside `&&` inside `|`
    for sub_pat in ["'c' ::: '1'", "'c' :: '1'"] {
        let mut g = BTreeMap::new();
        g.insert("sub".to_string(), Arc::new(RegexProgram::compile(sub_pat, d).unwrap()));
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("[ <sub> && 'c2' ] | 'z'", d).unwrap()),
        );
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bv, mut bc, mut bnd) = (100_000usize, 100_000usize, 100_000usize);
        let (unc, _) = parse_grammar_spans(&g, "top", "c3", opts, &mut bv, false);
        let cmp = cg.parse_spans("top", "c3", opts, &mut bc).map_err(|b| *b);
        let nd = cg_nd.parse_spans("top", "c3", opts, &mut bnd).map_err(|b| *b);
        assert_eq!(cmp, nd);
        assert_eq!(cmp, unc);
        assert!(!cmp.unwrap_err().committed, "subrule cut inside failed && must not leak committed_fail");
    }

    // Counterexample 3: ProtoDispatch `:sym` cut inside `&&`
    {
        let mut g = BTreeMap::new();
        g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", d).unwrap()));
        g.insert("tok:sym<x>".to_string(), Arc::new(RegexProgram::compile("'x' ::: '1' && 'x2'", d).unwrap()));
        g.insert("tok:sym<y>".to_string(), Arc::new(RegexProgram::compile("'y'", d).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bv, mut bc, mut bnd) = (100_000usize, 100_000usize, 100_000usize);
        let (unc, _) = parse_grammar_spans(&g, "tok", "x3", opts, &mut bv, false);
        let cmp = cg.parse_spans("tok", "x3", opts, &mut bc).map_err(|b| *b);
        let nd = cg_nd.parse_spans("tok", "x3", opts, &mut bnd).map_err(|b| *b);
        assert_eq!(cmp, nd);
        assert_eq!(cmp, unc);
        assert!(!cmp.unwrap_err().committed, "ProtoDispatch :sym cut inside failed && must not leak committed_fail");
    }

    // Counterexample 4: `<a> | <b>` and `<tok> | 'baz'` expected tokens on total miss
    {
        let mut g = BTreeMap::new();
        g.insert("a".to_string(), Arc::new(RegexProgram::compile("'foo'", d).unwrap()));
        g.insert("b".to_string(), Arc::new(RegexProgram::compile("'bar'", d).unwrap()));
        g.insert("top".to_string(), Arc::new(RegexProgram::compile("<a> | <b>", d).unwrap()));
        g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", d).unwrap()));
        g.insert("tok:sym<a>".to_string(), Arc::new(RegexProgram::compile("'foo'", d).unwrap()));
        g.insert("tok:sym<b>".to_string(), Arc::new(RegexProgram::compile("'bar'", d).unwrap()));
        g.insert("proto_top".to_string(), Arc::new(RegexProgram::compile("<tok> | 'baz'", d).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();

        for start in ["top", "proto_top"] {
            let (mut bv, mut bc, mut bnd) = (100_000usize, 100_000usize, 100_000usize);
            let (unc, _) = parse_grammar_spans(&g, start, "zzz", opts, &mut bv, false);
            let cmp = cg.parse_spans(start, "zzz", opts, &mut bc).map_err(|b| *b);
            let nd = cg_nd.parse_spans(start, "zzz", opts, &mut bnd).map_err(|b| *b);
            assert_eq!(cmp, nd, "DFA vs no-DFA expected tokens diverged on `{start}`");
            assert_eq!(cmp, unc, "compiled vs uncompiled expected tokens diverged on `{start}`");
            let err = cmp.unwrap_err();
            assert!(err.expected.contains(&"'foo'".to_string()));
            assert!(err.expected.contains(&"'bar'".to_string()));
        }
    }
}

#[test]
fn wave11b_r1_m1_m2_m3_m4_hardening_regressions() {
    let d = RegexFlags::default();

    // [M1] Streaming bounded `eval_goal_desc` on a 32 KiB captured backref inside a
    // Goal sequence must not allocate 32 KiB when formatting the closing-goal label.
    {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("(<alpha>+:) '(' ~ [ $0 ')' ] 'ok'", d).unwrap()),
        );
        let cg = CompiledGrammar::compile(g).unwrap();
        let big_input = format!("{}(ok_missing", "a".repeat(32 * 1024));
        let opts = GrammarOptions {
            max_steps: 500_000,
            max_alloc_bytes: 8 * 1024,
            ..GrammarOptions::default()
        };
        let mut b = 500_000usize;
        let err = cg.parse_spans("top", &big_input, opts, &mut b).unwrap_err();
        assert_eq!(err.kind, ParseErrorKind::ParseError);
        assert!(err.committed);
        assert!(err.message.contains("'aaaaaaaaaaaaaaaaaaaaaaaa...'"), "got: {}", err.message);
    }

    // [M2] Standalone RegexProgram bounded entry points enforce `max_alloc_bytes`
    // during temporary BytecodeModule compilation.
    {
        let mut big_pat = String::new();
        for i in 0..800 {
            if i > 0 {
                big_pat.push_str(" | ");
            }
            big_pat.push_str(&format!("'k{}'", i));
        }
        let rx = RegexProgram::compile(&big_pat, d).unwrap();
        let mut b = 500_000usize;
        assert_eq!(
            rx.match_at_bounded("k0", 0, &mut b, 256),
            Err(RegexRuntimeError::OutputLimitExceeded(256))
        );
        assert_eq!(
            rx.find_from_bounded("k0", 0, &mut b, 256),
            Err(RegexRuntimeError::OutputLimitExceeded(256))
        );
        assert_eq!(
            rx.find_all_bounded("k0", &mut b, 256),
            Err(RegexRuntimeError::OutputLimitExceeded(256))
        );
        assert_eq!(
            rx.replace_all_bounded("k0", "x", &mut b, 256),
            Err(RegexRuntimeError::OutputLimitExceeded(256))
        );
    }

    // [M3] Hard `MAX_SUB_VM_DEPTH = 128` cap protects native Rust stack even when
    // host configures `max_depth: 100_000` on recursive lookbehind / LTM lookahead.
    {
        let opts_huge_depth = GrammarOptions {
            max_depth: 100_000,
            max_steps: 500_000,
            max_alloc_bytes: 16 * 1024 * 1024,
            ..GrammarOptions::default()
        };

        let mut g_lb = BTreeMap::new();
        g_lb.insert("r".to_string(), Arc::new(RegexProgram::compile("'a' <?after <r>>", d).unwrap()));
        let cg_lb = CompiledGrammar::compile(g_lb).unwrap();
        let mut b_lb = 500_000usize;
        let err_lb = cg_lb.parse_spans("r", "a", opts_huge_depth, &mut b_lb).unwrap_err();
        assert_eq!(err_lb.kind, ParseErrorKind::MaxDepth);

        let mut g_la = BTreeMap::new();
        g_la.insert(
            "r".to_string(),
            Arc::new(RegexProgram::compile("[ <?before 'a' <r>> 'a' ] | 'b'", d).unwrap()),
        );
        let cg_la = CompiledGrammar::compile(g_la).unwrap();
        let deep_a = "a".repeat(300);
        let mut b_la = 500_000usize;
        let err_la = cg_la.parse_spans("r", &deep_a, opts_huge_depth, &mut b_la).unwrap_err();
        assert_eq!(err_la.kind, ParseErrorKind::MaxDepth);
    }

    // [M4] Eliminate phantom 64 B `exec_commit` charge when `!DIAG` (`scan_highlights`):
    // 500 commits in a highlight scan under a 16 KiB alloc budget must succeed cleanly.
    {
        let tok = RegexFlags {
            ratchet: true,
            ..d
        };
        let mut g = BTreeMap::new();
        g.insert("tok".to_string(), Arc::new(RegexProgram::compile("'a' :: 'b'", tok).unwrap()));
        let cg = CompiledGrammar::compile(g).unwrap();
        let tok_id = cg.rule_id("tok").unwrap();
        let line = "ab".repeat(500);
        let opts = GrammarOptions {
            max_steps: 200_000,
            // 500 HighlightSpans = 12,000 B. With the old 64 B phantom commit charge,
            // 500 * 64 = 32,000 B would fail with OutputLimitExceeded(16384).
            max_alloc_bytes: 16 * 1024,
            ..GrammarOptions::default()
        };
        let mut b = 200_000usize;
        let scan = cg
            .scan_highlights(tok_id, &line, 0, line.len(), SliceContext::full_document(), opts, &mut b)
            .unwrap();
        assert!(scan.truncated_by.is_none(), "unexpected truncation: {:?}", scan.truncated_by);
        assert_eq!(scan.spans.len(), 500);
    }
}

#[test]
fn wave11b_r1_m5_trace_capture_rewind_parity_goal_and_conj() {
    let d = RegexFlags::default();
    let opts = GrammarOptions {
        max_steps: 200_000,
        max_alloc_bytes: 2 * 1024 * 1024,
        ..GrammarOptions::default()
    };

    // 1. GoalInInner must rewind failed inner captures before emitting `missing closing`.
    let mut g_goal = BTreeMap::new();
    g_goal.insert("top".to_string(), Arc::new(RegexProgram::compile("'[' ~ ']' <sub>", d).unwrap()));
    g_goal.insert("sub".to_string(), Arc::new(RegexProgram::compile("<digit>+", d).unwrap()));
    let cg_goal = CompiledGrammar::compile(g_goal.clone()).unwrap();
    let cg_goal_nd = cg_goal.without_ltm_dfa();
    let (mut b_unc, mut b_cmp, mut b_nd) = (200_000usize, 200_000usize, 200_000usize);
    let (res_unc, tr_unc) = parse_grammar_spans(&g_goal, "top", "[12345", opts, &mut b_unc, true);
    let (res_cmp, tr_cmp) = cg_goal.parse_spans_traced("top", "[12345", opts, &mut b_cmp, true);
    let (res_nd, tr_nd) = cg_goal_nd.parse_spans_traced("top", "[12345", opts, &mut b_nd, true);
    let res_cmp = res_cmp.map_err(|b| *b);
    let res_nd = res_nd.map_err(|b| *b);
    assert_eq!(res_cmp, res_nd);
    assert_eq!(res_cmp, res_unc);
    assert!(res_cmp.unwrap_err().committed);
    assert_eq!(tr_cmp, tr_nd);
    assert_eq!(tr_cmp, tr_unc);
    assert!(tr_cmp
        .iter()
        .any(|e| e.kind == TraceEventKind::Goal && e.detail.contains("missing closing") && e.captures.is_empty()));

    // 2. ConjExact must rewind failed branch captures before emitting `rejected span`.
    let mut g_conj = BTreeMap::new();
    g_conj.insert("top".to_string(), Arc::new(RegexProgram::compile("'123456' && <sub>", d).unwrap()));
    g_conj.insert("sub".to_string(), Arc::new(RegexProgram::compile("<digit> ** 5", d).unwrap()));
    let cg_conj = CompiledGrammar::compile(g_conj.clone()).unwrap();
    let cg_conj_nd = cg_conj.without_ltm_dfa();
    let (mut b_unc2, mut b_cmp2, mut b_nd2) = (200_000usize, 200_000usize, 200_000usize);
    let (res_unc2, tr_unc2) = parse_grammar_spans(&g_conj, "top", "123456", opts, &mut b_unc2, true);
    let (res_cmp2, tr_cmp2) = cg_conj.parse_spans_traced("top", "123456", opts, &mut b_cmp2, true);
    let (res_nd2, tr_nd2) = cg_conj_nd.parse_spans_traced("top", "123456", opts, &mut b_nd2, true);
    let res_cmp2 = res_cmp2.map_err(|b| *b);
    let res_nd2 = res_nd2.map_err(|b| *b);
    assert_eq!(res_cmp2, res_nd2);
    assert_eq!(res_cmp2, res_unc2);
    assert!(res_cmp2.is_err());
    assert_eq!(tr_cmp2, tr_nd2);
    assert_eq!(tr_cmp2, tr_unc2);
    assert!(tr_cmp2
        .iter()
        .any(|e| e.kind == TraceEventKind::Backtrack && e.detail.contains("rejected span") && e.captures.is_empty()));

    // 3. Ratchet quantifier failing inside ConjExact must also rewind before `rejected span`
    //    (DFA, no-DFA, and uncompiled VM parity with clean empty captures).
    let tok = RegexFlags {
        ratchet: true,
        ..d
    };
    let mut g_conj_r = BTreeMap::new();
    g_conj_r.insert("top".to_string(), Arc::new(RegexProgram::compile(" & <sub>+ % ','", tok).unwrap()));
    g_conj_r.insert("sub".to_string(), Arc::new(RegexProgram::compile("<alpha>+ | <digit>+", tok).unwrap()));
    let cg_conj_r = CompiledGrammar::compile(g_conj_r.clone()).unwrap();
    let cg_conj_r_nd = cg_conj_r.without_ltm_dfa();
    let (mut b_unc3, mut b_cmp3, mut b_nd3) = (200_000usize, 200_000usize, 200_000usize);
    let (res_unc3, tr_unc3) = parse_grammar_spans(&g_conj_r, "top", "a,1,b,2", opts, &mut b_unc3, true);
    let (res_cmp3, tr_cmp3) = cg_conj_r.parse_spans_traced("top", "a,1,b,2", opts, &mut b_cmp3, true);
    let (res_nd3, tr_nd3) = cg_conj_r_nd.parse_spans_traced("top", "a,1,b,2", opts, &mut b_nd3, true);
    let res_cmp3 = res_cmp3.map_err(|b| *b);
    assert_eq!(res_cmp3, res_nd3.map_err(|b| *b));
    assert_eq!(res_cmp3, res_unc3);
    assert_eq!(tr_cmp3, tr_nd3);
    assert_eq!(tr_cmp3, tr_unc3);
    assert!(tr_cmp3
        .iter()
        .any(|e| e.kind == TraceEventKind::Backtrack && e.detail.contains("rejected span") && e.captures.is_empty()));
}

#[test]
fn wave11b_r2_a_h1_arc_furthest_expected_conj_driver_nonzero_trace() {
    let d = RegexFlags::default();
    let big_param = "P".repeat(32 * 1024);

    // Branch 0 records a 32 KiB expected string in `furthest_expected` at offset 0.
    // Branch 1 executes 500 ratchet iterations of `[ <alpha> & 'a' ]` (where branch 1
    // `'a'` beats `<alpha>` on literal prefix so `driver_idx == 1 != 0`, pushing
    // `ConjDriverNonZero` and snapshotting `SavedFullDiag` + `pre_driver_furthest`
    // on every iteration with `TRACE = true`) before failing at `'z'`.
    // Without `Arc<Vec<String>>`, 500 * 2 * 32 KiB = 32 MiB would blow a 512 KiB cap.
    let mut g = BTreeMap::new();
    g.insert(
        "fail_big".to_string(),
        Arc::new(RegexProgram::compile_with_params("$p", d, &["p"]).unwrap()),
    );
    g.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(
                &format!("<fail_big('{}')> || [ <alpha> & 'a' ]+: 'z'", big_param),
                d,
            )
            .unwrap(),
        ),
    );
    let cg = CompiledGrammar::compile(g.clone()).unwrap();

    let input_500 = "a".repeat(500);
    let tight_opts = GrammarOptions {
        max_steps: 500_000,
        max_alloc_bytes: 512 * 1024,
        ..GrammarOptions::default()
    };
    let mut b_tr = 500_000usize;
    let (res_tr, trace) = cg.parse_spans_traced("top", &input_500, tight_opts, &mut b_tr, true);
    let err = res_tr.unwrap_err();
    assert_eq!(err.kind, ParseErrorKind::ParseError);
    assert_eq!(err.offset, 500);
    assert_eq!(err.expected, alloc::vec!["<alpha>".to_string(), "'z'".to_string()]);
    assert!(
        trace
            .iter()
            .filter(|e| e.kind == TraceEventKind::Conj && e.detail.contains("driver #1"))
            .count()
            == 500
    );

    // Also exercise `ConjDriverNonZero` trace replay when driver #1 fails after
    // matching `furthest_expected` at offset 0 (preserving `pre_driver_furthest`).
    let mut g_replay = BTreeMap::new();
    g_replay.insert(
        "fail_big".to_string(),
        Arc::new(RegexProgram::compile_with_params("$p", d, &["p"]).unwrap()),
    );
    g_replay.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(
                &format!(
                    "<fail_big('{}')> || [ <alpha>+ & [ 'a' 'b' ] ] || 'z'",
                    big_param
                ),
                d,
            )
            .unwrap(),
        ),
    );
    let cg_replay = CompiledGrammar::compile(g_replay.clone()).unwrap();
    let cg_replay_nd = cg_replay.without_ltm_dfa();
    let (mut bv, mut bc, mut bnd) = (200_000usize, 200_000usize, 200_000usize);
    let (unc_r, unc_t) = parse_grammar_spans(&g_replay, "top", "ax", tight_opts, &mut bv, true);
    let (cmp_r, cmp_t) = cg_replay.parse_spans_traced("top", "ax", tight_opts, &mut bc, true);
    let (nd_r, nd_t) = cg_replay_nd.parse_spans_traced("top", "ax", tight_opts, &mut bnd, true);
    let cmp_r = cmp_r.map_err(|b| *b);
    assert_eq!(cmp_r, nd_r.map_err(|b| *b));
    assert_eq!(cmp_r, unc_r);
    assert_eq!(cmp_t, nd_t);
    assert_eq!(cmp_t, unc_t);
    assert!(cmp_r.is_err());

    // Pre-charging large `rule_name.len()` and `MatchParam` `lit.len()` must enforce
    // tight `max_alloc_bytes` before allocating formatted expected strings.
    let huge_rule_name = "r".repeat(8 * 1024);
    let mut g_name = BTreeMap::new();
    g_name.insert(
        huge_rule_name.clone(),
        Arc::new(RegexProgram::compile("<!before 'x'> 'y'", d).unwrap()),
    );
    g_name.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile(&format!("<{}>", huge_rule_name), d).unwrap()),
    );
    let cg_name = CompiledGrammar::compile(g_name).unwrap();
    let tiny_opts = GrammarOptions {
        max_steps: 50_000,
        max_alloc_bytes: 1024,
        ..GrammarOptions::default()
    };
    let mut b_name = 50_000usize;
    let err_name = cg_name.parse_spans("top", "x", tiny_opts, &mut b_name).unwrap_err();
    assert_eq!(err_name.kind, ParseErrorKind::OutputLimit);

    // Allow `eval_param_frame` (32 KiB) to succeed so `Op::MatchParam` itself must
    // pre-charge `lit.len()` (32 KiB) and trigger `OutputLimit` under a 40 KiB cap.
    let param_opts = GrammarOptions {
        max_steps: 50_000,
        max_alloc_bytes: 40 * 1024,
        ..GrammarOptions::default()
    };
    let mut b_param = 50_000usize;
    let err_param = cg.parse_spans("top", "x", param_opts, &mut b_param).unwrap_err();
    assert_eq!(err_param.kind, ParseErrorKind::OutputLimit);
}

#[test]
fn wave11b_r2_b_m1_lookahead_pool_and_find_standalone_alloc_reset() {
    let d = RegexFlags::default();
    let ratchet = RegexFlags { ratchet: true, ..d };

    // 1. Standalone forward search with lookahead over 250+ failing offsets under 16 KiB.
    let hay = format!("{}az", "a".repeat(250));
    let rx_miss = RegexProgram::compile("<?before 'a'> 'z'", d).unwrap();
    let mut b_vm = 200_000usize;
    assert_eq!(rx_miss.find_first_bounded(&hay, &mut b_vm, 16 * 1024), Ok(None));

    let rx_hit = RegexProgram::compile("<?before 'a'> 'a' 'z'", d).unwrap();
    let mut b_vm2 = 200_000usize;
    let hit_vm = rx_hit.find_first_bounded(&hay, &mut b_vm2, 16 * 1024).unwrap();
    assert_eq!(hit_vm.as_ref().map(|m| (m.start, m.end)), Some((250, 252)));

    // Also verify `find_standalone_from` resets transient boxed-frame usage across
    // failing offsets so non-pooled constructs (such as Goal) stay under 16 KiB.
    let parens = format!("{}z", "(".repeat(250));
    let rx_goal = RegexProgram::compile("'(' ~ ')' 'z'", d).unwrap();
    let mut b_goal = 200_000usize;
    assert_eq!(rx_goal.find_first_bounded(&parens, &mut b_goal, 16 * 1024), Ok(None));

    // 2. 500-char `'/*' [ <!before '*/'> . ]* '*/'` block comment under 32 KiB in both
    //    default greedy mode and ratchet mode.
    let comment = format!("/*{}*/", "x".repeat(500));
    for flags in [d, ratchet] {
        let mut g = BTreeMap::new();
        g.insert(
            "comment".to_string(),
            Arc::new(RegexProgram::compile("'/*' [ <!before '*/'> . ]* '*/'", flags).unwrap()),
        );
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let opts = GrammarOptions {
            max_steps: 200_000,
            max_alloc_bytes: 32 * 1024,
            ..GrammarOptions::default()
        };
        let mut b_cg = 200_000usize;
        let node = cg
            .parse_spans("comment", &comment, opts, &mut b_cg)
            .expect("500-char block comment must fit within 32 KiB");
        assert_eq!((node.start, node.end), (0, comment.len()));

        let cid = cg.rule_id("comment").unwrap();
        let mut b_sc = 200_000usize;
        let scan = cg
            .scan_highlights(cid, &comment, 0, comment.len(), SliceContext::full_document(), opts, &mut b_sc)
            .unwrap();
        assert!(scan.truncated_by.is_none());
        assert_eq!(scan.spans.len(), 1);
        assert_eq!((scan.spans[0].start, scan.spans[0].end), (0, comment.len()));

        let rx = RegexProgram::compile("'/*' [ <!before '*/'> . ]* '*/'", flags).unwrap();
        let mut b_rx = 200_000usize;
        let m = rx
            .find_first_bounded(&comment, &mut b_rx, 32 * 1024)
            .expect("standalone 500-char block comment must fit within 32 KiB")
            .unwrap();
        assert_eq!((m.start, m.end), (0, comment.len()));
    }
}

#[test]
fn wave11b_r2_a_m1_partial_survivor_diag_fallback_expected_parity() {
    let d = RegexFlags::default();
    let opts = GrammarOptions::default();

    let assert_all_three_match = |g: &BTreeMap<String, Arc<RegexProgram>>,
                                  start: &str,
                                  input: &str,
                                  want_expected: &[&str]| {
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bu, mut bc, mut bnd, mut bct, mut bndt) =
            (100_000usize, 100_000usize, 100_000usize, 100_000usize, 100_000usize);
        let (unc_res, unc_tr) = parse_grammar_spans(g, start, input, opts, &mut bu, true);
        let cmp_res = cg.parse_spans(start, input, opts, &mut bc).map_err(|b| *b);
        let nd_res = cg_nd.parse_spans(start, input, opts, &mut bnd).map_err(|b| *b);
        let (cmp_t_res, cmp_tr) = cg.parse_spans_traced(start, input, opts, &mut bct, true);
        let (nd_t_res, nd_tr) = cg_nd.parse_spans_traced(start, input, opts, &mut bndt, true);
        let cmp_t_res = cmp_t_res.map_err(|b| *b);
        let nd_t_res = nd_t_res.map_err(|b| *b);

        assert_eq!(cmp_res, nd_res, "DFA vs no-DFA diverged on `{start}` / `{input}`");
        assert_eq!(cmp_res, unc_res, "CompiledGrammar vs uncompiled diverged on `{start}` / `{input}`");
        assert_eq!(cmp_t_res, unc_res, "CompiledGrammar traced diverged on `{start}` / `{input}`");
        assert_eq!(nd_t_res, unc_res, "CompiledGrammar(no-DFA) traced diverged on `{start}` / `{input}`");
        assert_eq!(cmp_tr, nd_tr, "DFA vs no-DFA trace diverged on `{start}` / `{input}`");
        assert_eq!(cmp_tr, unc_tr, "compiled vs uncompiled trace diverged on `{start}` / `{input}`");

        let err = cmp_res.unwrap_err();
        let expected_owned: alloc::vec::Vec<String> =
            want_expected.iter().map(|s| s.to_string()).collect();
        assert_eq!(err.expected, expected_owned, "expected tokens mismatch on `{start}` / `{input}`");
    };

    // 1. Flat alternation with partial FirstSet survivor (both leading and middle survivor).
    {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile("'foo' | 'bar' | 'baz'", d).unwrap()));
        assert_all_three_match(&g, "top", "fx", &["'foo'", "'bar'", "'baz'"]);
    }
    {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile("'bar' | 'foo' | 'baz'", d).unwrap()));
        assert_all_three_match(&g, "top", "fx", &["'bar'", "'foo'", "'baz'"]);
    }

    // 2. ProtoDispatch `:sym` with partial FirstSet survivor (both orders).
    {
        let mut g = BTreeMap::new();
        g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", d).unwrap()));
        g.insert("tok:sym<a>".to_string(), Arc::new(RegexProgram::compile("'foo'", d).unwrap()));
        g.insert("tok:sym<b>".to_string(), Arc::new(RegexProgram::compile("'bar'", d).unwrap()));
        assert_all_three_match(&g, "tok", "fx", &["'foo'", "'bar'"]);
    }
    {
        let mut g = BTreeMap::new();
        g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", d).unwrap()));
        g.insert("tok:sym<a>".to_string(), Arc::new(RegexProgram::compile("'bar'", d).unwrap()));
        g.insert("tok:sym<b>".to_string(), Arc::new(RegexProgram::compile("'foo'", d).unwrap()));
        assert_all_three_match(&g, "tok", "fx", &["'bar'", "'foo'"]);
    }

    // 3. Nested `AltLongest` inside `step_probe_seq` on `"afx"`.
    {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("'a' [ 'foo' | 'bar' ] | 'z'", d).unwrap()),
        );
        assert_all_three_match(&g, "top", "afx", &["'foo'", "'bar'"]);
    }
    {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("'a' [ 'bar' | 'foo' ] | 'z'", d).unwrap()),
        );
        assert_all_three_match(&g, "top", "afx", &["'bar'", "'foo'"]);
    }

    // 4. Wide (>64-branch) alternation exercising `filter_by_first_vec` fallback.
    {
        let mut pat = String::from("'bar'");
        for i in 0..64 {
            pat.push_str(&format!(" | 'z{}'", i));
        }
        pat.push_str(" | 'foo'");
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(&pat, d).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bu, mut bc, mut bnd) = (100_000usize, 100_000usize, 100_000usize);
        let (unc_res, _) = parse_grammar_spans(&g, "top", "fx", opts, &mut bu, false);
        let cmp_res = cg.parse_spans("top", "fx", opts, &mut bc).map_err(|b| *b);
        let nd_res = cg_nd.parse_spans("top", "fx", opts, &mut bnd).map_err(|b| *b);
        assert_eq!(cmp_res, nd_res);
        assert_eq!(cmp_res, unc_res);
        let wide_err = cmp_res.unwrap_err();
        assert_eq!(wide_err.kind, ParseErrorKind::ParseError);
        assert!(wide_err.expected.contains(&"'bar'".to_string()));
    }

    // 5. Skipped conjunction branch whose FirstSet intersection excludes `input[pos]`
    //    yet whose first conjunct advances past `pos` (discovered by 2M release soak).
    {
        let ratchet = RegexFlags { ratchet: true, ..d };
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(r#"^^ <-[\n]>'k' $$ | . 'ec' & 'on'"#, ratchet).unwrap()),
        );
        assert_all_three_match(&g, "top", "$0", &["'k'", "'ec'"]);
    }
}

#[test]
fn wave11b_r2_a_l1_named_cap_undo_end_clears_alias_on_backtrack() {
    let d = RegexFlags::default();
    let opts = GrammarOptions::default();

    let mut g = BTreeMap::new();
    g.insert("a".to_string(), Arc::new(RegexProgram::compile("'a'", d).unwrap()));
    g.insert("b".to_string(), Arc::new(RegexProgram::compile("'b'", d).unwrap()));
    g.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile(
                "$<outer>=( $<inner>=( <a> [ '' | '1' ] ) [ '2' | '1' '2' ] ) | $<alt>=( <a> '1' <b> )",
                d,
            )
            .unwrap(),
        ),
    );
    let cg = CompiledGrammar::compile(g.clone()).unwrap();
    let cg_nd = cg.without_ltm_dfa();

    for (input, expect_end) in [("a12", 3), ("a2", 2), ("a1b", 3)] {
        let (mut bu, mut bc, mut bnd) = (100_000usize, 100_000usize, 100_000usize);
        let (unc_res, unc_tr) = parse_grammar_spans(&g, "top", input, opts, &mut bu, true);
        let (cmp_res, cmp_tr) = cg.parse_spans_traced("top", input, opts, &mut bc, true);
        let (nd_res, nd_tr) = cg_nd.parse_spans_traced("top", input, opts, &mut bnd, true);
        let cmp_res = cmp_res.map_err(|b| *b);
        assert_eq!(cmp_res, nd_res.map_err(|b| *b), "DFA vs no-DFA mismatch on `{input}`");
        assert_eq!(cmp_res, unc_res, "compiled vs uncompiled mismatch on `{input}`");
        assert_eq!(cmp_tr, nd_tr, "DFA vs no-DFA trace mismatch on `{input}`");
        assert_eq!(cmp_tr, unc_tr, "compiled vs uncompiled trace mismatch on `{input}`");
        let node = cmp_res.unwrap();
        assert_eq!((node.start, node.end), (0, expect_end));
        if input == "a1b" {
            assert!(node.captures.contains_key("alt"));
            assert!(!node.captures.contains_key("outer"));
            assert!(!node.captures.contains_key("inner"));
        } else {
            assert!(node.captures.contains_key("outer"));
            assert!(node.captures.contains_key("inner"));
        }
    }
}

#[test]
fn wave11b_r3_a_h1_named_cap_undo_end_after_conj_split_trail() {
    let d = RegexFlags::default();
    let opts = GrammarOptions::default();

    let cases = [
        ("cut_in_conj_branch0", "[ 'aa' :: 'z' ] & [ $<x>=<foo> $<y>=<foo> ]", "aa", false),
        ("ratchet_conj_in_k_abort", ":r [ [ 'a'+ ] & [ $<x>=<foo> $<y>=<foo> ] ] 'z'", "aa", false),
        ("nested_named_cap_in_driver", "[ 'aa' :: 'z' ] & [ $<outer>=[ $<inner>=<foo> <foo> ] ]", "aa", false),
        (
            "outer_alias_preserved_across_conj_split",
            "[ $<pre>=<foo> [ [ 'aa' :: 'z' ] & [ $<x>=<foo> $<y>=<foo> ] ] ] | [ <foo> 'aa' ]",
            "aaa",
            false,
        ),
        (
            "outer_alias_cleared_on_backtrack_after_ratchet_conj_abort",
            ":r [ $<pre>=<foo> [ [ 'a'+ ] & [ $<x>=<foo> $<y>=<foo> ] ] 'z' ] || [ <foo> 'aa' ]",
            "aaa",
            true,
        ),
    ];

    for (label, top_pat, input, expect_ok) in cases {
        let mut g = BTreeMap::new();
        g.insert("foo".to_string(), Arc::new(RegexProgram::compile("'a'", d).unwrap()));
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile_with_inline_adverbs(top_pat).unwrap()),
        );
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();

        let (mut bu, mut bc, mut bnd, mut bct, mut bndt) =
            (100_000usize, 100_000usize, 100_000usize, 100_000usize, 100_000usize);
        let (unc_res, unc_tr) = parse_grammar_spans(&g, "top", input, opts, &mut bu, true);
        let cmp_res = cg.parse_spans("top", input, opts, &mut bc).map_err(|b| *b);
        let nd_res = cg_nd.parse_spans("top", input, opts, &mut bnd).map_err(|b| *b);
        let (cmp_t_res, cmp_tr) = cg.parse_spans_traced("top", input, opts, &mut bct, true);
        let (nd_t_res, nd_tr) = cg_nd.parse_spans_traced("top", input, opts, &mut bndt, true);
        let cmp_t_res = cmp_t_res.map_err(|b| *b);
        let nd_t_res = nd_t_res.map_err(|b| *b);

        assert_eq!(cmp_res.is_ok(), expect_ok, "{label}: unexpected outcome: {cmp_res:?}");
        assert!(
            cmp_tr.iter().any(|e| e.kind == TraceEventKind::Conj && e.detail.contains("driver #1")),
            "{label}: expected non-zero conj driver #1 in trace, got {cmp_tr:?}"
        );
        assert_eq!(cmp_res, nd_res, "{label}: DFA vs no-DFA mismatch");
        assert_eq!(cmp_res, unc_res, "{label}: compiled vs uncompiled mismatch");
        assert_eq!(cmp_t_res, unc_res, "{label}: compiled traced VM mismatch");
        assert_eq!(nd_t_res, unc_res, "{label}: no-DFA traced VM mismatch");
        assert_eq!(cmp_tr, nd_tr, "{label}: DFA vs no-DFA trace mismatch");
        assert_eq!(cmp_tr, unc_tr, "{label}: compiled vs uncompiled trace mismatch");
    }
}

#[test]
fn flatten_non_overlapping_3tier_matches_reference_sweep_and_call_order() {
    use alloc::vec::Vec;

    fn ref_flatten<F>(
        spans: &[HighlightSpan],
        mut resolve_scope: F,
    ) -> Vec<(u32, core::ops::Range<usize>)>
    where
        F: FnMut(RuleId) -> Option<u32>,
    {
        let mut mapped: Vec<(usize, usize, u16, usize, u32)> = Vec::new();
        for (order, sp) in spans.iter().enumerate() {
            if sp.start >= sp.end {
                continue;
            }
            if let Some(scope) = resolve_scope(sp.rule_id) {
                mapped.push((sp.start, sp.end, sp.depth, order, scope));
            }
        }
        if mapped.is_empty() {
            return Vec::new();
        }
        let mut events: Vec<(usize, bool, usize)> = Vec::with_capacity(mapped.len() * 2);
        for (idx, &(s, e, _, _, _)) in mapped.iter().enumerate() {
            events.push((s, true, idx));
            events.push((e, false, idx));
        }
        events.sort_unstable_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.1.cmp(&b.1))
                .then_with(|| a.2.cmp(&b.2))
        });
        let mut active: Vec<usize> = Vec::new();
        let mut out: Vec<(u32, core::ops::Range<usize>)> = Vec::new();
        let mut prev_pos = events[0].0;
        let mut ev_idx = 0usize;
        while ev_idx < events.len() {
            let cur_pos = events[ev_idx].0;
            if cur_pos > prev_pos && !active.is_empty() {
                let mut best_idx = active[0];
                let mut best = mapped[best_idx];
                for &cand_idx in &active[1..] {
                    let cand = mapped[cand_idx];
                    let better = cand.2 > best.2
                        || (cand.2 == best.2
                            && ((cand.1 - cand.0) < (best.1 - best.0)
                                || ((cand.1 - cand.0) == (best.1 - best.0) && cand.3 > best.3)));
                    if better {
                        best_idx = cand_idx;
                        best = cand;
                    }
                }
                let scope = mapped[best_idx].4;
                if let Some(last) = out.last_mut() {
                    if last.0 == scope && last.1.end == prev_pos {
                        last.1.end = cur_pos;
                    } else {
                        out.push((scope, prev_pos..cur_pos));
                    }
                } else {
                    out.push((scope, prev_pos..cur_pos));
                }
            }
            while ev_idx < events.len() && events[ev_idx].0 == cur_pos {
                let (_, is_start, idx) = events[ev_idx];
                if is_start {
                    active.push(idx);
                } else if let Some(pos) = active.iter().position(|&x| x == idx) {
                    active.swap_remove(pos);
                }
                ev_idx += 1;
            }
            prev_pos = cur_pos;
        }
        out
    }

    let mk = |rule: u32, depth: u16, start: usize, end: usize| HighlightSpan {
        rule_id: RuleId(rule),
        depth,
        start,
        end,
    };

    let check = |label: &str, spans: &[HighlightSpan]| {
        let mut calls_actual = Vec::new();
        let actual = flatten_non_overlapping(spans, |rid| {
            calls_actual.push(rid);
            if rid.0 == 99 { None } else { Some(rid.0) }
        });
        let mut calls_ref = Vec::new();
        let expected = ref_flatten(spans, |rid| {
            calls_ref.push(rid);
            if rid.0 == 99 { None } else { Some(rid.0) }
        });
        assert_eq!(calls_actual, calls_ref, "{label}: resolve_scope call order mismatch");
        assert_eq!(actual, expected, "{label}: flattened output mismatch");
        let mut prev: Option<(u32, usize)> = None;
        for (sc, r) in &actual {
            assert!(r.start < r.end, "{label}: empty range {r:?}");
            if let Some((ps, pe)) = prev {
                assert!(r.start >= pe, "{label}: overlapping ranges");
                assert!(ps != *sc || r.start > pe, "{label}: uncoalesced adjacent same scope");
            }
            prev = Some((*sc, r.end));
        }
    };

    // 1. Edge cases: empty, zero-length, reversed, None-mapped.
    check("empty", &[]);
    check("zero_and_none", &[mk(1, 0, 3, 3), mk(2, 0, 5, 2), mk(99, 0, 0, 4)]);

    // 2. Tier 1: strictly disjoint + exact-same-range shadow dedup + coalescing.
    check(
        "tier1_disjoint_shadow_coalesce",
        &[
            mk(1, 1, 0, 4),
            mk(99, 0, 0, 4),
            mk(2, 0, 0, 4),
            mk(1, 1, 4, 8),
            mk(3, 1, 8, 12),
            mk(4, 1, 8, 12),
            mk(5, 2, 8, 12),
            mk(6, 1, 8, 12),
        ],
    );

    // 3. Tier 1 spilled (> 64 spans).
    let mut wide_disjoint = Vec::new();
    for i in 0..90usize {
        let sc = if i % 3 == 0 { 1 } else { 2 };
        wide_disjoint.push(mk(sc, 1, i * 2, i * 2 + 2));
        wide_disjoint.push(mk(99, 0, i * 2, i * 2 + 2));
    }
    check("tier1_spilled_90", &wide_disjoint);

    // 4. Tier 2: post-order nested spans with multiple children, same-scope child, deep nesting (> 16).
    check(
        "tier2_nested_post_order",
        &[
            mk(2, 2, 2, 4),
            mk(2, 2, 4, 6),
            mk(1, 2, 8, 10),
            mk(3, 3, 12, 14),
            mk(4, 2, 11, 15),
            mk(1, 1, 0, 20),
            mk(99, 0, 0, 20),
        ],
    );
    let mut deep_nest = Vec::new();
    for d in (0..24u16).rev() {
        let s = d as usize;
        let e = 60 - d as usize;
        deep_nest.push(mk((d % 5) as u32 + 1, d + 1, s, e));
    }
    check("tier2_deep_nest_24", &deep_nest);

    // 5. Tier 3 fallbacks: partial overlap, pre-order, out-of-order, precedence inversion, equal-range non-consecutive.
    check(
        "tier3_partial_overlap",
        &[mk(1, 1, 0, 6), mk(2, 1, 3, 9), mk(3, 2, 4, 7)],
    );
    check(
        "tier3_pre_order_parent_before_child",
        &[mk(1, 0, 0, 10), mk(2, 1, 3, 7)],
    );
    check(
        "tier3_out_of_order_disjoint",
        &[mk(1, 0, 10, 15), mk(2, 0, 0, 5)],
    );
    check(
        "tier3_precedence_inversion",
        &[mk(2, 0, 2, 4), mk(1, 5, 0, 6)],
    );
    check(
        "tier3_equal_depth_equal_width_order",
        &[mk(1, 2, 0, 6), mk(2, 2, 3, 9), mk(3, 2, 0, 6)],
    );
    check(
        "tier3_non_consecutive_same_range_lower_depth_later",
        &[mk(1, 3, 0, 6), mk(2, 4, 2, 4), mk(3, 1, 0, 6)],
    );
    let mut spilled_tier3 = Vec::new();
    for i in 0..80usize {
        spilled_tier3.push(mk((i % 7) as u32 + 1, (i % 4) as u16, i * 2, i * 2 + 5));
    }
    check("tier3_spilled_80", &spilled_tier3);

    // 6. Deterministic PRNG differential fuzz (500 mixed nested/overlapping cases).
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut next_u64 = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed
    };
    for case_idx in 0..500usize {
        let len = (next_u64() % 90) as usize;
        let mut spans = Vec::with_capacity(len);
        if case_idx % 2 == 0 {
            // Post-order well-nested trees exercising Tier 1 and Tier 2 heavily.
            let mut pos = 0usize;
            for _ in 0..(len / 3).max(1) {
                let w = ((next_u64() % 12) + 2) as usize;
                let outer_s = pos;
                let outer_e = pos + w;
                let inner_cnt = (next_u64() % 3) as usize;
                let mut cur = outer_s;
                for _ in 0..inner_cnt {
                    if cur + 1 >= outer_e {
                        break;
                    }
                    let cw = ((next_u64() % (outer_e - cur) as u64) + 1) as usize;
                    let ce = (cur + cw).min(outer_e);
                    let sc = if next_u64() % 7 == 0 { 99 } else { (next_u64() % 5) as u32 + 1 };
                    spans.push(mk(sc, 2, cur, ce));
                    cur = ce;
                }
                let osc = if next_u64() % 7 == 0 { 99 } else { (next_u64() % 5) as u32 + 1 };
                spans.push(mk(osc, 1, outer_s, outer_e));
                pos = outer_e + (next_u64() % 2) as usize;
            }
        } else {
            // Arbitrary overlapping, out-of-order, zero-length, equal-range spans.
            for _ in 0..len {
                let a = (next_u64() % 24) as usize;
                let b = (next_u64() % 24) as usize;
                let depth = (next_u64() % 5) as u16;
                let sc = if next_u64() % 6 == 0 { 99 } else { (next_u64() % 6) as u32 + 1 };
                spans.push(mk(sc, depth, a, b));
            }
        }
        check("prng_case", &spans);
    }
}

#[test]
fn wave11b_phase2b_soak_traced_dispatch_no_first_set_pruning() {
    let opts = GrammarOptions {
        max_steps: 20_000,
        max_alloc_bytes: 64 * 1024,
        ..GrammarOptions::default()
    };

    // 1. Branch `(|) '-' 30` has FirstSet {'-'} yet stops its declarative LTM probe
    //    ambiguously at decl = 0 on `(|)`, so traced dispatch must count it
    //    in the LTM trace ("over 2 alt(s)").
    {
        let flags = RegexFlags {
            ignore_case: true,
            ..RegexFlags::default()
        };
        let top_pat = "^^ [ 'caf\u{e9}' | 'stra\u{df}e' | '\u{fb03}' | '\u{390}' | (|) '-' 30 | <word>+ ] $$ | .";
        let text = "CAFE\u{301}\nSTRASSE\nFFI\n\u{3aa}\u{301}\n\u{e9}-e\u{301}\n\u{1100}\u{1161}\u{11a8}";
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(top_pat, flags).unwrap()),
        );
        g.insert(
            "sub".to_string(),
            Arc::new(RegexProgram::compile("<alpha>+", flags).unwrap()),
        );
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();

        let (mut bu, mut bc, mut bnd) = (20_000usize, 20_000usize, 20_000usize);
        let (unc_res, unc_tr) = parse_grammar_spans(&g, "top", text, opts, &mut bu, true);
        let (cmp_res, cmp_tr) = cg.parse_spans_traced("top", text, opts, &mut bc, true);
        let (nd_res, nd_tr) = cg_nd.parse_spans_traced("top", text, opts, &mut bnd, true);
        let cmp_res = cmp_res.map_err(|b| *b);
        let nd_res = nd_res.map_err(|b| *b);

        let (mut buu, mut bcu, mut bndu) = (20_000usize, 20_000usize, 20_000usize);
        let (unc_un, _) = parse_grammar_spans(&g, "top", text, opts, &mut buu, false);
        let cmp_un = cg.parse_spans("top", text, opts, &mut bcu).map_err(|b| *b);
        let nd_un = cg_nd.parse_spans("top", text, opts, &mut bndu).map_err(|b| *b);

        assert!(cmp_res.is_ok());
        assert_eq!(cmp_res, unc_res, "soak crash: compiled vs uncompiled result mismatch");
        assert_eq!(nd_res, unc_res, "soak crash: compiled(no-DFA) vs uncompiled result mismatch");
        assert_eq!(cmp_un, unc_un, "soak crash: untraced compiled vs uncompiled mismatch");
        assert_eq!(nd_un, unc_un, "soak crash: untraced compiled(no-DFA) vs uncompiled mismatch");
        assert_eq!(cmp_tr, unc_tr, "soak crash: compiled vs uncompiled trace mismatch");
        assert_eq!(nd_tr, unc_tr, "soak crash: compiled(no-DFA) vs uncompiled trace mismatch");
        assert!(
            cmp_tr.iter().any(|e| {
                e.kind == TraceEventKind::Ltm
                    && e.detail == "branch #0 won (decl=6, lit=6) over 2 alt(s)"
            }),
            "soak crash: expected Ltm trace counting both alternatives, got {cmp_tr:?}"
        );

        let top_id = cg.rule_id("top").unwrap();
        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            if let Some(name) = cg.rule_name(rid) {
                rule_ids.insert(name.to_string(), rid);
            }
        }
        let (mut bs_u, mut bs_c, mut bs_nd) = (20_000usize, 20_000usize, 20_000usize);
        let scan_unc = scan_grammar_highlights_prechecked(
            &g, &rule_ids, "top", text, 0, text.len(), SliceContext::full_document(), opts, &mut bs_u,
        ).unwrap();
        let scan_cmp = cg.scan_highlights(
            top_id, text, 0, text.len(), SliceContext::full_document(), opts, &mut bs_c,
        ).unwrap();
        let scan_nd = cg_nd.scan_highlights(
            top_id, text, 0, text.len(), SliceContext::full_document(), opts, &mut bs_nd,
        ).unwrap();
        assert_eq!(scan_cmp.spans, scan_unc.spans);
        assert_eq!(scan_nd.spans, scan_unc.spans);
    }

    // 2. Single FirstSet survivor paired with an ambiguous-zero-decl branch (`(|) '-' 30`):
    //    must still emit the LTM trace event rather than suppressing it.
    {
        let d = RegexFlags::default();
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("'foo' | (|) '-' 30", d).unwrap()),
        );
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bu, mut bc, mut bnd) = (20_000usize, 20_000usize, 20_000usize);
        let (unc_res, unc_tr) = parse_grammar_spans(&g, "top", "foo", opts, &mut bu, true);
        let (cmp_res, cmp_tr) = cg.parse_spans_traced("top", "foo", opts, &mut bc, true);
        let (nd_res, nd_tr) = cg_nd.parse_spans_traced("top", "foo", opts, &mut bnd, true);
        assert_eq!(cmp_res.map_err(|b| *b), unc_res);
        assert_eq!(nd_res.map_err(|b| *b), unc_res);
        assert_eq!(cmp_tr, unc_tr);
        assert_eq!(nd_tr, unc_tr);
        assert!(
            cmp_tr.iter().any(|e| {
                e.kind == TraceEventKind::Ltm
                    && e.detail == "branch #0 won (decl=3, lit=3) over 1 alt(s)"
            }),
            "single-survivor + ambiguous branch must emit Ltm trace, got {cmp_tr:?}"
        );
    }

    // 3. Wide (>64 branches) AltLongest (ScanVec path) and ProtoDispatch `<*>` with
    //    ambiguous-zero-decl candidate must preserve full trace parity on both match and backtrack.
    {
        let d = RegexFlags::default();
        let mut pat = String::from("'foo'");
        for i in 0..64 {
            pat.push_str(&format!(" | 'z{}'", i));
        }
        pat.push_str(" | (|) '-' 30");
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(&pat, d).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bu, mut bc, mut bnd) = (50_000usize, 50_000usize, 50_000usize);
        let (unc_res, unc_tr) = parse_grammar_spans(&g, "top", "foo", opts, &mut bu, true);
        let (cmp_res, cmp_tr) = cg.parse_spans_traced("top", "foo", opts, &mut bc, true);
        let (nd_res, nd_tr) = cg_nd.parse_spans_traced("top", "foo", opts, &mut bnd, true);
        assert_eq!(cmp_res.map_err(|b| *b), unc_res);
        assert_eq!(nd_res.map_err(|b| *b), unc_res);
        assert_eq!(cmp_tr, unc_tr);
        assert_eq!(nd_tr, unc_tr);
    }
    {
        let d = RegexFlags::default();
        let mut g = BTreeMap::new();
        g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", d).unwrap()));
        g.insert("tok:sym<a>".to_string(), Arc::new(RegexProgram::compile("'a' 'b'", d).unwrap()));
        g.insert("tok:sym<b>".to_string(), Arc::new(RegexProgram::compile("(|) '-' 30", d).unwrap()));
        g.insert("top".to_string(), Arc::new(RegexProgram::compile("<tok> 'x'", d).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bu, mut bc, mut bnd) = (20_000usize, 20_000usize, 20_000usize);
        let (unc_res, unc_tr) = parse_grammar_spans(&g, "top", "aby", opts, &mut bu, true);
        let (cmp_res, cmp_tr) = cg.parse_spans_traced("top", "aby", opts, &mut bc, true);
        let (nd_res, nd_tr) = cg_nd.parse_spans_traced("top", "aby", opts, &mut bnd, true);
        assert_eq!(cmp_res.map_err(|b| *b), unc_res);
        assert_eq!(nd_res.map_err(|b| *b), unc_res);
        assert_eq!(cmp_tr, unc_tr);
        assert_eq!(nd_tr, unc_tr);
    }
}

#[test]
fn wave11b_diag_untraced_barrier_at_zero_first_set_expected_parity() {
    let d = RegexFlags::default();
    let opts = GrammarOptions::default();

    let assert_three_way_err_parity = |label: &str, g: &BTreeMap<String, Arc<RegexProgram>>, input: &str| {
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut bu, mut bc, mut bnd) = (50_000usize, 50_000usize, 50_000usize);
        let (unc_res, _) = parse_grammar_spans(g, "top", input, opts, &mut bu, false);
        let cmp_res = cg.parse_spans("top", input, opts, &mut bc).map_err(|b| *b);
        let nd_res = cg_nd.parse_spans("top", input, opts, &mut bnd).map_err(|b| *b);

        let unc_err = unc_res.expect_err("expected uncompiled VM parse error");
        let cmp_err = cmp_res.expect_err("expected compiled parse_spans error");
        let nd_err = nd_res.expect_err("expected without_ltm_dfa parse_spans error");

        assert_eq!(cmp_err, unc_err, "{label}: compiled vs uncompiled ParseError mismatch");
        assert_eq!(nd_err, unc_err, "{label}: without_ltm_dfa vs uncompiled ParseError mismatch");
        assert_eq!(cmp_err.expected, unc_err.expected, "{label}: compiled expected list mismatch");
        assert_eq!(nd_err.expected, unc_err.expected, "{label}: without_ltm_dfa expected list mismatch");
        assert!(
            cmp_err.expected.iter().any(|e| e == "'ab'")
                && cmp_err.expected.iter().any(|e| e == "'-'"),
            "{label}: expected both `'ab'` and `'-'` in ParseError::expected, got {:?}",
            cmp_err.expected
        );
    };

    // 1. Primary regression: `(|) 'ab' | (|) '-'` on `"ay"` under untraced DIAG.
    {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("(|) 'ab' | (|) '-'", d).unwrap()),
        );
        g.insert(
            "ambig_branch".to_string(),
            Arc::new(RegexProgram::compile("(|) '-'", d).unwrap()),
        );
        g.insert(
            "single_nullable_alt".to_string(),
            Arc::new(RegexProgram::compile("('a' | '') '-'", d).unwrap()),
        );
        g.insert(
            "non_nullable_quant".to_string(),
            Arc::new(RegexProgram::compile("('a'*) '-'", d).unwrap()),
        );
        assert_three_way_err_parity("alt_longest_two_nullable", &g, "ay");

        let cg = CompiledGrammar::compile(g).unwrap();
        assert!(
            cg.first_set(cg.rule_id("ambig_branch").unwrap()).unwrap().nullable,
            "`(|) '-'` must be nullable due to zero-offset ambiguity barrier"
        );
        assert!(
            !cg.first_set(cg.rule_id("single_nullable_alt").unwrap()).unwrap().nullable,
            "`('a' | '') '-'` must remain non-nullable when only one alt branch is nullable"
        );
        assert!(
            !cg.first_set(cg.rule_id("non_nullable_quant").unwrap()).unwrap().nullable,
            "`('a'*) '-'` must remain non-nullable when quantifier body is non-nullable"
        );
    }

    // 2. Companion zero-width barrier constructs and wrapper propagation (`NamedCapture`,
    //    `WithFlags`, `AltOrdered`, `ConjOrdered`, nullable-body `Quant`, `ProtoDispatch`).
    let single_rule_cases = [
        ("wrapped_named_and_flags", "$<c>=([:i (|)]) 'ab' | $<c>=([:i (|)]) '-'"),
        ("alt_ordered_nullable", "('z' || '') 'ab' | ('z' || '') '-'"),
        ("conj_ordered_all_nullable", "('' && '') 'ab' | ('' && '') '-'"),
        ("quant_min0_nullable_body", "(''?) 'ab' | (''?) '-'"),
        ("quant_trailing_sep_nullable", "(''+ %% '') 'ab' | (''+ %% '') '-'"),
    ];
    for (label, pat) in single_rule_cases {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(pat, d).unwrap()));
        assert_three_way_err_parity(label, &g, "ay");
    }

    // 3. `ProtoDispatch` with two nullable `:sym<...>` candidates stops LTM ambiguously at 0.
    {
        let mut g = BTreeMap::new();
        g.insert("p".to_string(), Arc::new(RegexProgram::compile("<*>", d).unwrap()));
        g.insert("p:sym<a>".to_string(), Arc::new(RegexProgram::compile("''", d).unwrap()));
        g.insert("p:sym<b>".to_string(), Arc::new(RegexProgram::compile("''", d).unwrap()));
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("<p> 'ab' | <p> '-'", d).unwrap()),
        );
        assert_three_way_err_parity("proto_dispatch_two_nullable", &g, "ay");
    }
}

#[test]
fn ltm_dfa_scratch_trim_for_reuse_keeps_stamp_and_best_synced_across_lines() {
    let greedy_a = RegexFlags { ascii: true, ..RegexFlags::default() };

    // 1. 10-branch non-ratchet AltLongest with max_alloc_bytes = 512 (and 620, where
    //    max_flat_bytes = 155 < 160 = 10 * 16B on 64-bit so `best` trims while `stamp`
    //    (40B) would stay untrimmed unless synchronized).
    {
        let pat = (0..10u32)
            .map(|i| format!("'a{i}'"))
            .collect::<alloc::vec::Vec<_>>()
            .join(" | ");
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(&pat, greedy_a).unwrap()));
        let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
        let cg_nd = Arc::new(cg.without_ltm_dfa());
        assert!(cg.bytecode.alt_tables.iter().any(|t| t.dfa_id.is_some()));

        let top_id = cg.rule_id("top").unwrap();
        let lines = ["a0", "a9"];

        // Tight cap = 512: zero panics and exact parity with `without_ltm_dfa()`.
        {
            let opts = GrammarOptions { max_alloc_bytes: 512, ..GrammarOptions::default() };
            let mut hl_dfa = IncrementalHighlighter::new(Arc::clone(&cg), top_id, opts);
            let mut hl_nd = IncrementalHighlighter::new(Arc::clone(&cg_nd), top_id, opts);
            let (mut b1, mut b2) = (200_000usize, 200_000usize);
            let vp_dfa = hl_dfa.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b1).unwrap();
            let vp_nd = hl_nd.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b2).unwrap();
            assert_eq!(vp_dfa.lines, vp_nd.lines, "10-branch cap=512 IncrementalHighlighter DFA vs no-DFA mismatch");
        }

        // Cap = 620: fits line 1 DFA scratch (612B <= 620B) while `max_flat_bytes = 155 < 160`
        // trims `best` between line 1 and line 2; both lines complete cleanly and match `without_ltm_dfa()`.
        {
            let opts_tight = GrammarOptions { max_alloc_bytes: 620, ..GrammarOptions::default() };
            let mut hl_dfa = IncrementalHighlighter::new(Arc::clone(&cg), top_id, opts_tight);
            let mut hl_nd = IncrementalHighlighter::new(Arc::clone(&cg_nd), top_id, GrammarOptions::default());
            let (mut b1, mut b2) = (200_000usize, 200_000usize);
            let vp_dfa = hl_dfa.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b1).unwrap();
            let vp_nd = hl_nd.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b2).unwrap();
            assert!(!vp_dfa.truncated && vp_dfa.lines.len() == 2);
            assert!(vp_dfa.lines.iter().all(|l| l.truncated_by.is_none() && !l.spans.is_empty()));
            assert_eq!(vp_dfa.lines, vp_nd.lines, "10-branch cap=620 IncrementalHighlighter DFA vs no-DFA mismatch");
        }
    }

    // 2. 24-branch non-ratchet AltLongest with max_alloc_bytes = 1_400 (max_flat_bytes = 350):
    //    `best` (24 * 16B = 384B > 350B) trims while `stamp` (96B) does not, and both DFA
    //    and no-DFA complete both lines cleanly without truncation.
    {
        let pat = (0..24u32)
            .map(|i| format!("'b{i:02}'"))
            .collect::<alloc::vec::Vec<_>>()
            .join(" | ");
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(&pat, greedy_a).unwrap()));
        let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
        let cg_nd = Arc::new(cg.without_ltm_dfa());
        assert!(cg.bytecode.alt_tables.iter().any(|t| t.dfa_id.is_some()));

        let top_id = cg.rule_id("top").unwrap();
        let opts = GrammarOptions { max_alloc_bytes: 1_400, ..GrammarOptions::default() };
        let lines = ["b00", "b23"];
        let mut hl_dfa = IncrementalHighlighter::new(Arc::clone(&cg), top_id, opts);
        let mut hl_nd = IncrementalHighlighter::new(Arc::clone(&cg_nd), top_id, opts);
        let (mut b1, mut b2) = (200_000usize, 200_000usize);
        let vp_dfa = hl_dfa.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b1).unwrap();
        let vp_nd = hl_nd.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b2).unwrap();
        assert!(!vp_dfa.truncated && vp_dfa.lines.len() == 2);
        assert!(vp_dfa.lines.iter().all(|l| l.truncated_by.is_none() && !l.spans.is_empty()));
        assert_eq!(vp_dfa.lines, vp_nd.lines, "24-branch IncrementalHighlighter DFA vs no-DFA mismatch");
    }

    // 3. 140-branch non-ratchet AltLongest with max_alloc_bytes = 8_192 (max_flat_bytes = 2_048):
    //    `best` (140 * 16B = 2_240B > 2_048B) trims while `stamp` (560B) does not.
    {
        let pat = (0..140u32)
            .map(|i| format!("'a{i:03}'"))
            .collect::<alloc::vec::Vec<_>>()
            .join(" | ");
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(&pat, greedy_a).unwrap()));
        let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
        let cg_nd = Arc::new(cg.without_ltm_dfa());
        assert!(cg.bytecode.alt_tables.iter().any(|t| t.dfa_id.is_some()));

        let top_id = cg.rule_id("top").unwrap();
        let opts = GrammarOptions { max_alloc_bytes: 8_192, ..GrammarOptions::default() };
        let lines = ["a000", "a139"];
        let mut hl_dfa = IncrementalHighlighter::new(Arc::clone(&cg), top_id, opts);
        let mut hl_nd = IncrementalHighlighter::new(Arc::clone(&cg_nd), top_id, opts);
        let (mut b1, mut b2) = (500_000usize, 500_000usize);
        let vp_dfa = hl_dfa.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b1).unwrap();
        let vp_nd = hl_nd.highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut b2).unwrap();
        assert!(!vp_dfa.truncated && vp_dfa.lines.len() == 2);
        assert!(vp_dfa.lines.iter().all(|l| l.truncated_by.is_none() && !l.spans.is_empty()));
        assert_eq!(vp_dfa.lines, vp_nd.lines, "140-branch IncrementalHighlighter DFA vs no-DFA mismatch");
    }
}

#[test]
fn ltm_dfa_excludes_custom_ws_builtin_preserving_three_way_parity() {
    let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
    let opts = GrammarOptions::default();

    let build_rule_ids = |cg: &CompiledGrammar| -> BTreeMap<String, RuleId> {
        let mut ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
        }
        ids
    };

    // 1. `token ws:a { ' '+ }; token top:a { <ws> | 'x' }` on `"   "`:
    //    `<ws>` compiles to silent `Op::SigSpace` and must emit zero depth-1 `ws` highlight spans.
    {
        let mut g = BTreeMap::new();
        g.insert("ws".to_string(), Arc::new(RegexProgram::compile("' '+", toka).unwrap()));
        g.insert("top".to_string(), Arc::new(RegexProgram::compile("<ws> | 'x'", toka).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let top_id = cg.rule_id("top").unwrap();
        let ws_id = cg.rule_id("ws").unwrap();
        let rule_ids = build_rule_ids(&cg);

        let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
        let s1 = cg.scan_highlights(top_id, "   ", 0, 3, SliceContext::full_document(), opts, &mut b1).unwrap();
        let s2 = cg_nd.scan_highlights(top_id, "   ", 0, 3, SliceContext::full_document(), opts, &mut b2).unwrap();
        let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, "top", "   ", 0, 3, SliceContext::full_document(), opts, &mut b3).unwrap();
        assert_eq!(s1, s2, "custom <ws> scan_highlights DFA vs no-DFA mismatch");
        assert_eq!(s1, s3, "custom <ws> scan_highlights DFA vs uncompiled mismatch");
        assert!(s1.spans.iter().all(|sp| sp.rule_id != ws_id), "phantom depth-1 ws span emitted: {:?}", s1.spans);
        assert_eq!(s1.spans.len(), 1);

        let (mut p1, mut p2, mut p3) = (200_000, 200_000, 200_000);
        let n1 = cg.parse_spans("top", "   ", opts, &mut p1).map_err(|e| *e);
        let n2 = cg_nd.parse_spans("top", "   ", opts, &mut p2).map_err(|e| *e);
        let (n3, _) = parse_grammar_spans(&g, "top", "   ", opts, &mut p3, false);
        assert_eq!(n1, n2);
        assert_eq!(n1, n3);
    }

    // 2. `token ws:a { ' ' }; token top:a { $<a_ws>=[<ws>] | $<a_lit>=[' '] }` on `" "`:
    //    `Op::SigSpace` is non-literal, so `$<a_lit>` wins the declarative literal tie-break.
    {
        let mut g = BTreeMap::new();
        g.insert("ws".to_string(), Arc::new(RegexProgram::compile("' '", toka).unwrap()));
        g.insert("top".to_string(), Arc::new(RegexProgram::compile("$<a_ws>=[<ws>] | $<a_lit>=[' ']", toka).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
        let r1 = cg.parse_spans("top", " ", opts, &mut b1).map_err(|e| *e);
        let r2 = cg_nd.parse_spans("top", " ", opts, &mut b2).map_err(|e| *e);
        let (r3, _) = parse_grammar_spans(&g, "top", " ", opts, &mut b3, false);
        assert_eq!(r1, r2, "custom <ws> tie-break DFA vs no-DFA mismatch");
        assert_eq!(r1, r3, "custom <ws> tie-break DFA vs uncompiled mismatch");
        let node = r1.unwrap();
        assert!(node.captures.contains_key("a_lit") && !node.captures.contains_key("a_ws"));
    }

    // 3. `token ws:a { '/*' .*? '*/' }; token top:a { $<a_ws>=[<ws>] | $<a_lit>=['/*a'] }` on `"/*a*/"`:
    //    `Op::SigSpace` runs `ws` atomically during LTM probing (decl = 5), so `$<a_ws>` beats `$<a_lit>` (decl = 3).
    {
        let mut g = BTreeMap::new();
        g.insert("ws".to_string(), Arc::new(RegexProgram::compile("'/*' .*? '*/'", toka).unwrap()));
        g.insert("top".to_string(), Arc::new(RegexProgram::compile("$<a_ws>=[<ws>] | $<a_lit>=['/*a']", toka).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
        let r1 = cg.parse_spans("top", "/*a*/", opts, &mut b1).map_err(|e| *e);
        let r2 = cg_nd.parse_spans("top", "/*a*/", opts, &mut b2).map_err(|e| *e);
        let (r3, _) = parse_grammar_spans(&g, "top", "/*a*/", opts, &mut b3, false);
        assert_eq!(r1, r2, "custom <ws> procedural body DFA vs no-DFA mismatch");
        assert_eq!(r1, r3, "custom <ws> procedural body DFA vs uncompiled mismatch");
        let node = r1.unwrap();
        assert_eq!(node.end, 5);
        assert_eq!(node.captures.get("a_ws"), Some(&(0, 5)));
        assert!(!node.captures.contains_key("a_lit"));
    }
}

#[test]
fn ltm_dfa_non_tail_nested_alt_longest_propagates_forbid_ambiguous() {
    let greedy_a = RegexFlags { ascii: true, ..RegexFlags::default() };
    let opts = GrammarOptions::default();

    for (label, pat) in [
        ("quant_direct", r#"$<b0>=[ [ 'a'+ | 'b' ] 'c' ] | $<b1>=[ \w \w \w \w ]"#),
        ("quant_in_seq", r#"$<b0>=[ [ 'a'+ 'a' | 'b' ] 'c' ] | $<b1>=[ \w \w \w \w ]"#),
    ] {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(pat, greedy_a).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
        }
        let top_id = cg.rule_id("top").unwrap();

        for hay in ["aaac", "bc", "ab", "zzzz"] {
            let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
            let r1 = cg.parse_spans("top", hay, opts, &mut b1).map_err(|e| *e);
            let r2 = cg_nd.parse_spans("top", hay, opts, &mut b2).map_err(|e| *e);
            let (r3, _) = parse_grammar_spans(&g, "top", hay, opts, &mut b3, false);
            assert_eq!(r1, r2, "{label}: parse_spans DFA vs no-DFA mismatch on `{hay}`");
            assert_eq!(r1, r3, "{label}: parse_spans DFA vs uncompiled mismatch on `{hay}`");
            if hay == "aaac" {
                let node = r1.unwrap();
                assert!(
                    node.captures.contains_key("b1") && !node.captures.contains_key("b0"),
                    "{label}: expected b1 to win on `aaac`, got {:?}",
                    node.captures
                );
            }

            let (mut s1b, mut s2b, mut s3b) = (200_000, 200_000, 200_000);
            let s1 = cg.scan_highlights(top_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s1b).unwrap();
            let s2 = cg_nd.scan_highlights(top_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s2b).unwrap();
            let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, "top", hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s3b).unwrap();
            assert_eq!(s1, s2, "{label}: scan_highlights DFA vs no-DFA mismatch on `{hay}`");
            assert_eq!(s1, s3, "{label}: scan_highlights DFA vs uncompiled mismatch on `{hay}`");
        }
    }
}

#[test]
fn ltm_dfa_nested_cap_bounds_after_trailing_anchor_preserve_effective_bounds() {
    let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
    let opts = GrammarOptions::default();

    for (label, pat) in [
        ("cap_start_in_seq", "'ab' >> [ <( '' ] | 'x'"),
        ("cap_start_end_in_seq", "'ab' >> [ <( )> ] | 'x'"),
    ] {
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(pat, toka).unwrap()));
        let cg = CompiledGrammar::compile(g.clone()).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        // Confirm the site still compiles to an LTM-DFA, with pure shortcuts disabled on branch 0.
        let dfa_id = cg.bytecode.alt_tables.iter().find_map(|t| t.dfa_id).expect("expected LTM-DFA for trailing anchor alt");
        let b0_meta = cg.bytecode.ltm_dfas[dfa_id as usize].branch_meta[0];
        assert!(!b0_meta.is_pure_flat() && !b0_meta.is_pure_cst(), "{label}: nested capture bounds must disable pure DFA shortcuts");

        let top_id = cg.rule_id("top").unwrap();
        let mut rule_ids = BTreeMap::new();
        for i in 0..cg.rule_count() {
            let rid = RuleId(i as u32);
            rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
        }

        for hay in ["ab ", "ab", "abx", "x"] {
            let (mut m1b, mut m2b, mut m3b) = (200_000, 200_000, 200_000);
            let m1 = cg.bytecode.match_rule_at("top", hay, 0, SliceContext::full_document(), opts, &mut m1b).unwrap();
            let m2 = cg_nd.bytecode.match_rule_at("top", hay, 0, SliceContext::full_document(), opts, &mut m2b).unwrap();
            let m3 = match_grammar_rule_at(&g, "top", hay, 0, SliceContext::full_document(), opts, &mut m3b, false).unwrap();
            assert_eq!(m1, m2, "{label}: match_rule_at DFA vs no-DFA mismatch on `{hay}`");
            assert_eq!(m1, m3, "{label}: match_rule_at DFA vs uncompiled mismatch on `{hay}`");
            if hay == "ab " {
                let n = m1.expect("expected match on `ab `");
                assert_eq!((n.start, n.end), (2, 2), "{label}: expected effective bounds (2, 2) on `ab `");
            }

            let (mut mh1b, mut mh2b) = (200_000, 200_000);
            let (mut sp1, mut sp2) = (alloc::vec::Vec::new(), alloc::vec::Vec::new());
            let r_mh1 = cg.match_rule_highlights_at(top_id, &[], hay, 0, SliceContext::full_document(), opts, &mut mh1b, &mut sp1).unwrap();
            let r_mh2 = cg_nd.match_rule_highlights_at(top_id, &[], hay, 0, SliceContext::full_document(), opts, &mut mh2b, &mut sp2).unwrap();
            assert_eq!((r_mh1, &sp1), (r_mh2, &sp2), "{label}: match_rule_highlights_at DFA vs no-DFA mismatch on `{hay}`");

            let (mut s1b, mut s2b, mut s3b) = (200_000, 200_000, 200_000);
            let s1 = cg.scan_highlights(top_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s1b).unwrap();
            let s2 = cg_nd.scan_highlights(top_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s2b).unwrap();
            let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, "top", hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s3b).unwrap();
            assert_eq!(s1, s2, "{label}: scan_highlights DFA vs no-DFA mismatch on `{hay}`");
            assert_eq!(s1, s3, "{label}: scan_highlights DFA vs uncompiled mismatch on `{hay}`");

            let (mut p1b, mut p2b, mut p3b) = (200_000, 200_000, 200_000);
            let p1 = cg.parse_spans("top", hay, opts, &mut p1b).map_err(|e| *e);
            let p2 = cg_nd.parse_spans("top", hay, opts, &mut p2b).map_err(|e| *e);
            let (p3, _) = parse_grammar_spans(&g, "top", hay, opts, &mut p3b, false);
            assert_eq!(p1, p2, "{label}: parse_spans DFA vs no-DFA mismatch on `{hay}`");
            assert_eq!(p1, p3, "{label}: parse_spans DFA vs uncompiled mismatch on `{hay}`");
        }
    }
}

#[test]
fn ltm_dfa_acc_work_metering_and_scan_highlights_truncation_consistency() {
    let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };

    // 1. 160 branches sharing `'a'` produce >64 accepts in one DFA state, exercising
    //    multi-unit `acc_work` increments without skipping step-budget checkpoints.
    {
        let pat = (0..160u32)
            .map(|_| "'a'")
            .collect::<alloc::vec::Vec<_>>()
            .join(" | ");
        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(RegexProgram::compile(&pat, toka).unwrap()));
        let mut tight_steps = 100usize;
        assert!(matches!(
            CompiledGrammar::compile_budgeted_bounded(g.clone(), &mut tight_steps, 4 * 1024 * 1024),
            Err(RegexRuntimeError::StepBudgetExceeded)
        ));
        let cg = CompiledGrammar::compile(g).unwrap();
        let cg_nd = cg.without_ltm_dfa();
        let (mut b1, mut b2) = (100_000, 100_000);
        assert_eq!(
            cg.parse_spans("top", "a", GrammarOptions::default(), &mut b1).map_err(|e| *e),
            cg_nd.parse_spans("top", "a", GrammarOptions::default(), &mut b2).map_err(|e| *e),
        );
    }

    // 2. Non-hoisted `scan_highlights_mapped` truncates partial child spans if outer span
    //    allocation trips `OutputLimitExceeded`.
    {
        let mut g = BTreeMap::new();
        g.insert("inner".to_string(), Arc::new(RegexProgram::compile("'abc'", toka).unwrap()));
        g.insert("top".to_string(), Arc::new(RegexProgram::compile("<inner>", toka).unwrap()));
        let cg = CompiledGrammar::compile(g).unwrap();
        let top_id = cg.rule_id("top").unwrap();
        let input = "abcabcabcabc";
        let mut saw_truncation = false;
        for cap in (24usize..=512).step_by(8) {
            let opts = GrammarOptions { max_alloc_bytes: cap, ..GrammarOptions::default() };
            let mut sb = 100_000usize;
            let res = cg.scan_highlights(top_id, input, 0, input.len(), SliceContext::full_document(), opts, &mut sb).unwrap();
            if res.truncated_by.is_some() {
                saw_truncation = true;
                // Every completed token pushes child (depth 1) followed by outer (depth 0).
                assert_eq!(res.spans.len() % 2, 0, "dangling child span retained under cap {cap}: {:?}", res.spans);
                for pair in res.spans.chunks_exact(2) {
                    assert_eq!(pair[0].depth, 1);
                    assert_eq!(pair[1].depth, 0);
                }
            }
        }
        assert!(saw_truncation, "expected at least one OutputLimitExceeded truncation across byte cap sweep");
    }
}

#[test]
fn ltm_dfa_nested_trailing_anchor_before_lazy_or_cap_bounds_parity() {
    let tok = RegexFlags { ratchet: true, ..RegexFlags::default() };
    let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
    let rx = RegexFlags::default();
    let rxa = RegexFlags { ascii: true, ..RegexFlags::default() };
    let opts = GrammarOptions::default();

    struct Case<'a> {
        label: &'a str,
        entry: &'a str,
        is_proto: bool,
        expect_has_tail: bool,
        expect_no_pure: bool,
        rules: &'a [(&'a str, &'a str)],
        haystacks: &'a [&'a str],
    }

    let cases = [
        Case {
            label: "seq_anchor_before_lazy",
            entry: "top",
            is_proto: false,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[("top", "[ 'a' >> ] .+? 'z' | 'b'")],
            haystacks: &["a", "a!z", "b"],
        },
        Case {
            label: "proto_seq_anchor_before_lazy",
            entry: "tok",
            is_proto: true,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[
                ("tok", "<*>"),
                ("tok:sym<a>", "[ 'a' >> ] .+? 'z'"),
                ("tok:sym<b>", "'b'"),
            ],
            haystacks: &["a", "a!z", "b"],
        },
        Case {
            label: "subrule_anchor_before_lazy",
            entry: "top",
            is_proto: false,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[("kw", "'a' >>"), ("top", "<.kw> .+? 'z' | 'b'")],
            haystacks: &["a", "a!z", "b"],
        },
        Case {
            label: "poscap_anchor_before_lazy",
            entry: "top",
            is_proto: false,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[("top", "('a' >>) .+? 'z' | 'a'")],
            haystacks: &["a", "a!z"],
        },
        Case {
            label: "seq_anchor_before_cap_start",
            entry: "top",
            is_proto: false,
            expect_has_tail: false,
            expect_no_pure: true,
            rules: &[("top", "[ 'a' >> ] <( | 'b'")],
            haystacks: &["a", "b", "a ", "ab"],
        },
        Case {
            label: "subrule_seq_anchor_before_cap_start",
            entry: "top",
            is_proto: false,
            expect_has_tail: false,
            expect_no_pure: true,
            rules: &[("kw", "[ 'a' >> ] <("), ("top", "<kw> | 'b'")],
            haystacks: &["a", "b", "a ", "ab"],
        },
        Case {
            label: "seq_anchor_before_cap_start_and_lazy",
            entry: "top",
            is_proto: false,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[("top", "[ 'a' >> ] <( .+? 'z' | 'b'")],
            haystacks: &["a", "a!z", "b"],
        },
        Case {
            label: "direct_anchor_before_cap_start_and_lazy",
            entry: "top",
            is_proto: false,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[("top", "'a' >> <( .+? 'z' | 'b'")],
            haystacks: &["a", "a!z", "b"],
        },
        Case {
            label: "namedcap_anchor_before_lazy",
            entry: "top",
            is_proto: false,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[("top", "$<x>=('a' >>) .+? 'z' | 'b'")],
            haystacks: &["a", "a!z", "b"],
        },
        Case {
            label: "withflags_anchor_before_lazy",
            entry: "top",
            is_proto: false,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[("top", "[:i 'a' >>] .+? 'z' | 'b'")],
            haystacks: &["a", "a!z", "A!z", "b"],
        },
        Case {
            label: "alt_anchor_before_lazy",
            entry: "top",
            is_proto: false,
            expect_has_tail: true,
            expect_no_pure: true,
            rules: &[("top", "[ 'a' >> | 'c' >> ] .+? 'z' | 'b'")],
            haystacks: &["a", "a!z", "c", "c!z", "b"],
        },
        Case {
            label: "alt_anchor_before_cap_start",
            entry: "top",
            is_proto: false,
            expect_has_tail: false,
            expect_no_pure: true,
            rules: &[("top", "[ 'a' >> | 'c' >> ] <( | 'b'")],
            haystacks: &["a", "c", "b"],
        },
    ];

    for (mode_name, flags) in [("tok", tok), ("toka", toka), ("rx", rx), ("rxa", rxa)] {
        for case in &cases {
            let mut g = BTreeMap::new();
            for &(name, pat) in case.rules {
                g.insert(name.to_string(), Arc::new(RegexProgram::compile(pat, flags).unwrap()));
            }
            let cg = CompiledGrammar::compile(g.clone()).unwrap();
            let cg_nd = cg.without_ltm_dfa();
            let entry_id = cg.rule_id(case.entry).unwrap();

            // Confirm the dispatch site compiles to an LTM-DFA and clears unsafe branch shortcuts.
            let dfa_id = if case.is_proto {
                cg.bytecode.rules[entry_id.0 as usize]
                    .proto_dfa_id
                    .expect("expected proto LTM-DFA")
            } else {
                cg.bytecode.alt_tables[0]
                    .dfa_id
                    .expect("expected alt LTM-DFA")
            };
            let b0_meta = cg.bytecode.ltm_dfas[dfa_id as usize].branch_meta[0];
            if case.expect_has_tail {
                assert!(
                    !b0_meta.is_infallible(),
                    "{mode_name}/{}: branch 0 with lazy tail must not be marked infallible",
                    case.label
                );
            }
            if case.expect_no_pure {
                assert!(
                    !b0_meta.is_pure_flat()
                        && !b0_meta.is_pure_cst()
                        && b0_meta.single_rule_span().is_none(),
                    "{mode_name}/{}: branch 0 must disable pure and single-rule-span shortcuts",
                    case.label
                );
            }

            let mut rule_ids = BTreeMap::new();
            for i in 0..cg.rule_count() {
                let rid = RuleId(i as u32);
                rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
            }

            for &hay in case.haystacks {
                let (mut p1b, mut p2b, mut p3b) = (200_000, 200_000, 200_000);
                let p1 = cg.parse_spans(case.entry, hay, opts, &mut p1b).map_err(|e| *e);
                let p2 = cg_nd.parse_spans(case.entry, hay, opts, &mut p2b).map_err(|e| *e);
                let (p3, _) = parse_grammar_spans(&g, case.entry, hay, opts, &mut p3b, false);
                assert_eq!(p1, p2, "{mode_name}/{}: parse_spans DFA vs no-DFA mismatch on `{hay}`", case.label);
                assert_eq!(p1, p3, "{mode_name}/{}: parse_spans DFA vs uncompiled mismatch on `{hay}`", case.label);

                let (mut m1b, mut m2b, mut m3b) = (200_000, 200_000, 200_000);
                let m1 = cg.bytecode.match_rule_at(case.entry, hay, 0, SliceContext::full_document(), opts, &mut m1b).unwrap();
                let m2 = cg_nd.bytecode.match_rule_at(case.entry, hay, 0, SliceContext::full_document(), opts, &mut m2b).unwrap();
                let m3 = match_grammar_rule_at(&g, case.entry, hay, 0, SliceContext::full_document(), opts, &mut m3b, false).unwrap();
                assert_eq!(m1, m2, "{mode_name}/{}: match_rule_at DFA vs no-DFA mismatch on `{hay}`", case.label);
                assert_eq!(m1, m3, "{mode_name}/{}: match_rule_at DFA vs uncompiled mismatch on `{hay}`", case.label);

                let (mut mh1b, mut mh2b) = (200_000, 200_000);
                let (mut sp1, mut sp2) = (alloc::vec::Vec::new(), alloc::vec::Vec::new());
                let r_mh1 = cg.match_rule_highlights_at(entry_id, &[], hay, 0, SliceContext::full_document(), opts, &mut mh1b, &mut sp1).unwrap();
                let r_mh2 = cg_nd.match_rule_highlights_at(entry_id, &[], hay, 0, SliceContext::full_document(), opts, &mut mh2b, &mut sp2).unwrap();
                assert_eq!((r_mh1, &sp1), (r_mh2, &sp2), "{mode_name}/{}: match_rule_highlights_at DFA vs no-DFA mismatch on `{hay}`", case.label);

                let (mut s1b, mut s2b, mut s3b) = (200_000, 200_000, 200_000);
                let s1 = cg.scan_highlights(entry_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s1b).unwrap();
                let s2 = cg_nd.scan_highlights(entry_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s2b).unwrap();
                let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, case.entry, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s3b).unwrap();
                assert_eq!(s1, s2, "{mode_name}/{}: scan_highlights DFA vs no-DFA mismatch on `{hay}`", case.label);
                assert_eq!(s1, s3, "{mode_name}/{}: scan_highlights DFA vs uncompiled mismatch on `{hay}`", case.label);

                // Sanity-check key semantic outcomes directly.
                match (case.label, hay) {
                    ("seq_anchor_before_lazy" | "proto_seq_anchor_before_lazy" | "subrule_anchor_before_lazy" | "seq_anchor_before_cap_start_and_lazy" | "direct_anchor_before_cap_start_and_lazy", "a") => {
                        assert!(m1.is_none(), "{mode_name}/{}: incomplete lazy tail on `a` must not match", case.label);
                    }
                    ("seq_anchor_before_lazy" | "proto_seq_anchor_before_lazy" | "subrule_anchor_before_lazy", "a!z") => {
                        let node = m1.expect("expected full lazy tail match on `a!z`");
                        assert_eq!((node.start, node.end), (0, 3));
                    }
                    ("seq_anchor_before_cap_start_and_lazy" | "direct_anchor_before_cap_start_and_lazy", "a!z") => {
                        let node = m1.expect("expected shifted lazy tail match on `a!z`");
                        assert_eq!((node.start, node.end), (1, 3));
                    }
                    ("seq_anchor_before_cap_start", "a") => {
                        let node = m1.expect("expected shifted match on `a`");
                        assert_eq!((node.start, node.end), (1, 1));
                    }
                    ("subrule_seq_anchor_before_cap_start", "a") => {
                        let kw_id = cg.rule_id("kw").unwrap();
                        let node = m1.expect("expected match on `a`");
                        assert_eq!(node.captures.get("kw"), Some(&(1, 1)));
                        assert!(
                            s1.spans.iter().all(|sp| sp.rule_id != kw_id),
                            "{mode_name}/{}: zero-width shifted kw span must not be emitted as (0, 1), got {:?}",
                            case.label,
                            s1.spans
                        );
                    }
                    _ => {}
                }
            }
        }
    }
}

#[test]
fn wave12a_lexer_state_overflow_depth_nesting_and_fixed_reset() {
    use alloc::vec::Vec;
    use core::hash::{Hash, Hasher};

    struct SimpleHasher(u64);
    impl Hasher for SimpleHasher {
        fn finish(&self) -> u64 {
            self.0
        }
        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 = self.0.wrapping_mul(0x1000_0000_01b3).wrapping_add(b as u64);
            }
        }
    }
    let hash_state = |st: &LexerState| -> u64 {
        let mut h = SimpleHasher(0xcbf2_9ce4_8422_2325);
        st.hash(&mut h);
        h.finish()
    };

    let ground_r = RuleId(0);
    let comment_r = RuleId(1);

    // 1. Unit test: 75 nested pushes exceed MAX_LEXER_STATE_STACK (64) by 11,
    //    incrementing overflow_depth instead of dropping pushes, and balance
    //    precisely after 75 pops.
    let mut st = LexerState::ground(ground_r);
    for i in 0..75usize {
        st.push_mode(comment_r, Vec::new());
        if i < MAX_LEXER_STATE_STACK {
            assert_eq!(st.stack.len(), i + 1);
            assert_eq!(st.overflow_depth, 0);
        } else {
            assert_eq!(st.stack.len(), MAX_LEXER_STATE_STACK);
            assert_eq!(st.overflow_depth as usize, i + 1 - MAX_LEXER_STATE_STACK);
        }
        assert_eq!(st.rule, comment_r);
    }
    assert_eq!(st.stack.len(), MAX_LEXER_STATE_STACK);
    assert_eq!(st.overflow_depth, 11);

    // Eq and Hash distinguish states differing only in overflow_depth.
    let mut st_other = st.clone();
    st_other.push_mode(comment_r, Vec::new());
    assert_eq!(st_other.overflow_depth, 12);
    assert_ne!(st, st_other);
    assert_ne!(hash_state(&st), hash_state(&st_other));

    // Saturating increment at u32::MAX must never wrap or panic.
    let mut sat = st.clone();
    sat.overflow_depth = u32::MAX;
    sat.push_mode(comment_r, Vec::new());
    assert_eq!(sat.overflow_depth, u32::MAX);

    // 74 pops must remain in comment mode; the 75th returns cleanly to ground.
    for remaining in (1..75usize).rev() {
        st.pop_mode(ground_r);
        assert_eq!(st.rule, comment_r);
        let expected_depth = remaining;
        assert_eq!(
            st.stack.len() + st.overflow_depth as usize,
            expected_depth
        );
    }
    st.pop_mode(ground_r);
    assert_eq!(st, LexerState::ground(ground_r));

    // 2. End-to-end IncrementalHighlighter: 72 nested `/* ... */` lines plus
    //    incremental edit propagation across overflow_depth and TransitionTarget::Fixed reset.
    let mut g = BTreeMap::new();
    g.insert(
        "open".to_string(),
        Arc::new(RegexProgram::compile("'/*'", RegexFlags::default()).unwrap()),
    );
    g.insert(
        "close".to_string(),
        Arc::new(RegexProgram::compile("'*/'", RegexFlags::default()).unwrap()),
    );
    g.insert(
        "reset".to_string(),
        Arc::new(RegexProgram::compile("'RESET'", RegexFlags::default()).unwrap()),
    );
    g.insert(
        "ground".to_string(),
        Arc::new(
            RegexProgram::compile("<open> | <alpha>+ | ' '", RegexFlags::default()).unwrap(),
        ),
    );
    g.insert(
        "comment".to_string(),
        Arc::new(
            RegexProgram::compile(
                "<open> | <close> | <reset> | <-[\\n]>",
                RegexFlags::default(),
            )
            .unwrap(),
        ),
    );
    let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
    let ground_id = cg.rule_id("ground").unwrap();
    let comment_id = cg.rule_id("comment").unwrap();
    let open_id = cg.rule_id("open").unwrap();
    let close_id = cg.rule_id("close").unwrap();
    let reset_id = cg.rule_id("reset").unwrap();

    let mut hl = IncrementalHighlighter::new(Arc::clone(&cg), ground_id, GrammarOptions::default())
        .with_transition(
            open_id,
            TransitionTarget::Push {
                target_rule: comment_id,
                params: Vec::new(),
            },
        )
        .with_transition(close_id, TransitionTarget::Pop)
        .with_transition(
            reset_id,
            TransitionTarget::Fixed {
                target_rule: ground_id,
                params: Vec::new(),
            },
        );

    let mut lines: Vec<String> = Vec::new();
    for _ in 0..72 {
        lines.push("/*".to_string());
    }
    for _ in 0..72 {
        lines.push("*/".to_string());
    }
    lines.push("after".to_string());

    let mut budget = 10_000_000usize;
    let vp = hl
        .highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i].as_str(), &mut budget)
        .expect("72-deep nested comment highlight must succeed");
    assert!(!vp.truncated);
    assert_eq!(vp.lines[63].exit_state.stack.len(), MAX_LEXER_STATE_STACK);
    assert_eq!(vp.lines[63].exit_state.overflow_depth, 0);
    assert_eq!(vp.lines[71].exit_state.stack.len(), MAX_LEXER_STATE_STACK);
    assert_eq!(vp.lines[71].exit_state.overflow_depth, 8);
    // After 71 closes (line index 72 + 70 = 142), we are still inside 1 comment.
    assert_eq!(vp.lines[142].exit_state.rule, comment_id);
    assert_eq!(vp.lines[142].exit_state.stack.len(), 1);
    assert_eq!(vp.lines[142].exit_state.overflow_depth, 0);
    // After the 72nd close (line index 143), we return cleanly to ground.
    assert_eq!(vp.lines[143].exit_state, LexerState::ground(ground_id));
    assert_eq!(vp.lines[144].entry_state, LexerState::ground(ground_id));

    // Edit line 66 (inside overflow region) to open one extra `/*`: incremental
    // update must NOT converge early because overflow_depth changed, so line 144
    // stays in comment mode.
    lines[66] = "/* /*".to_string();
    hl.apply_line_edit(66, 1, 1);
    let mut edit_budget = 10_000_000usize;
    let patch = hl
        .update_from_edit(
            lines.len(),
            66,
            lines.len(),
            |i| lines[i].as_str(),
            &mut edit_budget,
        )
        .expect("incremental update across overflow_depth must succeed");
    assert!(!patch.converged_early);
    assert_eq!(
        patch.lines.last().unwrap().entry_state.rule,
        comment_id,
        "extra push in overflow region must keep final line in comment mode"
    );

    // Trigger TransitionTarget::Fixed (`RESET`) while deep in overflow_depth > 0:
    // must clear stack AND reset overflow_depth to 0.
    lines[72] = "RESET".to_string();
    hl.apply_line_edit(72, 1, 1);
    let mut reset_budget = 10_000_000usize;
    let reset_patch = hl
        .update_from_edit(
            lines.len(),
            72,
            74,
            |i| lines[i].as_str(),
            &mut reset_budget,
        )
        .expect("fixed transition reset from overflow depth must succeed");
    assert_eq!(reset_patch.lines[0].entry_state.overflow_depth, 9);
    assert_eq!(
        reset_patch.lines[0].exit_state,
        LexerState::ground(ground_id)
    );
    assert_eq!(reset_patch.lines[0].exit_state.overflow_depth, 0);
}

#[test]
fn wave12a_flatten_non_overlapping_tier3_differential_and_deep_overlap_stress() {
    use alloc::vec::Vec;

    // Independent point-by-point reference oracle over integer unit intervals `[x, x+1)`.
    fn oracle_pointwise<F>(
        spans: &[HighlightSpan],
        mut resolve_scope: F,
    ) -> Vec<(u32, core::ops::Range<usize>)>
    where
        F: FnMut(RuleId) -> Option<u32>,
    {
        let mut mapped: Vec<(usize, usize, u16, usize, u32)> = Vec::new();
        let mut max_end = 0usize;
        for (order, sp) in spans.iter().enumerate() {
            if sp.start >= sp.end {
                continue;
            }
            if let Some(scope) = resolve_scope(sp.rule_id) {
                max_end = max_end.max(sp.end);
                mapped.push((sp.start, sp.end, sp.depth, order, scope));
            }
        }
        let mut out: Vec<(u32, core::ops::Range<usize>)> = Vec::new();
        for x in 0..max_end {
            let mut best: Option<(u16, usize, usize, u32)> = None;
            for &(s, e, d, ord, sc) in &mapped {
                if s <= x && x < e {
                    let w = e - s;
                    let wins = match best {
                        None => true,
                        Some((bd, bw, bord, _)) => {
                            d > bd || (d == bd && (w < bw || (w == bw && ord > bord)))
                        }
                    };
                    if wins {
                        best = Some((d, w, ord, sc));
                    }
                }
            }
            if let Some((_, _, _, sc)) = best {
                if let Some(last) = out.last_mut() {
                    if last.0 == sc && last.1.end == x {
                        last.1.end = x + 1;
                        continue;
                    }
                }
                out.push((sc, x..(x + 1)));
            }
        }
        out
    }

    let mk = |rule: u32, depth: u16, start: usize, end: usize| HighlightSpan {
        rule_id: RuleId(rule),
        depth,
        start,
        end,
    };

    // 1. Targeted Tier 3 edge cases: partial overlap, non-consecutive identical
    //    ranges, width/depth/order tie-breaks, zero-width, reversed, gaps, None scopes.
    let targeted: &[(&str, &[HighlightSpan])] = &[
        (
            "partial_overlap_width_tiebreak",
            &[
                mk(1, 1, 0, 6),
                mk(2, 1, 3, 8),
                mk(3, 1, 5, 11),
                mk(4, 2, 4, 7),
            ],
        ),
        (
            "non_consecutive_identical_and_order_ties",
            &[
                mk(1, 2, 2, 6),
                mk(2, 1, 0, 10),
                mk(3, 2, 2, 6),
                mk(4, 1, 2, 6),
                mk(5, 2, 4, 8),
            ],
        ),
        (
            "adjacent_same_scope_coalescing_and_gaps",
            &[
                mk(7, 1, 0, 5),
                mk(7, 1, 2, 7),
                mk(99, 5, 3, 4),
                mk(7, 2, 10, 10),
                mk(7, 2, 12, 9),
                mk(7, 1, 7, 9),
                mk(8, 1, 12, 16),
                mk(7, 2, 13, 15),
            ],
        ),
        (
            "reverse_order_with_deep_overlap",
            &[
                mk(1, 1, 10, 20),
                mk(2, 1, 5, 15),
                mk(3, 1, 0, 10),
                mk(4, 3, 8, 12),
                mk(5, 2, 6, 14),
            ],
        ),
    ];
    for &(label, spans) in targeted {
        let actual = flatten_non_overlapping(spans, |r| if r.0 == 99 { None } else { Some(r.0) });
        let expected = oracle_pointwise(spans, |r| if r.0 == 99 { None } else { Some(r.0) });
        assert_eq!(actual, expected, "targeted parity mismatch on `{label}`");
    }

    // 2. Deterministic pseudo-random differential fuzzing across 200 cases forcing Tier 3.
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed
    };
    for case_idx in 0..200usize {
        let count = (next_u64() as usize % 36) + 4;
        let mut spans = Vec::with_capacity(count);
        for _ in 0..count {
            let a = (next_u64() as usize) % 40;
            let b = (next_u64() as usize) % 40;
            let depth = (next_u64() as u16) % 5;
            let rule = match (next_u64() as u32) % 9 {
                0 => 99, // transparent (None)
                k => k,
            };
            spans.push(mk(rule, depth, a, b));
        }
        let actual =
            flatten_non_overlapping(&spans, |r| if r.0 == 99 { None } else { Some(r.0) });
        let expected = oracle_pointwise(&spans, |r| if r.0 == 99 { None } else { Some(r.0) });
        assert_eq!(actual, expected, "differential parity mismatch on seed case {case_idx}");
    }

    // 3. Deep-partial-overlap stress test: 8,000 mutually overlapping spans
    //    forcing Tier 3 (`O(N log N)` lazy-deletion BinaryHeap).
    let n = 8_000usize;
    let width = 4_000usize;
    let mut stress_spans = Vec::with_capacity(n);
    for i in 0..n {
        // Equal depth and equal width -> later index `i` strictly beats earlier `j < i`
        // wherever both overlap, creating O(N) simultaneously active spans across the middle.
        stress_spans.push(mk((i % 7 + 1) as u32, 1, i, i + width));
    }
    let flat = flatten_non_overlapping(&stress_spans, |r| Some(r.0));
    assert!(!flat.is_empty());
    assert_eq!(flat.first().unwrap().1.start, 0);
    assert_eq!(flat.last().unwrap().1.end, n - 1 + width);
    for w in flat.windows(2) {
        assert_eq!(
            w[0].1.end, w[1].1.start,
            "contiguous overlap stress must have zero gaps and zero overlaps"
        );
        assert_ne!(w[0].0, w[1].0, "adjacent identical scopes must coalesce");
    }
    // At coordinate `x` in `0..n`, span `x` is the latest span starting <= x, so scope is `(x % 7 + 1)`.
    for (i, item) in flat.iter().enumerate().take(20) {
        assert_eq!(*item, ((i % 7 + 1) as u32, i..(i + 1)));
    }
    // Tail `[n-1 .. n-1+width)` is dominated exclusively by the final span `n - 1`.
    let last_expected_scope = ((n - 1) % 7 + 1) as u32;
    assert_eq!(
        flat.last().unwrap(),
        &(last_expected_scope, (n - 1)..(n - 1 + width))
    );
}

#[test]
fn wave12c_named_capture_backreferences_kk_p2_02() {
    let d = RegexFlags::default();
    let a = RegexFlags { ascii: true, ..d };
    let ic = RegexFlags { ignore_case: true, ..d };
    let sig = RegexFlags { sigspace: true, ..d };
    let toka = RegexFlags { ratchet: true, ascii: true, ..d };
    let opts = GrammarOptions::default();

    // 1. Standalone `$<name>` matching, XML tag backtracking, quantifiers, `:s`, `:i`, and NFC.
    {
        let xml = RegexProgram::compile("'<' $<tag>=[<alpha> <alnum>*] '>' .*? '</' $<tag> '>'", d).unwrap();
        let mut b = 100_000usize;
        let m = xml.find_first("<a><b>hi</b></a>", &mut b).unwrap().expect("xml match");
        assert_eq!(m.text, "<a><b>hi</b></a>");
        assert_eq!(m.captures.get("tag").map(String::as_str), Some("a"));

        let mut b2 = 100_000usize;
        assert!(xml.find_first("<a>hi</b>", &mut b2).unwrap().is_none());

        // Postfix quantifiers and `:s` sigspace after `$<name>`.
        let rep_rx = RegexProgram::compile("$<ch>=[<alpha>] $<ch>+", a).unwrap();
        let mut b3 = 100_000usize;
        assert_eq!(rep_rx.find_first("abbbx", &mut b3).unwrap().map(|m| m.text), Some("bbb".to_string()));

        let sig_rx = RegexProgram::compile("$<w>=<alpha>+ $<w>", sig).unwrap();
        let mut b4 = 100_000usize;
        assert_eq!(sig_rx.find_first("foo bar bar baz", &mut b4).unwrap().map(|m| m.text), Some("bar bar".to_string()));

        // Re-binding and backtracking restore previous binding.
        let bt_rx = RegexProgram::compile("$<x>='a' [ $<x>='b' 'z' | $<x> ]", d).unwrap();
        let mut b5 = 100_000usize;
        assert_eq!(bt_rx.find_first("aa", &mut b5).unwrap().map(|m| m.text), Some("aa".to_string()));

        // Case-insensitive and NFC canonical equivalence on `$<name>`.
        let nfc_rx = RegexProgram::compile("$<e>=['é'] '-' $<e>", d).unwrap();
        let mut b6 = 100_000usize;
        assert_eq!(nfc_rx.find_first("é-e\u{0301}", &mut b6).unwrap().map(|m| m.text), Some("é-e\u{0301}".to_string()));

        let ic_rx = RegexProgram::compile("$<k>=<alpha>+ '=' $<k>", ic).unwrap();
        let mut b7 = 100_000usize;
        assert_eq!(ic_rx.find_first("Foo=fOO", &mut b7).unwrap().map(|m| m.text), Some("Foo=fOO".to_string()));

        // Lookahead and lookbehind referencing `$<name>`.
        let la_rx = RegexProgram::compile("$<w>=[<alpha>+] <?before ':' $<w>>", a).unwrap();
        let mut b8 = 100_000usize;
        assert_eq!(la_rx.find_first("abc:def ghi:ghi", &mut b8).unwrap().map(|m| m.text), Some("ghi".to_string()));

        let lb_rx = RegexProgram::compile("$<w>=[<alpha>+] ':' <alpha>+ <?after $<w> ':' $<w>>", a).unwrap();
        let mut b9 = 100_000usize;
        assert_eq!(lb_rx.find_first("ab:cd ef:ef", &mut b9).unwrap().map(|m| m.text), Some("ef:ef".to_string()));

        // Goal matching `~` with `$<name>` closer and expected-closer diagnostic.
        let goal_rx = RegexProgram::compile("$<delim>=['|' | '#'] ~ $<delim> <alpha>+", a).unwrap();
        let mut g_goal = BTreeMap::new();
        g_goal.insert("top".to_string(), Arc::new(goal_rx));
        let cg_goal = CompiledGrammar::compile(g_goal).unwrap();
        let mut bg1 = 100_000usize;
        assert!(cg_goal.parse_spans("top", "|hello|", opts, &mut bg1).is_ok());
        let mut bg2 = 100_000usize;
        let err = cg_goal.parse_spans("top", "|hello#", opts, &mut bg2).unwrap_err();
        assert!(err.message.contains("'|'"), "goal closer error should mention actual captured delimiter: {}", err.message);
    }

    // 2. Compile-time scoping errors for unbound, self-referential, and cross-branch `$<name>`.
    assert!(RegexProgram::compile("$<missing>", d).is_err());
    assert!(RegexProgram::compile("$<tag>=[$<tag>]", d).is_err());
    assert!(RegexProgram::compile("[ $<a_cap>='a' | $<a_cap> ]", d).is_err());
    assert!(RegexProgram::compile("[ $<a_cap>='a' || $<a_cap> ]", d).is_err());
    assert!(RegexProgram::compile("<?before $<a_cap>='a'> $<a_cap>", d).is_err());
    // Allowed: bound in one branch of alternation, referenced afterward (may be unset at runtime).
    assert!(RegexProgram::compile("[ $<a_cap>='a' | $<b_cap>='b' ] $<a_cap>", d).is_ok());

    // 3. Grammar subrule binding, `<sym>`, `<ident>`, FLAT mode DFA guard, recursive rule isolation,
    //    and LTM UnsetBackref across 3-way parity (DFA vs no-DFA vs uncompiled).
    let mut g = BTreeMap::new();
    g.insert("tag".to_string(), Arc::new(RegexProgram::compile("<alpha>+", toka).unwrap()));
    g.insert("ident".to_string(), Arc::new(RegexProgram::compile("<alpha> [ <alnum> | '_' ]*", toka).unwrap()));
    g.insert("elem".to_string(), Arc::new(RegexProgram::compile("'<' <tag> '>' [ <elem> | <digit>+ ] '</' $<tag> '>'", d).unwrap()));
    g.insert("id_dup".to_string(), Arc::new(RegexProgram::compile("<ident> '=' $<ident>", a).unwrap()));
    g.insert("id_cap".to_string(), Arc::new(RegexProgram::compile("$<id>=<ident> '=' $<id>", a).unwrap()));
    g.insert("pair".to_string(), Arc::new(RegexProgram::compile("<*>", d).unwrap()));
    g.insert("pair:sym<eq>".to_string(), Arc::new(RegexProgram::compile_with_sym("<sym> ':' $<sym>", d, Some("==")).unwrap()));
    g.insert("pair:sym<ne>".to_string(), Arc::new(RegexProgram::compile_with_sym("<sym> ':' $<sym>", d, Some("!=")).unwrap()));
    g.insert("flat_tok".to_string(), Arc::new(RegexProgram::compile("[ <tag> | 'x' ] '-' $<tag> | <digit>+", toka).unwrap()));
    g.insert("ltm_unset".to_string(), Arc::new(RegexProgram::compile("[ $<a_cap>='a' | $<b_cap>='b' ] $<a_cap> | 'bb'", d).unwrap()));

    let cg = CompiledGrammar::compile(g.clone()).unwrap();
    let cg_nd = cg.without_ltm_dfa();
    let mut rule_ids = BTreeMap::new();
    for i in 0..cg.rule_count() {
        let rid = RuleId(i as u32);
        rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
    }

    for (rule, hay, expect_ok) in [
        ("elem", "<a><b>42</b></a>", true),
        ("elem", "<a><b>42</a></b>", false),
        ("elem", "<a><b>42</b></c>", false),
        ("id_dup", "foo_1=foo_1", true),
        ("id_dup", "foo_1=bar_2", false),
        ("id_cap", "foo_1=foo_1", true),
        ("id_cap", "foo_1=bar_2", false),
        ("pair", "==:==", true),
        ("pair", "!=:!=", true),
        ("pair", "==:!=", false),
        ("flat_tok", "abc-abc", true),
        ("flat_tok", "abc-def", false),
        ("flat_tok", "x-x", false),
        ("flat_tok", "123", true),
        ("ltm_unset", "aa", true),
        ("ltm_unset", "bb", true),
    ] {
        let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
        let r1 = cg.parse_spans(rule, hay, opts, &mut b1).map_err(|e| *e);
        let r2 = cg_nd.parse_spans(rule, hay, opts, &mut b2).map_err(|e| *e);
        let (r3, _) = parse_grammar_spans(&g, rule, hay, opts, &mut b3, false);
        assert_eq!(r1.is_ok(), expect_ok, "unexpected ok on `{rule}` / `{hay}`");
        assert_eq!(r1, r2, "DFA vs no-DFA mismatch on `{rule}` / `{hay}`");
        assert_eq!(r1, r3, "DFA vs uncompiled mismatch on `{rule}` / `{hay}`");
    }

    // Verify FLAT highlight mode records `<tag>` needed by `$<tag>` even with LTM-DFA enabled.
    let flat_id = cg.rule_id("flat_tok").unwrap();
    let hay_flat = "foo-foo 99 bar-bar x-x";
    let (mut s1b, mut s2b, mut s3b) = (200_000, 200_000, 200_000);
    let s1 = cg.scan_highlights(flat_id, hay_flat, 0, hay_flat.len(), SliceContext::full_document(), opts, &mut s1b).unwrap();
    let s2 = cg_nd.scan_highlights(flat_id, hay_flat, 0, hay_flat.len(), SliceContext::full_document(), opts, &mut s2b).unwrap();
    let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, "flat_tok", hay_flat, 0, hay_flat.len(), SliceContext::full_document(), opts, &mut s3b).unwrap();
    assert_eq!(s1, s2, "FLAT named-backref DFA vs no-DFA mismatch");
    assert_eq!(s1, s3, "FLAT named-backref DFA vs uncompiled mismatch");
    assert!(s1.spans.iter().any(|sp| sp.rule_id == flat_id && sp.start == 0 && sp.end == 7));
    assert!(s1.spans.iter().any(|sp| sp.rule_id == flat_id && sp.start == 11 && sp.end == 18));
}

#[test]
fn wave12c_barrier_compositional_unicode_crlf_ws_ident_sep_parity() {
    let uni = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };
    let rule_u = RegexFlags { ratchet: true, sigspace: true, ascii: false, ..RegexFlags::default() };
    let rule_a = RegexFlags { ratchet: true, sigspace: true, ascii: true, ..RegexFlags::default() };
    let greedy_u = RegexFlags::default();
    let opts = GrammarOptions::default();

    let mut g = BTreeMap::new();
    // Default `<ws>` (no custom `ws` rule) exercises `GUARD_NOT_WORD_INTERNAL` and non-tail `<ws>`.
    g.insert("item".to_string(), Arc::new(RegexProgram::compile("<*>", uni).unwrap()));
    g.insert("item:sym<kw_let>".to_string(), Arc::new(RegexProgram::compile("'let' <ident> '=' <digit>+", rule_a).unwrap()));
    g.insert("item:sym<kw_fn>".to_string(), Arc::new(RegexProgram::compile("'fn' '(' ')'", rule_u).unwrap()));
    g.insert("item:sym<ws_tail>".to_string(), Arc::new(RegexProgram::compile("'end' <ws>", uni).unwrap()));
    g.insert("item:sym<nl>".to_string(), Arc::new(RegexProgram::compile("\\R", uni).unwrap()));
    g.insert("item:sym<non_nl>".to_string(), Arc::new(RegexProgram::compile("'#' \\N+", uni).unwrap()));
    g.insert("item:sym<sp>".to_string(), Arc::new(RegexProgram::compile("\\s+", uni).unwrap()));
    g.insert("item:sym<cafe>".to_string(), Arc::new(RegexProgram::compile("'café'", uni).unwrap()));
    g.insert("item:sym<e_circ>".to_string(), Arc::new(RegexProgram::compile("'ế'", uni).unwrap()));
    g.insert("item:sym<arrow>".to_string(), Arc::new(RegexProgram::compile("'→'", uni).unwrap()));
    g.insert("item:sym<jp>".to_string(), Arc::new(RegexProgram::compile("'日本語'", uni).unwrap()));
    g.insert("item:sym<sep0>".to_string(), Arc::new(RegexProgram::compile("'[' <digit>* %% ',' ']'", greedy_u).unwrap()));
    g.insert("item:sym<sep1>".to_string(), Arc::new(RegexProgram::compile("'{' <ident>+ % '.' '}'", rule_a).unwrap()));
    g.insert("item:sym<dot>".to_string(), Arc::new(RegexProgram::compile(".", uni).unwrap()));

    let cg = CompiledGrammar::compile(g.clone()).unwrap();
    let cg_nd = cg.without_ltm_dfa();
    let item_id = cg.rule_id("item").unwrap();
    let mut rule_ids = BTreeMap::new();
    for i in 0..cg.rule_count() {
        let rid = RuleId(i as u32);
        rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
    }

    let cases = [
        "let x = 42",
        "letx = 42",
        "fn ()",
        "fn()",
        "end   ",
        "endx",
        "end(",
        "\r\n",
        "\r",
        "\rx",
        "\n\r",
        "# comment\r\nnext",
        "café",
        "cafe\u{0301}",
        "café\u{0301}",
        "ê\u{0301}",
        "ế",
        "→",
        "日本語",
        "🇰🇷",
        "👨‍👩‍👧‍👦",
        "한글",
        "\u{212A}",
        "\u{037E}",
        "\u{00A0}\u{2028}\u{2029}",
        "[]",
        "[,]",
        "[1,2,3]",
        "[1,2,3,]",
        "{a.b.c}",
        "{a.b.}",
    ];
    for hay in cases {
        let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
        let r1 = cg.parse_spans("item", hay, opts, &mut b1).map_err(|e| *e);
        let r2 = cg_nd.parse_spans("item", hay, opts, &mut b2).map_err(|e| *e);
        let (r3, _) = parse_grammar_spans(&g, "item", hay, opts, &mut b3, false);
        assert_eq!(r1, r2, "parse DFA vs no-DFA mismatch on `{hay:?}`");
        assert_eq!(r1, r3, "parse DFA vs uncompiled mismatch on `{hay:?}`");

        let (mut s1b, mut s2b, mut s3b) = (300_000, 300_000, 300_000);
        let s1 = cg.scan_highlights(item_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s1b).unwrap();
        let s2 = cg_nd.scan_highlights(item_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s2b).unwrap();
        let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, "item", hay, 0, hay.len(), SliceContext::full_document(), opts, &mut s3b).unwrap();
        assert_eq!(s1, s2, "scan DFA vs no-DFA mismatch on `{hay:?}`");
        assert_eq!(s1, s3, "scan DFA vs uncompiled mismatch on `{hay:?}`");
    }
}

#[test]
fn wave12c_pathological_highlight_resilience_subline_clip_and_transparent() {
    let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
    let uni = RegexFlags { ratchet: true, ascii: false, ..RegexFlags::default() };

    // Grammar with outer proto dispatcher `tok`, comment mode push/pop transitions,
    // whitespace `ws`, keywords, identifiers, numbers, and strings.
    let mut g = BTreeMap::new();
    g.insert("open_cmt".to_string(), Arc::new(RegexProgram::compile("'/*'", toka).unwrap()));
    g.insert("close_cmt".to_string(), Arc::new(RegexProgram::compile("'*/'", toka).unwrap()));
    g.insert("cmt_body".to_string(), Arc::new(RegexProgram::compile("<close_cmt> | <-[\n*]>+ | '*'", uni).unwrap()));
    g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<*>", uni).unwrap()));
    g.insert("tok:sym<cmt>".to_string(), Arc::new(RegexProgram::compile("<open_cmt>", toka).unwrap()));
    g.insert("tok:sym<kw>".to_string(), Arc::new(RegexProgram::compile("[ 'let' | 'fn' | 'return' ] >>", toka).unwrap()));
    g.insert("tok:sym<str>".to_string(), Arc::new(RegexProgram::compile(r#"'"' <-["\n]>* '"'"#, uni).unwrap()));
    g.insert("tok:sym<id>".to_string(), Arc::new(RegexProgram::compile("<alpha> [ <alnum> | '_' ]*", toka).unwrap()));
    g.insert("tok:sym<num>".to_string(), Arc::new(RegexProgram::compile("<digit>+", toka).unwrap()));
    g.insert("tok:sym<ws>".to_string(), Arc::new(RegexProgram::compile(r"\s+", toka).unwrap()));
    g.insert("tok:sym<punct>".to_string(), Arc::new(RegexProgram::compile("<[=;,(){}+-]>", toka).unwrap()));

    let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
    let tok_id = cg.rule_id("tok").unwrap();
    let cmt_body_id = cg.rule_id("cmt_body").unwrap();
    let open_cmt_id = cg.rule_id("open_cmt").unwrap();
    let close_cmt_id = cg.rule_id("close_cmt").unwrap();
    let ws_id = cg.rule_id("tok:sym<ws>").unwrap();
    let kw_id = cg.rule_id("tok:sym<kw>").unwrap();

    // 1. Short line (< SUBLINE_CHECKPOINT_STRIDE) keeps zero sub-line checkpoint storage.
    let opts = GrammarOptions {
        max_steps: 50_000_000,
        max_bytes: 16 * 1024 * 1024,
        max_alloc_bytes: 8 * 1024 * 1024,
        ..GrammarOptions::default()
    };
    let mut hl_short = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, opts);
    let mut b_short = 100_000usize;
    let _ = hl_short.highlight_viewport(1, 0, 1, |_| "let x = 42;", &mut b_short).unwrap();
    assert_eq!(hl_short.subline_checkpoint_count(0), 0);

    // 2. Minified 256 KiB single line with UTF-8 strings and embedded `/* ... */` transitions.
    let chunk = "let café_1 = \"日本語_str\"; /* cmt */ return 12345; ";
    let repeats = (262_144 / chunk.len()) + 2;
    let mut big_line = String::with_capacity(repeats * chunk.len());
    for _ in 0..repeats {
        big_line.push_str(chunk);
    }
    assert!(big_line.len() >= 256 * 1024);

    let make_hl = |transparent: &[RuleId]| {
        IncrementalHighlighter::new(Arc::clone(&cg), tok_id, opts)
            .with_transition(open_cmt_id, TransitionTarget::Push { target_rule: cmt_body_id, params: alloc::vec::Vec::new() })
            .with_transition(close_cmt_id, TransitionTarget::Pop)
            .with_transparent_rules(transparent)
    };

    // Reference full-line highlight.
    let mut hl_ref = make_hl(&[]);
    let mut b_ref = 50_000_000usize;
    let vp_ref = hl_ref.highlight_viewport(1, 0, 1, |_| big_line.as_str(), &mut b_ref).unwrap();
    assert!(
        !vp_ref.truncated,
        "unexpected truncation: {:?}, spans={}, rem_budget={b_ref}",
        vp_ref.lines[0].truncated_by,
        vp_ref.lines[0].spans.len()
    );
    let full_steps = 50_000_000usize - b_ref;
    let full_spans = &vp_ref.lines[0].spans;
    assert!(
        hl_ref.subline_checkpoint_count(0) >= big_line.len() / SUBLINE_CHECKPOINT_STRIDE - 2,
        "expected dense 4 KiB sub-line checkpoints, got {}",
        hl_ref.subline_checkpoint_count(0)
    );

    // Horizontal viewport clipping on clean line matches full-line spans clipped to aligned window
    // (including mid-UTF-8 byte offsets and straddling tokens) and does O(stride) work.
    let clip_windows = [
        (0usize, 80usize),
        (5, 35), // starts mid-"café" / mid-token and straddles UTF-8 string
        (240_000, 240_220),
        (big_line.len() - 120, big_line.len()),
    ];
    for &(raw_s, raw_e) in &clip_windows {
        let mut s = raw_s.min(big_line.len());
        while s > 0 && !big_line.is_char_boundary(s) { s -= 1; }
        let mut e = raw_e.min(big_line.len());
        while e < big_line.len() && !big_line.is_char_boundary(e) { e += 1; }
        let expected: alloc::vec::Vec<HighlightSpan> = full_spans
            .iter()
            .filter_map(|&sp| {
                if sp.end <= s || sp.start >= e {
                    return None;
                }
                let ns = sp.start.max(s);
                let ne = sp.end.min(e);
                (ns < ne).then_some(HighlightSpan { start: ns, end: ne, ..sp })
            })
            .collect();

        let mut b_win = 50_000_000usize;
        let lh = hl_ref
            .highlight_line_range(1, 0, (raw_s, raw_e), |_| big_line.as_str(), &mut b_win)
            .unwrap()
            .expect("clipped line highlight must succeed");
        let win_steps = 50_000_000usize - b_win;
        assert_eq!(lh.spans, expected, "clipped window ({raw_s}..{raw_e}) diverged from full line");
        assert_eq!(lh.exit_state, vp_ref.lines[0].exit_state);
        if raw_s >= 200_000 {
            assert!(
                win_steps * 15 < full_steps,
                "clean sub-line scroll at {raw_s} used {win_steps} steps vs full {full_steps}"
            );
        }
    }

    // 3. `apply_intra_line_edit` retains prefix checkpoints < edit_byte_offset, re-lexes
    //    incrementally in far fewer steps than full-line, and updates spans accurately.
    let edit_pos = (230_000 / chunk.len()) * chunk.len();
    assert_eq!(&big_line[edit_pos..edit_pos + 3], "let");
    let before_cp_count = hl_ref.subline_checkpoint_count(0);
    hl_ref.apply_intra_line_edit(0, edit_pos);
    let after_cp_count = hl_ref.subline_checkpoint_count(0);
    assert!(after_cp_count > 0 && after_cp_count < before_cp_count);

    let mut edited_line = big_line.clone();
    edited_line.replace_range(edit_pos..edit_pos + 3, "fn ");

    let mut b_inc = 50_000_000usize;
    let lh_inc = hl_ref
        .highlight_line_range(1, 0, (edit_pos, edit_pos + 120), |_| edited_line.as_str(), &mut b_inc)
        .unwrap()
        .expect("intra-line edit highlight must succeed");
    let inc_steps = 50_000_000usize - b_inc;
    assert!(
        inc_steps * 4 < full_steps,
        "intra-line edit near end used {inc_steps} steps vs full {full_steps}"
    );
    // Cross-check against fresh full-line highlight of `edited_line`.
    let mut hl_fresh = make_hl(&[]);
    let mut b_fresh = 50_000_000usize;
    let vp_fresh = hl_fresh.highlight_viewport(1, 0, 1, |_| edited_line.as_str(), &mut b_fresh).unwrap();
    let expected_edited: alloc::vec::Vec<HighlightSpan> = vp_fresh.lines[0]
        .spans
        .iter()
        .filter_map(|&sp| {
            if sp.end <= edit_pos || sp.start >= edit_pos + 120 { return None; }
            let ns = sp.start.max(edit_pos);
            let ne = sp.end.min(edit_pos + 120);
            (ns < ne).then_some(HighlightSpan { start: ns, end: ne, ..sp })
        })
        .collect();
    assert_eq!(lh_inc.spans, expected_edited);
    assert_eq!(lh_inc.exit_state, vp_fresh.lines[0].exit_state);

    // 4. `transparent_mask` / `with_transparent_rules` / `scan_highlights_filtered`
    //    suppresses outer wrapper and whitespace spans before billing while preserving
    //    transitions on transparent trigger rules and zero-span off-screen repair.
    let sample = "let a = 1; /* inside */ return 2;";
    let mut b_unfilt = 200_000usize;
    let unfilt = cg.scan_highlights(tok_id, sample, 0, sample.len(), SliceContext::full_document(), opts, &mut b_unfilt).unwrap();
    let mut b_filt = 200_000usize;
    let filt = cg.scan_highlights_filtered(
        tok_id, &[], &[tok_id, ws_id], sample, 0, sample.len(), SliceContext::full_document(), opts, &mut b_filt,
    ).unwrap();
    let manual_filt: alloc::vec::Vec<HighlightSpan> = unfilt
        .spans
        .iter()
        .copied()
        .filter(|sp| sp.rule_id != tok_id && sp.rule_id != ws_id)
        .collect();
    assert_eq!(filt.spans, manual_filt);
    assert!(filt.spans.len() < unfilt.spans.len());

    // Tight alloc budget where unfiltered fails with OutputLimitExceeded, while
    // transparent filtering skips billing transparent spans and succeeds cleanly.
    let many_ws = "let a = 1; ".repeat(80);
    let tight_bytes = 25 * core::mem::size_of::<HighlightSpan>() * 20;
    let tight_opts = GrammarOptions { max_alloc_bytes: tight_bytes, max_steps: 2_000_000, ..GrammarOptions::default() };
    let mut b_t1 = 2_000_000usize;
    let res_unfilt_tight = cg.scan_highlights(tok_id, &many_ws, 0, many_ws.len(), SliceContext::full_document(), tight_opts, &mut b_t1).unwrap();
    let mut b_t2 = 2_000_000usize;
    let res_filt_tight = cg.scan_highlights_filtered(
        tok_id, &[], &[tok_id, ws_id], &many_ws, 0, many_ws.len(), SliceContext::full_document(), tight_opts, &mut b_t2,
    ).unwrap();
    assert!(res_unfilt_tight.truncated_by.is_some(), "unfiltered scan should hit tight alloc cap");
    assert!(res_filt_tight.truncated_by.is_none(), "filtered scan should succeed within tight alloc cap");

    // Transparent rule that is ALSO a transition trigger (`open_cmt_id`) must STILL push `cmt_body_id`
    // while emitting ZERO spans for `tok_id`, `ws_id`, or `open_cmt_id`.
    let mut hl_trans = make_hl(&[tok_id, ws_id, open_cmt_id]);
    let doc_lines = ["let x = /*", "still in comment", "*/ return 9;"];
    let mut b_tr = 500_000usize;
    let vp_tr = hl_trans
        .highlight_viewport(doc_lines.len(), 0, doc_lines.len(), |i| doc_lines[i], &mut b_tr)
        .unwrap();
    assert!(!vp_tr.truncated);
    assert_eq!(vp_tr.lines[0].exit_state.rule, cmt_body_id);
    assert_eq!(vp_tr.lines[1].entry_state.rule, cmt_body_id);
    assert_eq!(vp_tr.lines[2].exit_state.rule, tok_id);
    for lh in &vp_tr.lines {
        assert!(
            lh.spans.iter().all(|sp| sp.rule_id != tok_id && sp.rule_id != ws_id && sp.rule_id != open_cmt_id),
            "transparent rules leaked into output spans: {:?}",
            lh.spans
        );
    }
    assert!(vp_tr.lines[0].spans.iter().any(|sp| sp.rule_id == kw_id));
    assert!(vp_tr.lines[2].spans.iter().any(|sp| sp.rule_id == kw_id));

    // Off-screen prefix repair (`!emit_spans`) with tight `max_alloc_bytes` succeeds
    // across 200 long off-screen lines both without transitions and with transitions.
    let long_offscreen = "let a = 1; fn b() { return 2; } ".repeat(20);
    let tiny_offscreen_opts = GrammarOptions { max_alloc_bytes: 8 * 1024, max_steps: 5_000_000, ..GrammarOptions::default() };
    let mut hl_notrans = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, tiny_offscreen_opts);
    let mut b_nt = 20_000_000usize;
    let vp_nt = hl_notrans
        .highlight_viewport(201, 200, 201, |i| if i < 200 { long_offscreen.as_str() } else { "let z = 7;" }, &mut b_nt)
        .unwrap();
    assert!(!vp_nt.truncated && vp_nt.lines.len() == 1 && vp_nt.lines[0].truncated_by.is_none());

    let long_cmt_offscreen = "/* c */ let a = 1; ".repeat(30);
    let mut hl_wtrans = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, tiny_offscreen_opts)
        .with_transition(open_cmt_id, TransitionTarget::Push { target_rule: cmt_body_id, params: alloc::vec::Vec::new() })
        .with_transition(close_cmt_id, TransitionTarget::Pop);
    let mut b_wt = 20_000_000usize;
    let vp_wt = hl_wtrans
        .highlight_viewport(201, 200, 201, |i| if i < 200 { long_cmt_offscreen.as_str() } else { "let z = 7;" }, &mut b_wt)
        .unwrap();
    assert!(!vp_wt.truncated && vp_wt.lines.len() == 1 && vp_wt.lines[0].truncated_by.is_none());
}

#[test]
fn wave12c_r1_a_h1_parser_bound_named_caps_undo_trail_and_b_l1_conj_isolation() {
    let d = RegexFlags::default();

    // A-H1: ~60 KiB pattern with 500 distinct named captures followed by hundreds of
    // nested `[x]` groups and `|x` / `||x` / `&x` branches must compile cleanly in O(N log N)
    // without quadratic `BTreeSet<String>` cloning.
    let mut big = String::with_capacity(62_000);
    for i in 0..500usize {
        big.push_str(&alloc::format!("$<c{i}>='a' "));
    }
    for _ in 0..800usize {
        big.push_str("[ 'x' ] ");
    }
    big.push_str("[ 'y'");
    for _ in 0..800usize {
        big.push_str(" | 'x'");
    }
    big.push_str(" ] ");
    big.push_str("[ 'z'");
    for _ in 0..400usize {
        big.push_str(" || 'w'");
    }
    big.push_str(" ] $<c0> $<c499>");
    assert!(big.len() <= crate::regex::MAX_REGEX_PATTERN_BYTES);
    #[cfg(feature = "std")]
    let t0 = std::time::Instant::now();
    let compiled_big = RegexProgram::compile(&big, d)
        .expect("large pattern with 500 named captures and many groups/branches must compile");
    #[cfg(feature = "std")]
    {
        let elapsed = t0.elapsed();
        assert!(
            elapsed < core::time::Duration::from_secs(2),
            "60 KiB pattern with 500 named captures took unexpectedly long: {elapsed:?}"
        );
    }
    assert!(compiled_big.source.len() == big.len());

    // Undo-trail re-binding and scope preservation across `|`, `||`, `&`, `~`, `<?before>`, `<?after>`.
    assert!(RegexProgram::compile("$<x>='a' [ $<x>='b' | $<x> ] $<x>", d).is_ok());
    assert!(RegexProgram::compile("$<x>='a' [ $<y>='b' $<x>='c' | $<y> ]", d).is_err());
    assert!(RegexProgram::compile("$<x>='a' [ $<y>='b' | $<z>='c' ] $<x> $<y> $<z>", d).is_ok());
    assert!(RegexProgram::compile("$<x>='a' ~ $<y>='b' $<x>", d).is_ok());
    assert!(RegexProgram::compile("$<x>='a' ~ $<y>='b' $<y>", d).is_err());
    assert!(RegexProgram::compile("$<x>='a' ~ $<y>='b' $<z>='c' $<x> $<y> $<z>", d).is_ok());
    assert!(RegexProgram::compile("$<x>='a' ~ $<x>='b' $<x>", d).is_ok());
    assert!(RegexProgram::compile("$<x>='a' <?before $<x>='b' $<y>='c'> $<x>", d).is_ok());
    assert!(RegexProgram::compile("$<x>='a' <?before $<x>='b' $<y>='c'> $<y>", d).is_err());
    assert!(RegexProgram::compile("$<x>='a' <?after $<x>='b' $<y>='c'> $<x>", d).is_ok());
    assert!(RegexProgram::compile("$<x>='a' <?after $<x>='b' $<y>='c'> $<y>", d).is_err());

    // B-L1: Unordered `&` isolates `$<name>` across branches (unioning after `&`),
    // while ordered `&&` propagates bindings left-to-right.
    assert!(
        RegexProgram::compile("$<x>='a'+? & $<x>", d).is_err(),
        "unordered `&` must reject cross-branch `$<x>` reference"
    );
    let seq_conj = RegexProgram::compile("$<x>='a'+? && $<x>", d)
        .expect("ordered `&&` must allow left-to-right `$<x>` reference");
    let mut b1 = 100_000usize;
    let m1 = seq_conj.find_first("aa", &mut b1).unwrap().expect("`&&` match");
    assert_eq!(m1.text, "a");

    let union_conj = RegexProgram::compile("[ $<x>='a'+ & $<y>='a'+ ] '-' $<x> '-' $<y>", d)
        .expect("bindings from `&` branches must be visible after `&` finishes");
    let mut b2 = 100_000usize;
    let m2 = union_conj.find_first("aa-aa-aa", &mut b2).unwrap().expect("post-`&` union match");
    assert_eq!(m2.text, "aa-aa-aa");
}

#[test]
fn wave12c_r1_b_h1_ltm_stale_named_backrefs_and_lookaround_barriers() {
    let d = RegexFlags::default();
    let a = RegexFlags { ascii: true, ..d };
    let toka = RegexFlags { ratchet: true, ascii: true, ..d };
    let opts = GrammarOptions::default();

    // Standalone cases A & B.
    for (pat, flags, hay, expected) in [
        ("$<x>='a' [ $<x>='b' ':' $<x> | 'z' ]", a, "ab:b", Some("ab:b")),
        ("$<x>='a' [ $<x>='b' ':' $<x> | 'z' ]", a, "ab:a", None),
        ("$<x>='a' [ $<x>='b' ':' $<x> | 'z' ]", a, "az", Some("az")),
        ("[ $<w>=<alpha>+ <?before ':' $<w>> ':' $<w> ] | 'z'", a, "a:a", Some("a:a")),
        ("[ $<w>=<alpha>+ <?before ':' $<w>> ':' $<w> ] | 'z'", toka, "a:a", Some("a:a")),
        ("[ $<w>=<alpha>+ <?before ':' $<w>> ':' $<w> ] | 'z'", a, "ab:ab", Some("ab:ab")),
        ("[ $<w>=<alpha>+ <?before ':' $<w>> ':' $<w> ] | 'z'", a, "a:b", None),
        ("[ $<w>=<alpha>+ ':' <?after $<w> ':'> 'a' ] | 'z'", a, "a:a", Some("a:a")),
        ("[ $<w>=<alpha>+ ':' <?after $<w> ':'> 'a' ] | 'z'", toka, "a:a", Some("a:a")),
        ("[ $<w>=<alpha>+ ':' <?after $<w> ':'> 'a' ] | 'z'", a, "b:a", Some("b:a")),
        ("[ $<w>=<alpha>+ ':' <?after $<w> ':'> 'a' ] | 'z'", a, "b:c", None),
        ("[ $<w>=<alpha>+ ':' <alpha>+ <?after $<w> ':' $<w>> ] | 'z'", a, "ab:ab", Some("ab:ab")),
        ("[ $<w>=<alpha>+ ':' <alpha>+ <?after $<w> ':' $<w>> ] | 'z'", a, "ab:cd", None),
        ("[ $<w>=<alpha>+ <!before ':' $<w>> ':' $<w> ] | 'z'", a, "a:a", None),
        ("[ $<w>=<alpha>+ <!before ':' $<w>> ':' <alpha>+ ] | 'z'", a, "a:a", None),
        ("[ $<w>=<alpha>+ <!before ':' $<w>> ':' <alpha>+ ] | 'z'", a, "a:b", Some("a:b")),
        ("$<w>='a' [ $<w>='b' <?before ':' $<w>> ':' $<w> | 'z' ]", a, "ab:b", Some("ab:b")),
        ("$<w>='a' [ $<w>='b' ':' <?after $<w> ':'> 'b' | 'z' ]", a, "ab:b", Some("ab:b")),
    ] {
        let rx = RegexProgram::compile(pat, flags).unwrap();
        let mut b = 100_000usize;
        let got = rx.find_first(hay, &mut b).unwrap().map(|m| m.text);
        assert_eq!(got.as_deref(), expected, "standalone mismatch on `{pat}` / `{hay}`");
    }

    // 3-way grammar parity (CompiledGrammar DFA-on vs DFA-off vs uncompiled VM) on Cases A & B.
    let mut g = BTreeMap::new();
    g.insert("tag".to_string(), Arc::new(RegexProgram::compile("<alpha>", toka).unwrap()));
    g.insert("case_a1".to_string(), Arc::new(RegexProgram::compile("$<x>='a' [ $<x>='b' ':' $<x> | 'z' ]", a).unwrap()));
    g.insert("case_a2".to_string(), Arc::new(RegexProgram::compile("<tag> [ <tag> ':' $<tag> | 'z' ]", toka).unwrap()));
    g.insert("case_b1".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ <?before ':' $<w>> ':' $<w> ] | 'z'", a).unwrap()));
    g.insert("case_b1_tok".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ <?before ':' $<w>> ':' $<w> ] | 'z'", toka).unwrap()));
    g.insert("case_b2".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ ':' <?after $<w> ':'> 'a' ] | 'z'", a).unwrap()));
    g.insert("case_b2_tok".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ ':' <?after $<w> ':'> 'a' ] | 'z'", toka).unwrap()));
    g.insert("case_b3_neg".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ <!before ':' $<w>> ':' $<w> ] | 'z'", a).unwrap()));
    g.insert("case_b3_ok".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ <!before ':' $<w>> ':' <alpha>+ ] | 'z'", a).unwrap()));
    g.insert("case_b_bar".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ <?before ':' $<w>> 'x' ] | 'a'", toka).unwrap()));
    g.insert("case_b_bar_cut".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ :: <?before ':' $<w>> 'x' ] | 'a'", toka).unwrap()));
    g.insert("case_b_bar_win".to_string(), Arc::new(RegexProgram::compile("[ $<w>=<alpha>+ <?before ':' $<w>> ] | 'a'", toka).unwrap()));
    g.insert("case_b_stale_la".to_string(), Arc::new(RegexProgram::compile("$<w>='a' [ $<w>='b' <?before ':' $<w>> ':' $<w> | 'z' ]", toka).unwrap()));
    g.insert("case_b_stale_lb".to_string(), Arc::new(RegexProgram::compile("$<w>='a' [ $<w>='b' ':' <?after $<w> ':'> 'b' | 'z' ]", toka).unwrap()));

    let cg = CompiledGrammar::compile(g.clone()).unwrap();
    let cg_nd = cg.without_ltm_dfa();
    let mut rule_ids = BTreeMap::new();
    for i in 0..cg.rule_count() {
        let rid = RuleId(i as u32);
        rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
    }

    for (rule, hay, expect_len) in [
        ("case_a1", "ab:b", Some(4)),
        ("case_a1", "ab:a", None),
        ("case_a1", "az", Some(2)),
        ("case_a2", "ab:b", Some(4)),
        ("case_a2", "ab:a", None),
        ("case_a2", "az", Some(2)),
        ("case_b1", "a:a", Some(3)),
        ("case_b1", "a:b", None),
        ("case_b1", "z", Some(1)),
        ("case_b1_tok", "a:a", Some(3)),
        ("case_b1_tok", "a:b", None),
        ("case_b2", "a:a", Some(3)),
        ("case_b2", "b:a", Some(3)),
        ("case_b2", "b:c", None),
        ("case_b2_tok", "a:a", Some(3)),
        ("case_b3_neg", "a:a", None),
        ("case_b3_neg", "z", Some(1)),
        ("case_b3_ok", "a:a", None),
        ("case_b3_ok", "a:b", Some(3)),
        ("case_b_bar", "ab", Some(1)),
        ("case_b_bar", "a", Some(1)),
        ("case_b_bar_cut", "ab", None),
        ("case_b_bar_cut", "a", Some(1)),
        ("case_b_bar_win", "ab:ab", Some(2)),
        ("case_b_stale_la", "ab:b", Some(4)),
        ("case_b_stale_la", "ab:a", None),
        ("case_b_stale_lb", "ab:b", Some(4)),
        ("case_b_stale_lb", "ab:a", None),
    ] {
        let (mut b1, mut b2, mut b3) = (200_000, 200_000, 200_000);
        let r1 = cg.parse_spans(rule, hay, opts, &mut b1).map_err(|e| *e);
        let r2 = cg_nd.parse_spans(rule, hay, opts, &mut b2).map_err(|e| *e);
        let (r3, _) = parse_grammar_spans(&g, rule, hay, opts, &mut b3, false);
        assert_eq!(
            r1.as_ref().ok().map(|s| s.end - s.start),
            expect_len,
            "unexpected match length on `{rule}` / `{hay}`: {r1:?}"
        );
        assert_eq!(r1, r2, "DFA vs no-DFA mismatch on `{rule}` / `{hay}`");
        assert_eq!(r1, r3, "DFA vs uncompiled mismatch on `{rule}` / `{hay}`");

        // Also verify FLAT highlight mode 3-way parity.
        let rid = cg.rule_id(rule).unwrap();
        let (mut f1, mut f2, mut f3) = (200_000, 200_000, 200_000);
        let s1 = cg.scan_highlights(rid, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut f1).unwrap();
        let s2 = cg_nd.scan_highlights(rid, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut f2).unwrap();
        let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, rule, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut f3).unwrap();
        assert_eq!(s1, s2, "FLAT DFA vs no-DFA mismatch on `{rule}` / `{hay}`");
        assert_eq!(s1, s3, "FLAT DFA vs uncompiled mismatch on `{rule}` / `{hay}`");
    }
}

#[test]
fn wave12c_r1_b_m1_builtin_assertion_named_backreferences() {
    let a = RegexFlags { ascii: true, ..RegexFlags::default() };
    let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
    let opts = GrammarOptions::default();

    // Standalone built-in assertion backreferences without custom grammar overrides
    // match accurately while keeping user-facing `captures` clean of implicit builtin tags.
    let rx_ident = RegexProgram::compile("<ident> '=' $<ident>", a).unwrap();
    let mut b = 100_000usize;
    let m_id = rx_ident.find_first("foo=foo", &mut b).unwrap().expect("ident backref match");
    assert_eq!(m_id.text, "foo=foo");
    assert!(m_id.captures.is_empty());
    let mut b2 = 100_000usize;
    assert!(rx_ident.find_first("foo=bar", &mut b2).unwrap().is_none());

    let rx_digit = RegexProgram::compile("<digit> '-' $<digit>", a).unwrap();
    let mut b3 = 100_000usize;
    let m_dig = rx_digit.find_first("5-5", &mut b3).unwrap().expect("digit backref match");
    assert_eq!(m_dig.text, "5-5");
    assert!(m_dig.captures.is_empty());
    let mut b4 = 100_000usize;
    assert!(rx_digit.find_first("5-6", &mut b4).unwrap().is_none());

    let rx_digit_rep = RegexProgram::compile("<digit>+ '-' $<digit>", a).unwrap();
    let mut b5 = 100_000usize;
    assert_eq!(
        rx_digit_rep.find_first("125-5", &mut b5).unwrap().map(|m| m.text),
        Some("125-5".to_string())
    );
    let mut b6 = 100_000usize;
    assert!(rx_digit_rep.find_first("125-1", &mut b6).unwrap().is_none());

    let rx_alpha = RegexProgram::compile("<alpha> '-' $<alpha>", a).unwrap();
    let mut b7 = 100_000usize;
    assert_eq!(
        rx_alpha.find_first("a-a", &mut b7).unwrap().map(|m| m.text),
        Some("a-a".to_string())
    );
    let mut b8 = 100_000usize;
    assert!(rx_alpha.find_first("a-b", &mut b8).unwrap().is_none());

    // Unrelated regexes without `$<ident>` / `$<digit>` must keep `captures` clean.
    let rx_plain = RegexProgram::compile("<ident> '=' <digit>+", a).unwrap();
    let mut b9 = 100_000usize;
    let m_plain = rx_plain.find_first("foo=42", &mut b9).unwrap().expect("plain match");
    assert!(m_plain.captures.is_empty());

    let rx_other = RegexProgram::compile("$<k>=<ident> '=' $<v>=<digit>+ ' ' $<k>", a).unwrap();
    let mut b10 = 100_000usize;
    let m_other = rx_other.find_first("foo=42 foo", &mut b10).unwrap().expect("other cap match");
    assert_eq!(m_other.captures.get("k").map(String::as_str), Some("foo"));
    assert_eq!(m_other.captures.get("v").map(String::as_str), Some("42"));
    assert!(!m_other.captures.contains_key("ident"));
    assert!(!m_other.captures.contains_key("digit"));

    // Grammar WITHOUT custom `ident`/`digit` overrides across 3-way CST and FLAT parity.
    let mut g = BTreeMap::new();
    g.insert(
        "top".to_string(),
        Arc::new(
            RegexProgram::compile("[ <ident> | '@' ] '=' $<ident> | [ <digit> | '#' ] '-' $<digit>", toka)
                .unwrap(),
        ),
    );
    let cg = CompiledGrammar::compile(g.clone()).unwrap();
    let cg_nd = cg.without_ltm_dfa();
    let mut rule_ids = BTreeMap::new();
    for i in 0..cg.rule_count() {
        let rid = RuleId(i as u32);
        rule_ids.insert(cg.rule_name(rid).unwrap().to_string(), rid);
    }
    let top_id = cg.rule_id("top").unwrap();
    for (hay, expect_ok) in [
        ("foo=foo", true),
        ("foo=bar", false),
        ("5-5", true),
        ("5-6", false),
        ("@=@", false),
        ("#-#", false),
    ] {
        let (mut c1, mut c2, mut c3) = (200_000, 200_000, 200_000);
        let r1 = cg.parse_spans("top", hay, opts, &mut c1).map_err(|e| *e);
        let r2 = cg_nd.parse_spans("top", hay, opts, &mut c2).map_err(|e| *e);
        let (r3, _) = parse_grammar_spans(&g, "top", hay, opts, &mut c3, false);
        assert_eq!(r1.is_ok(), expect_ok, "unexpected ok on builtin backref grammar / `{hay}`");
        assert_eq!(r1, r2, "DFA vs no-DFA mismatch on `{hay}`");
        assert_eq!(r1, r3, "DFA vs uncompiled mismatch on `{hay}`");

        let (mut f1, mut f2, mut f3) = (200_000, 200_000, 200_000);
        let s1 = cg.scan_highlights(top_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut f1).unwrap();
        let s2 = cg_nd.scan_highlights(top_id, hay, 0, hay.len(), SliceContext::full_document(), opts, &mut f2).unwrap();
        let s3 = scan_grammar_highlights_prechecked(&g, &rule_ids, "top", hay, 0, hay.len(), SliceContext::full_document(), opts, &mut f3).unwrap();
        assert_eq!(s1, s2, "FLAT DFA vs no-DFA mismatch on `{hay}`");
        assert_eq!(s1, s3, "FLAT DFA vs uncompiled mismatch on `{hay}`");
    }
}

#[test]
fn wave12d_p2_encapsulation_nested_alias_schema_conj_pos_backref_and_implicit_cap() {
    use alloc::collections::BTreeSet;

    let a = RegexFlags { ascii: true, ..RegexFlags::default() };

    // 1. KK2-P2-01: RegexProgram `&self` accessors expose metadata cleanly.
    let prog = RegexProgram::compile_full("(<alpha>+) $0", a, Some("kw"), &[String::from("delim")])
        .expect("compile_full");
    assert_eq!(prog.source(), "(<alpha>+) $0");
    assert_eq!(prog.flags(), a);
    assert_eq!(prog.sym_literal(), Some("kw"));
    assert_eq!(prog.params(), &[String::from("delim")]);
    assert!(prog.has_backrefs());
    assert!(matches!(prog.root(), RxNode::Seq(_)));

    // 2. KK2-P1-06: Nested named captures mirror runtime innermost-wins aliasing.
    let rules: BTreeSet<String> = ["expr", "a", "b"].into_iter().map(String::from).collect();
    let nested_only = RegexProgram::compile("$<outer>=[ $<inner>=<expr> ]", a).unwrap();
    let s1 = nested_only.extract_rule_schema(&rules);
    assert_eq!(s1.subrules.get("inner"), Some(&(String::from("expr"), RuleCard::One)));
    assert_eq!(s1.subrules.get("expr"), Some(&(String::from("expr"), RuleCard::One)));
    assert!(!s1.subrules.contains_key("outer"));
    assert_eq!(s1.captures.get("outer"), Some(&RuleCard::One));
    assert_eq!(s1.captures.get("inner"), Some(&RuleCard::One));

    let nested_plus_unaliased = RegexProgram::compile("$<outer>=[ $<inner>=<a> <b> ]", a).unwrap();
    let s2 = nested_plus_unaliased.extract_rule_schema(&rules);
    assert_eq!(s2.subrules.get("inner"), Some(&(String::from("a"), RuleCard::One)));
    assert_eq!(s2.subrules.get("outer"), Some(&(String::from("b"), RuleCard::One)));
    assert_eq!(s2.subrules.get("a"), Some(&(String::from("a"), RuleCard::One)));
    assert_eq!(s2.subrules.get("b"), Some(&(String::from("b"), RuleCard::One)));

    let nested_alt_partial = RegexProgram::compile("$<outer>=[ $<inner>=<a> | <a> ]", a).unwrap();
    let s3 = nested_alt_partial.extract_rule_schema(&rules);
    assert_eq!(s3.subrules.get("inner"), Some(&(String::from("a"), RuleCard::ZeroOrOne)));
    assert_eq!(s3.subrules.get("outer"), Some(&(String::from("a"), RuleCard::ZeroOrOne)));
    assert_eq!(s3.subrules.get("a"), Some(&(String::from("a"), RuleCard::One)));

    // 3. KK2-P2-02: Positional backrefs are isolated across unordered `&` branches
    //    while distinct branches allocate disjoint slots visible after the conjunction.
    assert!(
        RegexProgram::compile("('a'+?) & $0", a).is_err(),
        "`('a'+?) & $0` must be rejected at parse time"
    );
    assert!(
        RegexProgram::compile("('a') & [ ('b') $0 ]", a).is_err(),
        "sibling `&` branch must not see `$0` bound in another branch"
    );
    assert!(
        RegexProgram::compile("'(' ~ (')') $0", a).is_err(),
        "goal body must not see positional capture bound inside closing goal"
    );
    let rx_conj_distinct = RegexProgram::compile("[ ('a'+) & ('a'+) ] '-' $0 '-' $1", a)
        .expect("distinct `&` slots after conjunction");
    let mut b = 100_000usize;
    let m_conj = rx_conj_distinct
        .find_first("aa-aa-aa", &mut b)
        .unwrap()
        .expect("conj distinct slots match");
    assert_eq!(m_conj.text, "aa-aa-aa");
    assert_eq!(
        m_conj.pos,
        vec![Some(String::from("aa")), Some(String::from("aa"))]
    );
    let rx_conj_self = RegexProgram::compile("('a' 'a') & [ ('a') $1 ]", a)
        .expect("branch-local positional backref in second `&` branch");
    let mut b_self = 100_000usize;
    assert_eq!(
        rx_conj_self.find_first("aa", &mut b_self).unwrap().map(|m| m.text),
        Some(String::from("aa"))
    );
    let rx_seq_conj = RegexProgram::compile("('a'+?) && $0", a)
        .expect("sequential `&&` may still reference earlier `$0`");
    let mut b_seq = 100_000usize;
    assert_eq!(
        rx_seq_conj.find_first("aa", &mut b_seq).unwrap().map(|m| m.text),
        Some(String::from("a"))
    );

    // 4. KK2-P2-04: Explicit `$<digit>='x'` stays intact in user-facing captures while
    //    bare `<digit>` satisfies `$<digit>` without leaking into `RegexMatch`, `SpanNode`,
    //    `FlatCst`, or `TraceEvent` captures, and `disasm` formats cleanly.
    let rx_mixed = RegexProgram::compile("$<digit>='x' <digit> '-' $<digit>", a).unwrap();
    let mut b_mix = 100_000usize;
    let m_mix = rx_mixed
        .find_first("x5-5", &mut b_mix)
        .unwrap()
        .expect("mixed explicit + implicit builtin backref");
    assert_eq!(m_mix.text, "x5-5");
    assert_eq!(m_mix.captures.get("digit").map(String::as_str), Some("x"));
    assert_eq!(m_mix.captures.len(), 1);
    let mut b_mix2 = 100_000usize;
    assert!(rx_mixed.find_first("x5-6", &mut b_mix2).unwrap().is_none());

    let mut g = BTreeMap::new();
    g.insert("top".to_string(), Arc::new(rx_mixed.clone()));
    g.insert(
        "bare".to_string(),
        Arc::new(RegexProgram::compile("<digit> '-' $<digit>", a).unwrap()),
    );
    let cg = CompiledGrammar::compile(g).unwrap();
    let disasm = cg.disassemble_rule("bare").expect("disasm bare");
    assert!(disasm.contains("implicit"));
    let mut tb = 100_000usize;
    let (res_bare, trace_bare) =
        cg.parse_spans_traced("bare", "7-7", GrammarOptions::default(), &mut tb, true);
    let bare_node = res_bare.expect("bare grammar match");
    assert!(bare_node.captures.is_empty());
    assert!(bare_node.captures_all.is_empty());
    assert!(trace_bare.iter().all(|ev| ev.captures.is_empty()));

    let mut tb2 = 100_000usize;
    let (res_top, trace_top) =
        cg.parse_spans_traced("top", "x7-7", GrammarOptions::default(), &mut tb2, true);
    let top_node = res_top.expect("top grammar match");
    assert_eq!(top_node.captures.get("digit"), Some(&(0, 1)));
    assert_eq!(top_node.captures_all.get("digit"), Some(&vec![(0, 1)]));
    assert!(trace_top.iter().any(|ev| {
        ev.kind == TraceEventKind::Match && ev.captures.get("digit").map(String::as_str) == Some("x")
    }));
}

#[test]
fn wave12e_in_body_leading_mid_sequence_branch_and_group_adverbs() {
    use super::ast::{RegexFlags, RxNode};
    use super::compiled::CompiledGrammar;

    let tok_a = RegexFlags {
        ratchet: true,
        ascii: true,
        ..RegexFlags::default()
    };
    let rule_a = RegexFlags {
        ratchet: true,
        sigspace: true,
        ascii: true,
        ..RegexFlags::default()
    };

    // 1. Leading modifiers (chained and whitespace-separated, with leading whitespace/comments)
    //    fold cleanly into `effective_flags` and strip the folded prefix from `source`
    //    so `Display` never duplicates adverbs.
    let rx_lead = RegexProgram::compile("  ;; header comment\n  :!a:i ;; mid comment\n  :!r 'café' ", tok_a)
        .expect("leading adverbs must compile");
    assert!(!rx_lead.flags().ascii);
    assert!(rx_lead.flags().ignore_case);
    assert!(!rx_lead.flags().ratchet);
    assert_eq!(rx_lead.source(), "'café' ");
    assert_eq!(alloc::format!("{}", rx_lead), "/:i 'café' /");

    let rx_spaced = RegexProgram::compile(" :a :i 'abc' ", RegexFlags::default())
        .expect("whitespace-separated leading adverbs must compile");
    assert!(rx_spaced.flags().ascii && rx_spaced.flags().ignore_case);
    assert_eq!(rx_spaced.source(), "'abc' ");
    assert_eq!(alloc::format!("{}", rx_spaced), "/:i:a 'abc' /");

    // 2. Mid-sequence modifiers (`{ 'foo' :i 'bar' 'baz' }`, `rule` + `:!s`) do not emit
    //    double `SigSpace` around modifier pragmas.
    let rx_mid = RegexProgram::compile(" 'foo' :i 'bar' 'baz' ", rule_a)
        .expect("mid-sequence :i inside rule must compile");
    if let RxNode::Seq(items) = rx_mid.root() {
        assert_eq!(items.len(), 3, "expected [Literal, SigSpace, WithFlags], got {:?}", items);
        assert!(matches!(items[0], RxNode::Literal(_)));
        assert!(matches!(items[1], RxNode::SigSpace));
        if let RxNode::WithFlags { flags, body } = &items[2] {
            assert!(flags.ignore_case && flags.sigspace && flags.ascii);
            if let RxNode::Seq(inner) = body.as_ref() {
                // Must start with `'bar'`, NOT a second `SigSpace`.
                assert!(matches!(inner[0], RxNode::Literal(_)), "got {:?}", inner);
                assert!(matches!(inner[1], RxNode::SigSpace), "got {:?}", inner);
                assert!(matches!(inner[2], RxNode::Literal(_)), "got {:?}", inner);
            } else {
                panic!("expected Seq inside WithFlags, got {:?}", body);
            }
        } else {
            panic!("expected WithFlags tail, got {:?}", items[2]);
        }
    } else {
        panic!("expected Seq root, got {:?}", rx_mid.root());
    }
    let mut b = 100_000;
    assert!(rx_mid.find_first("foo BAR BAZ", &mut b).unwrap().is_some());
    assert!(rx_mid.find_first("FOO BAR BAZ", &mut b).unwrap().is_none());

    // `rule` with leading `:!s` disables sigspace cleanly.
    let rx_nosig = RegexProgram::compile(" :!s 'a' 'b' ", rule_a).expect(":!s must compile");
    assert!(!rx_nosig.flags().sigspace);
    assert!(rx_nosig.find_first("ab", &mut b).unwrap().is_some());
    assert!(rx_nosig.find_first("a b", &mut b).unwrap().is_none());

    // 3. Per-branch inline modifiers (`{ :a \d+ | :!a \d+ }`, `{ \d+ | :a \w+ }`, `(:i 'a' | 'b')`).
    let rx_branch = RegexProgram::compile(" :a 'x' \\d+ | :!a 'y' \\d+ ", RegexFlags::default())
        .expect("per-branch :a / :!a must compile");
    assert!(rx_branch.flags().ascii);
    assert!(rx_branch.find_first("x42", &mut b).unwrap().is_some());
    assert!(rx_branch.find_first("x\u{0664}\u{0662}", &mut b).unwrap().is_none());
    assert!(rx_branch.find_first("y\u{0664}\u{0662}", &mut b).unwrap().is_some());

    let rx_branch2 = RegexProgram::compile(" 'x' \\d+ | :a 'y' \\d+ ", RegexFlags::default())
        .expect("second-branch :a must compile");
    assert!(!rx_branch2.flags().ascii);
    assert!(rx_branch2.find_first("x\u{0664}", &mut b).unwrap().is_some());
    assert!(rx_branch2.find_first("y4", &mut b).unwrap().is_some());
    assert!(rx_branch2.find_first("y\u{0664}", &mut b).unwrap().is_none());

    let rx_cap_group = RegexProgram::compile("(:i 'a' | 'b')", RegexFlags::default())
        .expect("capturing group leading :i must compile");
    let m_a = rx_cap_group.find_first("A", &mut b).unwrap().expect("match A");
    let m_b = rx_cap_group.find_first("B", &mut b).unwrap().expect("match B");
    assert_eq!(m_a.pos[0].as_deref(), Some("A"));
    assert_eq!(m_b.pos[0].as_deref(), Some("B"));

    // 4. Postfix ratchet quantifiers remain intact (`+:` / `*:` / `?:` / `** 2:`).
    for pat in ["'a'+: 'b'", "'a'*: 'b'", "'a'?: 'b'", "'a' ** 2: 'b'", "'a'+: :i 'b'"] {
        let rx = RegexProgram::compile(pat, RegexFlags::default())
            .unwrap_or_else(|e| panic!("postfix ratchet pattern `{pat}` failed: {e}"));
        assert!(rx.find_first("aab", &mut b).unwrap().is_some());
    }

    // 5. Unknown inline adverbs are rejected cleanly across leading, mid-seq, `[...]`, and `(...)`.
    for bad in [
        ":bogus 'a'",
        ":!bogus 'a'",
        ":! 'a'",
        "'a' :bogus 'b'",
        "[:bogus 'a']",
        "(:bogus 'a')",
        "[:! 'a']",
    ] {
        assert!(
            RegexProgram::compile(bad, RegexFlags::default()).is_err(),
            "malformed/unknown inline adverb must be rejected: {bad}"
        );
    }

    // 6. `vm/ltm_dfa.rs::node_all_ascii_budgeted` computes `all_ascii_mode` accurately
    //    when `[:a ...]` wraps a non-`:a` rule and when `[:!a ...]` appears inside a `:a` rule.
    let uni = RegexFlags {
        ratchet: true,
        ..RegexFlags::default()
    };
    let mut g_uni_ascii_wrap = BTreeMap::new();
    g_uni_ascii_wrap.insert(
        "leaf".to_string(),
        Arc::new(RegexProgram::compile("[:a <digit>+]", uni).unwrap()),
    );
    g_uni_ascii_wrap.insert(
        "d1".to_string(),
        Arc::new(RegexProgram::compile("<leaf>", tok_a).unwrap()),
    );
    g_uni_ascii_wrap.insert(
        "d2".to_string(),
        Arc::new(RegexProgram::compile("<d1>", tok_a).unwrap()),
    );
    g_uni_ascii_wrap.insert(
        "d3".to_string(),
        Arc::new(RegexProgram::compile("<d2>", tok_a).unwrap()),
    );
    g_uni_ascii_wrap.insert(
        "d4".to_string(),
        Arc::new(RegexProgram::compile("<d3>", tok_a).unwrap()),
    );
    g_uni_ascii_wrap.insert(
        "top".to_string(),
        Arc::new(RegexProgram::compile("<d4> | 'x'", tok_a).unwrap()),
    );
    let cg_wrap = CompiledGrammar::compile(g_uni_ascii_wrap).expect("compile wrapped ascii grammar");
    assert!(
        cg_wrap
            .bytecode
            .ltm_dfas
            .first()
            .expect("expected compiled LTM-DFA")
            .all_ascii_mode,
        "[:a <digit>+] inside non-:a rule must compute all_ascii_mode == true"
    );

    // 7. Standalone `/:a ^ <[0..9a..f]> ** 64 $ /` compiles via `compile_with_inline_adverbs`.
    let sha_rx = RegexProgram::compile_with_inline_adverbs(":a ^ <[0..9a..f]> ** 64 $ ")
        .expect("sha256 regex must compile");
    assert!(sha_rx.flags().ascii);
    let good_hex = "0123456789abcdef".repeat(4);
    let short_hex = "0123456789abcdef".repeat(3);
    let bad_uni_hex = format!("{}\u{0660}", "0".repeat(63));
    assert!(sha_rx.find_first(&good_hex, &mut b).unwrap().is_some());
    assert!(sha_rx.find_first(&short_hex, &mut b).unwrap().is_none());
    assert!(sha_rx.find_first(&bad_uni_hex, &mut b).unwrap().is_none());
}

#[test]
fn wave12e_pass2_regex_adverb_dos_empty_sigspace_ratchet_lookaround_and_comments() {
    use super::ast::RegexFlags;
    use super::program::{split_inline_regex_adverbs, MAX_REGEX_PATTERN_BYTES};

    let mut b = 100_000usize;

    // 1. `RegexFlags::parse_adverbs` skips `;;` line comments and Unicode whitespace
    //    identically to `split_inline_regex_adverbs`, while rejecting single `;`.
    let raw_commented = ";; leading note\n :a ;;; mid comment\n :i\u{00A0}:s 'ok'";
    let (adv_slice, rest_slice) = split_inline_regex_adverbs(raw_commented);
    assert_eq!(rest_slice, "'ok'");
    let parsed_adv = RegexFlags::parse_adverbs(adv_slice)
        .expect("parse_adverbs must handle comments and Unicode whitespace");
    assert!(parsed_adv.ascii && parsed_adv.ignore_case && parsed_adv.sigspace && !parsed_adv.ratchet);
    let trail_comment = RegexFlags::parse_adverbs(";;;; header\n :a ;; trailing")
        .expect("parse_adverbs must handle leading and trailing comments");
    assert!(trail_comment.ascii && !trail_comment.ignore_case);
    assert!(RegexProgram::compile("; single semi\n'ok'", RegexFlags::default()).is_err());
    assert!(RegexFlags::parse_adverbs("; single semi\n:a").is_err());

    // 2. DoS bounds: patterns exceeding `MAX_REGEX_PATTERN_BYTES` fail cleanly, and
    //    > 64 alternating mid-sequence modifiers hit `MAX_RX_PARSE_DEPTH` without stack overflow.
    let over_pat = format!(":a :i {}", "'a'".repeat(MAX_REGEX_PATTERN_BYTES / 3 + 10));
    assert!(over_pat.len() > MAX_REGEX_PATTERN_BYTES);
    assert!(RegexProgram::compile_with_inline_adverbs(&over_pat).is_err());
    assert!(RegexProgram::compile(&over_pat, RegexFlags::default()).is_err());

    let deep_mods = ":i 'a' :!i 'a' ".repeat(40);
    let depth_err = RegexProgram::compile(&deep_mods, RegexFlags::default())
        .expect_err("deeply alternating mid-sequence modifiers must hit MAX_RX_PARSE_DEPTH");
    assert!(
        depth_err.to_string().contains("maximum parser depth"),
        "unexpected error: {depth_err}"
    );

    // 3. Empty-body modifiers (`:a` and `[:a]`) compile cleanly and match empty string.
    let empty_top = RegexProgram::compile(" :a ", RegexFlags::default())
        .expect("empty body after leading :a must compile");
    assert!(empty_top.flags().ascii);
    assert_eq!(empty_top.find_first("abc", &mut b).unwrap().unwrap().text, "");

    let empty_grp = RegexProgram::compile("[:a]", RegexFlags::default())
        .expect("empty bracket group with :a must compile");
    assert_eq!(empty_grp.find_first("abc", &mut b).unwrap().unwrap().text, "");

    // 4. Sigspace transitions (`token { 'a' :s 'b' 'c' }` and `rule { 'a' :i 'b' :!i 'c' }`).
    let tok_flags = RegexFlags {
        ratchet: true,
        ..RegexFlags::default()
    };
    let sig_on = RegexProgram::compile(" 'a' :s 'b' 'c' ", tok_flags)
        .expect("token enabling :s mid-sequence must compile");
    assert!(sig_on.find_first("a b c", &mut b).unwrap().is_some());
    assert!(sig_on.find_first("a   b\tc", &mut b).unwrap().is_some());
    assert!(sig_on.find_first("ab c", &mut b).unwrap().is_none());
    assert!(sig_on.find_first("a bc", &mut b).unwrap().is_none());

    let rule_flags = RegexFlags {
        ratchet: true,
        sigspace: true,
        ..RegexFlags::default()
    };
    let rule_toggle = RegexProgram::compile(" 'a' :i 'b' :!i 'c' ", rule_flags)
        .expect("rule toggling :i and :!i mid-sequence must compile");
    assert!(rule_toggle.find_first("a B c", &mut b).unwrap().is_some());
    assert!(rule_toggle.find_first("A B c", &mut b).unwrap().is_none());
    assert!(rule_toggle.find_first("a B C", &mut b).unwrap().is_none());

    // 5. Quantifiers followed by space + inline modifier (`'a'+ :a 'b'`, `'a' ** 2 :a 'b'`)
    //    preserve `:a` as an inline modifier rather than misparsing `:` as postfix ratchet.
    let q_plus_mod = RegexProgram::compile("'a'+ :a \\d+", RegexFlags::default())
        .expect("'a'+ :a \\d+ must compile");
    assert!(q_plus_mod.find_first("aa42", &mut b).unwrap().is_some());
    assert!(q_plus_mod.find_first("aa\u{0664}\u{0662}", &mut b).unwrap().is_none());

    let q_range_mod = RegexProgram::compile("'a' ** 2 :a \\d+", RegexFlags::default())
        .expect("'a' ** 2 :a \\d+ must compile");
    assert!(q_range_mod.find_first("aa42", &mut b).unwrap().is_some());
    assert!(q_range_mod.find_first("aa\u{0664}\u{0662}", &mut b).unwrap().is_none());

    let q_plus_lit = RegexProgram::compile("'a'+ :a 'b'", RegexFlags::default())
        .expect("'a'+ :a 'b' must compile");
    assert!(q_plus_lit.find_first("aab", &mut b).unwrap().is_some());

    let q_range_lit = RegexProgram::compile("'a' ** 2 :a 'b'", RegexFlags::default())
        .expect("'a' ** 2 :a 'b' must compile");
    assert!(q_range_lit.find_first("aab", &mut b).unwrap().is_some());

    // And attached postfix ratchet `+:`, `** 2:` still works cleanly.
    let q_ratchet = RegexProgram::compile("'a' ** 2: :a \\d+", RegexFlags::default())
        .expect("'a' ** 2: :a \\d+ must compile");
    assert!(q_ratchet.find_first("aa9", &mut b).unwrap().is_some());
    assert!(q_ratchet.find_first("aa\u{0669}", &mut b).unwrap().is_none());

    // 6. Lookaround leading modifiers apply across the entire `|` alternation inside
    //    `<?before ...>`, `<!before ...>`, `<?after ...>`, and `<!after ...>` without
    //    leaking flags outside the lookaround.
    let la_pos = RegexProgram::compile("^ <?before :a \\d+ | \\w+> .+", RegexFlags::default())
        .expect("positive lookahead leading :a must compile");
    assert!(la_pos.find_first("123", &mut b).unwrap().is_some());
    assert!(la_pos.find_first("abc", &mut b).unwrap().is_some());
    assert!(la_pos.find_first("\u{0661}\u{0662}", &mut b).unwrap().is_none());
    assert!(la_pos.find_first("привет", &mut b).unwrap().is_none());

    let la_neg = RegexProgram::compile("^ <!before :a \\d+ | \\w+> .+", RegexFlags::default())
        .expect("negative lookahead leading :a must compile");
    assert!(la_neg.find_first("123", &mut b).unwrap().is_none());
    assert!(la_neg.find_first("abc", &mut b).unwrap().is_none());
    assert!(la_neg.find_first("\u{0661}\u{0662}", &mut b).unwrap().is_some());
    assert!(la_neg.find_first("привет", &mut b).unwrap().is_some());

    let lb_pos = RegexProgram::compile("<?after :a \\d | \\w> '!'", RegexFlags::default())
        .expect("positive lookbehind leading :a must compile");
    assert!(lb_pos.find_first("7!", &mut b).unwrap().is_some());
    assert!(lb_pos.find_first("z!", &mut b).unwrap().is_some());
    assert!(lb_pos.find_first("\u{0667}!", &mut b).unwrap().is_none());
    assert!(lb_pos.find_first("я!", &mut b).unwrap().is_none());

    let lb_neg = RegexProgram::compile("<!after :a \\d | \\w> '!'", RegexFlags::default())
        .expect("negative lookbehind leading :a must compile");
    assert!(lb_neg.find_first("7!", &mut b).unwrap().is_none());
    assert!(lb_neg.find_first("z!", &mut b).unwrap().is_none());
    assert!(lb_neg.find_first("\u{0667}!", &mut b).unwrap().is_some());
    assert!(lb_neg.find_first("я!", &mut b).unwrap().is_some());

    // Lookaround leading `:i` applies to both branches without leaking outside.
    let la_ci = RegexProgram::compile("^ <?before :i 'ab' | 'cd'> .. 'x'", RegexFlags::default())
        .expect("lookahead leading :i must compile");
    assert!(la_ci.find_first("ABx", &mut b).unwrap().is_some());
    assert!(la_ci.find_first("CDx", &mut b).unwrap().is_some());
    assert!(la_ci.find_first("CDX", &mut b).unwrap().is_none());

    // 7. Mid-sequence `:s` followed by trailing whitespace at sequence boundary (`/'a' :s /`)
    //    emits trailing `SigSpace` identically to `/:s 'a' /`, and respects `:a` when toggled.
    let rx_lead_s = RegexProgram::compile(":s 'a' ", RegexFlags::default())
        .expect("leading :s with trailing ws must compile");
    let rx_trail_s = RegexProgram::compile("'a' :s ", RegexFlags::default())
        .expect("mid-seq :s at boundary with trailing ws must compile");
    assert_eq!(rx_trail_s.root(), rx_lead_s.root());
    let m_lead = rx_lead_s.find_first("a ", &mut b).unwrap().expect("lead :s matches 'a '");
    let m_trail = rx_trail_s.find_first("a ", &mut b).unwrap().expect("trail :s matches 'a '");
    assert_eq!(m_trail.text, m_lead.text);
    assert_eq!(m_trail.text, "a ");

    let rx_trail_sa = RegexProgram::compile("'a' :s :a ", RegexFlags::default())
        .expect("mid-seq :s :a at boundary with trailing ws must compile");
    let m_sa_ascii = rx_trail_sa
        .find_first("a ", &mut b)
        .unwrap()
        .expect("trail :s :a matches 'a '");
    assert_eq!(m_sa_ascii.text, "a ");
    let m_sa_nbsp = rx_trail_sa
        .find_first("a\u{00A0}", &mut b)
        .unwrap()
        .expect("trail :s :a matches 'a' without consuming NBSP");
    assert_eq!(m_sa_nbsp.text, "a");

    // 8. Mid-sequence modifiers before `::` and `:::` propagate `in_seq` so commits cut
    //    alternations and rules instead of degrading into no-op BareCommit instructions.
    let rx_cut_alt = RegexProgram::compile("[ 'a' :i :: || 'a' 'y' ] $", RegexFlags::default())
        .expect("mid-seq :i :: must compile");
    let rx_cut_rule = RegexProgram::compile("[ 'a' :i ::: || 'a' 'y' ] $", RegexFlags::default())
        .expect("mid-seq :i ::: must compile");
    assert!(rx_cut_alt.find_first("ay", &mut b).unwrap().is_none());
    assert!(rx_cut_rule.find_first("ay", &mut b).unwrap().is_none());
    assert!(rx_cut_alt.find_first("a", &mut b).unwrap().is_some());
    assert!(rx_cut_rule.find_first("a", &mut b).unwrap().is_some());
    assert!(rx_cut_alt.find_first("A", &mut b).unwrap().is_none());
}
