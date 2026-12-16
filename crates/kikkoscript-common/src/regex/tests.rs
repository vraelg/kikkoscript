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
    assert_eq!(m2.pos, vec!["10".to_string()]);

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
            RegexProgram::compile(
                " <?eq($0, 'lambda')> <ident> ':' :: '[' [ <ident> ]* ']' | 'lib.mkDefault' :: <scalar> | <scalar> ",
                rule_a,
            )
            .unwrap(),
        ),
    );
    g.insert(
        "attr".to_string(),
        Arc::new(
            RegexProgram::compile(
                " $<k>=<ident> '=' :: [ <?eq($0, 'pkgs')> <val('lambda')> | <val('scalar')> ] ';' ",
                rule_a,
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
