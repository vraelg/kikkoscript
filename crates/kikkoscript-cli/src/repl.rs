use std::io::{self, BufRead, Write};

use kikkoscript::{kernel, Data, RaisedEffect, ResumeSignal, Session, Source};

fn is_balanced(input: &str) -> bool {
    use kikkoscript::compiler::lex::{
        scan_ad_hoc_regex_span, scan_backtick_end, scan_double_quoted_string_end,
        scan_grammar_rule_body_end, scan_single_quoted_string_end,
    };

    let bytes = input.as_bytes();
    let mut delim_stack: Vec<char> = Vec::new();
    let mut overall_depth: isize = 0;
    let mut i = 0usize;
    let mut prev_non_ws: Option<char> = None;
    let mut prev_word: Option<&str> = None;
    let mut expect_grammar_body = false;

    while i < bytes.len() {
        let ch = input[i..].chars().next().unwrap();
        let cl = ch.len_utf8();

        if ch == '\n' {
            expect_grammar_body = false;
            i += cl;
            continue;
        }
        if ch == ';' {
            // Skip line comment up to '\n'.
            expect_grammar_body = false;
            if let Some(nl_off) = input[i..].find('\n') {
                i += nl_off + 1;
            } else {
                break;
            }
            continue;
        }
        if ch == '{' && expect_grammar_body {
            match scan_grammar_rule_body_end(input, i) {
                Some(end_off) => {
                    i = end_off;
                    expect_grammar_body = false;
                    prev_non_ws = Some('}');
                    prev_word = None;
                    continue;
                }
                None => return false,
            }
        }
        if ch == '"' {
            match scan_double_quoted_string_end(input, i, bytes.len()) {
                Some(end_off) => {
                    i = end_off;
                    prev_non_ws = Some('"');
                    prev_word = None;
                    continue;
                }
                None => return false,
            }
        }
        if ch == '\'' {
            match scan_single_quoted_string_end(input, i, bytes.len()) {
                Some(end_off) => {
                    i = end_off;
                    prev_non_ws = Some('\'');
                    prev_word = None;
                    continue;
                }
                None => return false,
            }
        }
        if ch == '`' {
            match scan_backtick_end(input, i, bytes.len()) {
                Some(end_off) => {
                    i = end_off;
                    prev_non_ws = Some('`');
                    prev_word = None;
                    continue;
                }
                None => return false,
            }
        }
        if ch == '/' {
            if let Some(end_opt) = scan_ad_hoc_regex_span(input, i) {
                match end_opt {
                    Some(end_off) => {
                        i = end_off;
                        prev_non_ws = Some('/');
                        prev_word = None;
                        continue;
                    }
                    None => return false,
                }
            }
        }
        if ch.is_alphabetic() || ch == '_' {
            let start = i;
            i += cl;
            while i < bytes.len() {
                let c = input[i..].chars().next().unwrap();
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            let word = &input[start..i];
            let after_dot = prev_non_ws == Some('.');
            if !after_dot && matches!(word, "token" | "rule" | "regex") {
                expect_grammar_body = true;
            }
            if word == "do" || word == "end" {
                let rest = input[i..].trim_start_matches([' ', '\t']);
                let after_rule_kw = matches!(prev_word, Some("token" | "rule" | "regex"))
                    && rest.starts_with('{');
                let is_field_in_curly = delim_stack.last() == Some(&'{')
                    && (rest.starts_with("::")
                        || (rest.starts_with('=') && !rest.starts_with("==")));
                if !after_dot && !after_rule_kw && !is_field_in_curly {
                    if word == "do" {
                        delim_stack.push('d');
                        overall_depth += 1;
                    } else {
                        delim_stack.pop();
                        overall_depth -= 1;
                    }
                }
            }
            prev_non_ws = word.chars().last();
            prev_word = Some(word);
            continue;
        }
        match ch {
            '(' | '{' | '[' => {
                delim_stack.push(ch);
                overall_depth += 1;
            }
            ')' | '}' | ']' => {
                delim_stack.pop();
                overall_depth -= 1;
            }
            _ => {}
        }
        if !ch.is_whitespace() {
            prev_non_ws = Some(ch);
            prev_word = None;
        }
        i += cl;
    }

    overall_depth <= 0
}

/// Interactive REPL wrapper backed by an incremental [`Session`] (with the
/// standard prelude pre-loaded once and Common Lisp-style interactive restart
/// recovery when an unhandled condition offers live restarts).
struct ReplSession {
    session: Session,
    allow_shell: bool,
}

impl ReplSession {
    fn new(sandbox: bool, allow_shell: bool) -> Result<Self, String> {
        let session = if sandbox {
            Session::sandbox().map_err(|e| e.to_string())?
        } else {
            Session::with_prelude().map_err(|e| e.to_string())?
        };
        Ok(ReplSession {
            session,
            allow_shell: allow_shell && !sandbox,
        })
    }

    fn clear(&mut self) -> Result<(), String> {
        self.session
            .reset_with_prelude()
            .map_err(|e| e.to_string())
    }

    fn type_of(&self, expr: &str) -> Result<String, String> {
        self.session
            .type_of(expr)
            .map(|t| t.to_string())
            .map_err(|e| e.to_string())
    }

    fn format_env(&self) -> Vec<String> {
        let mut lines = Vec::new();
        for name in self.session.user_bindings() {
            let mut_prefix = if self.session.is_mutable(&name) {
                "mut "
            } else {
                ""
            };
            let ty_str = match self.session.type_of(&name) {
                Ok(ty) => ty.to_string(),
                Err(_) => self
                    .session
                    .values()
                    .get(&name)
                    .map(|v| v.format_preview(64))
                    .unwrap_or_else(|| "<unknown>".to_string()),
            };
            lines.push(format!("{}{} :: {}", mut_prefix, name, ty_str));
        }
        lines
    }

    #[cfg(test)]
    fn eval(&mut self, input: &str, out: &mut dyn Write) -> Result<Option<Data>, String> {
        self.eval_interactive(input, out, |_, _| None)
    }

    fn eval_interactive<F>(
        &mut self,
        input: &str,
        out: &mut dyn Write,
        mut pick_restart: F,
    ) -> Result<Option<Data>, String>
    where
        F: FnMut(&RaisedEffect, &Session) -> Option<ResumeSignal>,
    {
        let allow_shell = self.allow_shell;
        let val = self
            .session
            .eval_source(Source::source(input), |mut eff, snap| {
                if let Some(res) = kernel::handle_io(&mut eff, out) {
                    return res.map(ResumeSignal::Value);
                }
                if allow_shell {
                    if let Some(res) = kernel::handle_shell(&mut eff) {
                        return res.map(ResumeSignal::Value);
                    }
                } else if matches!(eff.name(), "Exec-Shell" | "Exec" | "Exec-Proc") {
                    return Err(format!(
                        "Subprocess effect `{}` is disabled by default in `kk repl` (start with `kk repl --allow-shell` to grant subprocess execution)",
                        eff.name()
                    ));
                }
                if eff.is_condition() && !eff.restarts().is_empty() {
                    if let Some(signal) = pick_restart(&eff, snap) {
                        return Ok(signal);
                    }
                }
                Err(eff.format_unhandled())
            })
            .map_err(|e| e.to_string())?;

        if val == Data::Unit {
            Ok(None)
        } else {
            Ok(Some(val))
        }
    }
}

/// Parses a user's interactive restart selection (`"<idx>"`, `"<idx> <expr>"`,
/// `"a"`, or `"abort"`) against `restarts` and evaluates any optional argument
/// expression in the current read-only [`Session`] snapshot.
fn parse_restart_choice(
    line: &str,
    restarts: &[String],
    session: &Session,
) -> Result<Option<ResumeSignal>, String> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed == "a" || trimmed == "abort" {
        return Ok(None);
    }

    let mut parts = trimmed.splitn(2, char::is_whitespace);
    let idx_str = parts.next().unwrap();
    let arg_expr = parts.next().map(str::trim).filter(|s| !s.is_empty());

    let idx: usize = idx_str
        .parse()
        .map_err(|_| format!("Invalid restart index `{}`; enter 0..{} or `a` to abort", idx_str, restarts.len()))?;
    let name = restarts.get(idx).ok_or_else(|| {
        format!(
            "Restart index {} out of range (0..{})",
            idx,
            restarts.len()
        )
    })?;

    let arg = match arg_expr {
        Some(expr) => session
            .eval_expr_readonly(expr)
            .map_err(|e| format!("Failed to evaluate restart argument `{}`:\n{}", expr, e))?,
        None => Data::Unit,
    };

    Ok(Some(ResumeSignal::InvokeRestart(name.clone(), arg)))
}

pub fn repl(sandbox: bool, allow_shell: bool) -> Result<(), String> {
    let mode_note = if sandbox {
        "sandbox mode (bounded steps/memory, no shell, no user macros)"
    } else if allow_shell {
        "shell enabled"
    } else {
        "shell disabled by default"
    };
    println!(
        "KikkoScript {} REPL (prelude loaded, {}; commands: :type, :env, :clear, :reset, :help, :quit / Ctrl-D)",
        env!("CARGO_PKG_VERSION"),
        mode_note
    );

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut session = ReplSession::new(sandbox, allow_shell)?;
    let mut buffer = String::new();

    loop {
        if buffer.is_empty() {
            print!("kk> ");
        } else {
            print!("..  ");
        }
        stdout.flush().map_err(|e| e.to_string())?;

        let mut line = String::new();
        let bytes = reader.read_line(&mut line).map_err(|e| e.to_string())?;
        if bytes == 0 {
            println!();
            break;
        }

        let trimmed = line.trim();
        if buffer.is_empty() {
            if trimmed.is_empty() {
                continue;
            }
            if trimmed == ":quit" || trimmed == ":q" {
                break;
            }
            if trimmed == ":clear" || trimmed == ":reset" {
                session.clear()?;
                println!("Cleared session bindings (standard prelude preserved).");
                continue;
            }
            if trimmed == ":env" {
                let entries = session.format_env();
                if entries.is_empty() {
                    println!("No user bindings defined.");
                } else {
                    for entry in entries {
                        println!("  {}", entry);
                    }
                }
                continue;
            }
            if let Some(expr) = trimmed
                .strip_prefix(":type ")
                .or_else(|| trimmed.strip_prefix(":t "))
            {
                match session.type_of(expr.trim()) {
                    Ok(ty) => println!(":: {}", ty),
                    Err(err) => eprintln!("{}", err),
                }
                continue;
            }
            if trimmed == ":help" || trimmed == ":h" {
                println!("Commands:");
                println!("  :type <expr>  Infer static type and effect row (alias: :t)");
                println!("  :env          List user-defined bindings and their inferred types");
                println!("  :clear        Reset user bindings (keeps standard prelude; alias: :reset)");
                println!("  :help         Show this help");
                println!("  :quit         Exit the REPL");
                println!("When an unhandled condition offers restarts, enter `<index>` or `<index> <expr>` to recover, or `a` to abort.");
                continue;
            }
        }

        buffer.push_str(&line);
        if !is_balanced(&buffer) {
            continue;
        }

        let eval_res = session.eval_interactive(&buffer, &mut stdout, |eff, snap| {
            eprintln!("Condition: {}", eff.format_unhandled());
            eprintln!("Available restarts:");
            for (i, name) in eff.restarts().iter().enumerate() {
                eprintln!("  [{}] :{}", i, name);
            }
            eprintln!("  [a] abort");
            loop {
                eprint!("restart> ");
                let _ = io::stderr().flush();
                let mut choice = String::new();
                match reader.read_line(&mut choice) {
                    Ok(0) | Err(_) => return None,
                    Ok(_) => match parse_restart_choice(&choice, eff.restarts(), snap) {
                        Ok(signal) => return signal,
                        Err(msg) => eprintln!("{}", msg),
                    },
                }
            }
        });

        match eval_res {
            Ok(Some(val)) => println!("= {}", val),
            Ok(None) => {}
            Err(err) => eprintln!("{}", err),
        }
        buffer.clear();
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bracket_balance_handles_strings_and_comments() {
        assert!(is_balanced("1 + 2"));
        assert!(!is_balanced("f = x -> do"));
        assert!(is_balanced("f = x -> do\n  x + 1\nend"));
        assert!(is_balanced("node.end"));
        assert!(is_balanced("Span-Node { start = 0, end = 5 }"));
        assert!(is_balanced("\"unclosed { inside string\""));
        assert!(is_balanced("1 ; do in comment\n"));
        // Nested string interpolation quotes & braces
        assert!(is_balanced("\"hello ${\"world\"}\""));
        assert!(!is_balanced("\"hello ${\"world\""));
        assert!(!is_balanced("\"hello ${1 + (2\""));
        // Multi-quote strings (`"""..."""`, `'''...'''`), `${= expr =}`, `/regex/`, backticks
        assert!(!is_balanced("doc = '''\n    line 1\n"));
        assert!(is_balanced("doc = '''\n    line 1\n    '''\n"));
        assert!(!is_balanced("doc = \"\"\"\n    val = ${1 + 2}\n"));
        assert!(is_balanced("doc = \"\"\"\n    val = ${1 + 2}\n    \"\"\"\n"));
        assert!(!is_balanced("s = \"\"\"\" line 1\n"));
        assert!(is_balanced("s = \"\"\"\" line 1\n\"\"\"\""));
        assert!(!is_balanced("cmd = `echo hi"));
        assert!(is_balanced("cmd = `echo ${name}`"));
        assert!(!is_balanced("pat = /:i cat"));
        assert!(is_balanced("pat = /:i cat/"));
        assert!(!is_balanced("\"x=${= { :a 1 }\""));
        assert!(is_balanced("\"x=${= :a { :a 1 } =}\""));
        assert!(!is_balanced("s = 'unclosed { brace"));
        assert!(!is_balanced("s = 'escaped \\'"));
        assert!(is_balanced("s = 'don\\'t close { brace'"));
        assert!(is_balanced("s = 'trailing backslash \\\\'"));
        assert!(is_balanced("s = \"interp=${ 'a}b' }\""));
        // v2.1 set literals, qualified keywords, `@pub`, and point-free `match do`
        assert!(!is_balanced("envs = #{:env/dev,\n"));
        assert!(is_balanced("envs = #{:env/dev,\n :env/prod}"));
        assert!(!is_balanced("f = match do\n  | :ok -> 1\n"));
        assert!(is_balanced("f = match do\n  | :ok -> 1\nend"));
        assert!(is_balanced("@pub { foo, bar as baz }"));
    }

    #[test]
    fn repl_session_persists_definitions_without_replaying_io() {
        let mut session = ReplSession::new(false, false).unwrap();
        let mut out = Vec::new();

        assert_eq!(session.eval("effect Write", &mut out).unwrap(), None);
        assert_eq!(
            session
                .eval("fib = n -> if n <= 1 then n else fib (n - 1) + fib (n - 2)", &mut out)
                .unwrap(),
            None
        );
        assert_eq!(
            session.eval("Write \"once\\n\"", &mut out).unwrap(),
            None
        );
        assert_eq!(
            session.eval("fib 10", &mut out).unwrap(),
            Some(Data::Integer(55))
        );
        // `Write "once\n"` must not have been replayed during `fib 10`.
        assert_eq!(String::from_utf8(out).unwrap(), "once\n");

        // Prelude functions and macros are pre-loaded.
        let mut out2 = Vec::new();
        assert_eq!(
            session
                .eval("range 1 5 |> filter (x -> x > 2) |> map (x -> x * 2)", &mut out2)
                .unwrap(),
            Some(Data::list(vec![Data::Integer(6), Data::Integer(8)]))
        );
        assert_eq!(
            session.eval("when True do 42 end", &mut out2).unwrap(),
            Some(Data::Integer(42))
        );

        // Unhandled `warn` auto-resumes with `()` and does not break the session,
        // while unhandled conditions report their structured message + restarts.
        assert_eq!(
            session.eval("warn :deprecated \"old\"", &mut out2).unwrap(),
            None
        );
        let err = session
            .eval("restart (10 / 0) with do | :use-zero _ -> 0 end", &mut out2)
            .expect_err("unhandled :std/zero-div should format cleanly in REPL");
        assert!(
            err.contains(":std/zero-div") && err.contains(":use-zero"),
            "unexpected REPL condition error:\n{}",
            err
        );
    }

    #[test]
    fn repl_interactive_condition_debugger_invokes_restart_with_evaluated_arg() {
        let mut session = ReplSession::new(false, false).unwrap();
        let mut out = Vec::new();

        // Define a session binding `fallback = 40` and trigger prelude `first []`
        // (which signals `:std/empty-list` offering the `:use-value` restart).
        assert_eq!(session.eval("fallback = 40", &mut out).unwrap(), None);

        let recovered = session
            .eval_interactive("first [] + 2", &mut out, |eff, snap| {
                assert_eq!(eff.restarts(), &["use-value".to_string()]);
                // Simulate the user typing `0 fallback` at the `restart>` prompt.
                parse_restart_choice("0 fallback", eff.restarts(), snap).unwrap()
            })
            .unwrap();
        assert_eq!(recovered, Some(Data::Integer(42)));

        // Simulate user choosing `a` (abort) -> returns clean error, session intact.
        let aborted = session.eval_interactive("first []", &mut out, |eff, snap| {
            parse_restart_choice("a", eff.restarts(), snap).unwrap()
        });
        assert!(aborted.is_err());
        assert_eq!(
            session.eval("fallback", &mut out).unwrap(),
            Some(Data::Integer(40))
        );
    }

    #[test]
    fn repl_type_command_infers_prelude_user_bindings_and_catches_errors() {
        let mut session = ReplSession::new(false, false).unwrap();
        let mut out = Vec::new();

        assert_eq!(session.type_of("count").unwrap(), "[a] -> Int");
        assert_eq!(
            session.type_of("first").unwrap(),
            "[a] -> a can raise :std/empty-list"
        );

        assert_eq!(session.eval("double = x -> x * 2", &mut out).unwrap(), None);
        assert_eq!(session.type_of("double").unwrap(), "Int -> Int");
        assert_eq!(session.eval("sq = x -> x * x", &mut out).unwrap(), None);
        assert_eq!(session.type_of("sq").unwrap(), "Num a => a -> a");
        assert_eq!(session.type_of("double 21").unwrap(), "Int");
        assert!(session.type_of("1 + \"bad\"").is_err());
    }

    #[test]
    fn repl_is_balanced_handles_multibyte_utf8_identifiers_and_strings() {
        assert!(is_balanced("π = 3"));
        assert!(is_balanced("\"héllo ${π}\""));
        assert!(!is_balanced("f = π -> do\n    π + 1"));
    }

    #[test]
    fn repl_live_redefinition_rebinds_dependents_without_replaying_io_and_formats_env() {
        let mut session = ReplSession::new(false, false).unwrap();
        let mut out = Vec::new();

        session.eval("effect Write", &mut out).unwrap();
        session.eval("f = x -> x + 1", &mut out).unwrap();
        session.eval("g = x -> f x * 2", &mut out).unwrap();
        session.eval("mut counter = 0", &mut out).unwrap();
        session.eval("Write \"once\\n\"", &mut out).unwrap();
        assert_eq!(session.eval("g 5", &mut out).unwrap(), Some(Data::Integer(12)));

        // Redefine `f`; `g` must observe the new `f`, and `Write` must NOT replay.
        session.eval("f = x -> x + 10", &mut out).unwrap();
        assert_eq!(session.eval("g 5", &mut out).unwrap(), Some(Data::Integer(30)));
        assert_eq!(String::from_utf8(out).unwrap(), "once\n");

        let env_lines = session.format_env();
        assert!(env_lines.iter().any(|l| l == "mut counter :: Int"), "{:?}", env_lines);
        assert!(env_lines.iter().any(|l| l == "f :: Int -> Int"), "{:?}", env_lines);
        assert!(env_lines.iter().any(|l| l == "g :: Int -> Int"), "{:?}", env_lines);
        assert!(
            !env_lines.iter().any(|l| l.starts_with("count ::")),
            "prelude bindings should not appear in :env: {:?}",
            env_lines
        );
    }

    #[test]
    fn repl_sandbox_enforces_budgets_and_forbids_macros_even_after_reset() {
        let mut session = ReplSession::new(true, false).unwrap();
        let mut out = Vec::new();

        // User macros must be forbidden in `--sandbox` mode.
        let mac_err = session
            .eval("macro m = [x] -> x", &mut out)
            .expect_err("user macro must be rejected in REPL sandbox");
        assert!(
            mac_err.to_ascii_lowercase().contains("macro"),
            "expected macro rejection, got: {}",
            mac_err
        );

        // Step budget must catch runaway recursion in `--sandbox` mode.
        session
            .eval("spin = n -> spin (n + 1)", &mut out)
            .unwrap();
        let step_err = session
            .eval("spin 0", &mut out)
            .expect_err("infinite recursion must hit step budget in REPL sandbox");
        assert!(
            step_err.contains("Budget"),
            "expected Budget error, got: {}",
            step_err
        );

        // Backtick `Exec-Proc` must be rejected cleanly in `--sandbox` mode.
        let proc_err = session
            .eval("`echo nope`", &mut out)
            .expect_err("backtick Exec-Proc must be denied in REPL sandbox");
        assert!(
            proc_err.contains("Exec-Proc"),
            "expected Exec-Proc denial, got: {}",
            proc_err
        );

        // Resetting the session (`:reset`) must NOT escape sandbox restrictions.
        session.clear().unwrap();
        assert!(
            session.eval("macro m2 = [x] -> x", &mut out).is_err(),
            "sandbox macro restriction must persist across :reset"
        );
    }

    #[test]
    fn repl_backtick_exec_proc_and_grammar_rule_balance() {
        // Grammar rule with Raku negated character class containing `"` must balance cleanly.
        assert!(is_balanced(
            "grammar Q = do\n    token TOP { '\"' <-[\"]>* '\"' }\nend"
        ));
        assert!(!is_balanced(
            "grammar Q = do\n    token TOP { '\"' <-[\"]>*"
        ));

        // Default REPL denies `Exec-Proc` backticks clearly.
        let mut restricted = ReplSession::new(false, false).unwrap();
        let mut out = Vec::new();
        let err = restricted
            .eval("`echo hello`", &mut out)
            .expect_err("backticks must be denied without --allow-shell");
        assert!(err.contains("Exec-Proc"), "got: {}", err);

        // `--allow-shell` REPL handles `Exec-Proc` backticks end-to-end.
        #[cfg(unix)]
        {
            let mut shell_repl = ReplSession::new(false, true).unwrap();
            let res = shell_repl
                .eval("match `echo ok` do | Ok o -> unwrap (bytes-to-str o.stdout) | Err _ -> \"err\" end", &mut out)
                .expect("backtick Exec-Proc must succeed under --allow-shell");
            assert_eq!(res, Some(Data::string("ok\n")));
        }
    }
}
