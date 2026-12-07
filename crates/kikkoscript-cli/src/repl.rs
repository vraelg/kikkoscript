use std::io::{self, BufRead, Write};

use kikkoscript::{kernel, Data, RaisedEffect, ResumeSignal, Session, Source};

fn is_balanced(input: &str) -> bool {
    // Track nested string / interpolation contexts on a small state stack so
    // `"hello #{"world"}"` and `Q:to/END/\n...\nEND` heredocs are balanced accurately.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Mode {
        Code { brace_depth: usize },
        String,
    }

    let bytes = input.as_bytes();
    let mut stack: Vec<Mode> = vec![Mode::Code { brace_depth: 0 }];
    let mut overall_depth: isize = 0;
    let mut i = 0usize;

    while i < bytes.len() {
        let mode = *stack.last().unwrap();
        match mode {
            Mode::String => {
                let b = bytes[i];
                if b == b'\\' {
                    i = (i + 2).min(bytes.len());
                    continue;
                }
                if b == b'"' {
                    stack.pop();
                    i += 1;
                    continue;
                }
                if b == b'#' && i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                    stack.push(Mode::Code { brace_depth: 1 });
                    i += 2;
                    continue;
                }
                i += 1;
            }
            Mode::Code { brace_depth } => {
                // Check for Raku-style indented heredoc `Q:to/DELIM/\n...\nDELIM`.
                if input[i..].starts_with("Q:to/") {
                    let after = &input[i + 5..];
                    if let Some(slash_off) = after.find('/') {
                        let delim = &after[..slash_off];
                        if !delim.is_empty()
                            && !delim.contains('\n')
                            && !delim.chars().any(char::is_whitespace)
                        {
                            let header_end = i + 5 + slash_off + 1;
                            if let Some(nl_off) = input[header_end..].find('\n') {
                                let mut cursor = header_end + nl_off + 1;
                                let mut closed = false;
                                while cursor <= bytes.len() {
                                    let (line_end, next_cursor) =
                                        match input[cursor..].find('\n') {
                                            Some(off) => (cursor + off, cursor + off + 1),
                                            None => (bytes.len(), bytes.len() + 1),
                                        };
                                    let line = input[cursor..line_end].trim();
                                    if line == delim {
                                        i = next_cursor.min(bytes.len());
                                        closed = true;
                                        break;
                                    }
                                    if next_cursor > bytes.len() {
                                        break;
                                    }
                                    cursor = next_cursor;
                                }
                                if !closed {
                                    return false;
                                }
                                continue;
                            } else {
                                return false;
                            }
                        }
                    }
                }

                let b = bytes[i];
                if b == b'#' {
                    // Skip line comment up to '\n'.
                    if let Some(nl_off) = input[i..].find('\n') {
                        i += nl_off + 1;
                    } else {
                        break;
                    }
                    continue;
                }
                if b == b'"' {
                    stack.push(Mode::String);
                    i += 1;
                    continue;
                }
                if stack.len() > 1 {
                    // Inside a `#{...}` interpolation expression.
                    match b {
                        b'{' => {
                            *stack.last_mut().unwrap() = Mode::Code {
                                brace_depth: brace_depth + 1,
                            };
                        }
                        b'}' => {
                            if brace_depth <= 1 {
                                stack.pop();
                            } else {
                                *stack.last_mut().unwrap() = Mode::Code {
                                    brace_depth: brace_depth - 1,
                                };
                            }
                        }
                        _ => {}
                    }
                } else {
                    match b {
                        b'(' | b'{' | b'[' => overall_depth += 1,
                        b')' | b'}' | b']' => overall_depth -= 1,
                        _ => {}
                    }
                }
                i += 1;
            }
        }
    }

    stack.len() == 1 && overall_depth <= 0
}

/// Interactive REPL wrapper backed by an incremental [`Session`] (with the
/// standard prelude pre-loaded once and Common Lisp-style interactive restart
/// recovery when an unhandled condition offers live restarts).
struct ReplSession {
    session: Session,
}

impl ReplSession {
    fn new() -> Result<Self, String> {
        let session = Session::with_prelude().map_err(|e| e.to_string())?;
        Ok(ReplSession { session })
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
        let val = self
            .session
            .eval_source(Source::source(input), |mut eff, snap| {
                if let Some(res) = kernel::handle_io(&mut eff, out) {
                    return res.map(ResumeSignal::Value);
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

pub fn repl() -> Result<(), String> {
    println!(
        "KikkoScript {} REPL (prelude loaded; commands: :type, :clear, :help, :quit / Ctrl-D)",
        env!("CARGO_PKG_VERSION")
    );

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut session = ReplSession::new()?;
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
            if trimmed == ":clear" {
                session.clear()?;
                println!("Cleared session bindings (standard prelude preserved).");
                continue;
            }
            if let Some(expr) = trimmed
                .strip_prefix(":type ")
                .or_else(|| trimmed.strip_prefix(":t "))
            {
                match session.type_of(expr.trim()) {
                    Ok(ty) => println!(": {}", ty),
                    Err(err) => eprintln!("{}", err),
                }
                continue;
            }
            if trimmed == ":help" || trimmed == ":h" {
                println!("Commands:");
                println!("  :type <expr>  Infer static type and effect row (alias: :t)");
                println!("  :clear        Reset user bindings (keeps standard prelude)");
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
                eprintln!("  [{}] {}", i, name);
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
        assert!(!is_balanced("f = x -> {"));
        assert!(is_balanced("f = x -> {\n  x + 1\n}"));
        assert!(is_balanced("\"unclosed { inside string\""));
        assert!(is_balanced("1 # { in comment\n"));
        // Nested string interpolation quotes & braces
        assert!(is_balanced("\"hello #{\"world\"}\""));
        assert!(!is_balanced("\"hello #{\"world\""));
        assert!(!is_balanced("\"hello #{1 + (2\""));
        // Raku-style indented heredocs
        assert!(!is_balanced("doc = Q:to/END/\n    line 1\n"));
        assert!(is_balanced("doc = Q:to/END/\n    line 1\n    END\n"));
    }

    #[test]
    fn repl_session_persists_definitions_without_replaying_io() {
        let mut session = ReplSession::new().unwrap();
        let mut out = Vec::new();

        assert_eq!(session.eval("effect Write", &mut out).unwrap(), None);
        assert_eq!(
            session
                .eval("fib = n -> if n <= 1 { n } else { fib (n - 1) + fib (n - 2) }", &mut out)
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
                .eval("map (x -> x * 2, filter (x -> x > 2, range (1, 5)))", &mut out2)
                .unwrap(),
            Some(Data::list(vec![Data::Integer(6), Data::Integer(8)]))
        );
        assert_eq!(
            session.eval("when True { 42 }", &mut out2).unwrap(),
            Some(Data::Integer(42))
        );

        // Unhandled `warn` auto-resumes with `()` and does not break the session,
        // while unhandled conditions report their structured message + restarts.
        assert_eq!(
            session.eval("warn (Deprecated \"old\")", &mut out2).unwrap(),
            None
        );
        let err = session
            .eval("restart (10 / 0) { | use-zero _ -> 0 }", &mut out2)
            .expect_err("unhandled Zero-Div should format cleanly in REPL");
        assert!(
            err.contains("Zero-Div") && err.contains("use-zero"),
            "unexpected REPL condition error:\n{}",
            err
        );
    }

    #[test]
    fn repl_interactive_condition_debugger_invokes_restart_with_evaluated_arg() {
        let mut session = ReplSession::new().unwrap();
        let mut out = Vec::new();

        // Define a session binding `fallback = 40` and trigger prelude `head []`
        // (which signals `Empty-List` offering the `use-value` restart).
        assert_eq!(session.eval("fallback = 40", &mut out).unwrap(), None);

        let recovered = session
            .eval_interactive("head [] + 2", &mut out, |eff, snap| {
                assert_eq!(eff.restarts(), &["use-value".to_string()]);
                // Simulate the user typing `0 fallback` at the `restart>` prompt.
                parse_restart_choice("0 fallback", eff.restarts(), snap).unwrap()
            })
            .unwrap();
        assert_eq!(recovered, Some(Data::Integer(42)));

        // Simulate user choosing `a` (abort) -> returns clean error, session intact.
        let aborted = session.eval_interactive("head []", &mut out, |eff, snap| {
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
        let mut session = ReplSession::new().unwrap();
        let mut out = Vec::new();

        assert_eq!(session.type_of("length").unwrap(), "[a] -> Int");
        assert_eq!(
            session.type_of("head").unwrap(),
            "[a] -> a / <Condition>"
        );

        assert_eq!(session.eval("double = x -> x * 2", &mut out).unwrap(), None);
        assert_eq!(session.type_of("double").unwrap(), "Int -> Int");
        assert_eq!(session.eval("sq = x -> x * x", &mut out).unwrap(), None);
        assert_eq!(session.type_of("sq").unwrap(), "Num a => a -> a");
        assert_eq!(session.type_of("double 21").unwrap(), "Int");
        assert!(session.type_of("1 + \"bad\"").is_err());
    }
}
