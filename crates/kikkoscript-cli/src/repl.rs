use std::io::{self, BufRead, Write};

use kikkoscript::{
    inspect::highlight_kk_ansi, is_balanced_input as is_balanced, kernel, Data, RaisedEffect,
    ResumeSignal, Session, Source,
};

fn format_repl_type(ty: &str, use_color: bool) -> String {
    highlight_kk_ansi(&format!(":: {}", ty), use_color)
}

fn format_repl_env_entry(entry: &str, use_color: bool) -> String {
    format!("  {}", highlight_kk_ansi(entry, use_color))
}

fn format_repl_value(preview: &str, use_color: bool) -> String {
    highlight_kk_ansi(&format!("= {}", preview), use_color)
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
                    .map(|v| v.format_inspect_preview(64))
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
                    return res.map(ResumeSignal::Value).map_err(|e| e.to_string());
                }
                if allow_shell {
                    if let Some(res) = kernel::handle_shell(&mut eff) {
                        return res.map(ResumeSignal::Value).map_err(|e| e.to_string());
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BufferStatus {
    Continue,
    CanceledPendingSignature,
    Ready,
}

/// Appends one interactive REPL `line` into `buffer`, returning whether more
/// continuation lines are required (unclosed delimiters or a trailing
/// standalone `f :: T` type signature awaiting its binding), whether an empty
/// line canceled a buffered pending signature, or whether `buffer` is ready to
/// evaluate.
fn push_repl_line(buffer: &mut String, line: &str, session: &Session) -> BufferStatus {
    if !buffer.is_empty() && line.trim().is_empty() && is_balanced(buffer) {
        buffer.clear();
        return BufferStatus::CanceledPendingSignature;
    }
    buffer.push_str(line);
    if !is_balanced(buffer) || session.needs_signature_continuation(buffer) {
        return BufferStatus::Continue;
    }
    BufferStatus::Ready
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
    let use_color = crate::status::stdout_color_enabled();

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
                        println!("{}", format_repl_env_entry(&entry, use_color));
                    }
                }
                continue;
            }
            if let Some(expr) = trimmed
                .strip_prefix(":type ")
                .or_else(|| trimmed.strip_prefix(":t "))
            {
                match session.type_of(expr.trim()) {
                    Ok(ty) => println!("{}", format_repl_type(&ty, use_color)),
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

        match push_repl_line(&mut buffer, &line, &session.session) {
            BufferStatus::Continue => continue,
            BufferStatus::CanceledPendingSignature => {
                eprintln!(
                    "Canceled incomplete type signature (enter the binding on the next line or use `name :: Type = expr`)."
                );
                continue;
            }
            BufferStatus::Ready => {}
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
            Ok(Some(val)) => {
                println!("{}", format_repl_value(&val.format_inspect_preview(4096), use_color));
            }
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
        assert!(is_balanced("1 ;; do in comment\n"));
        assert!(is_balanced("x = 1; y = 2; x + y"));
        // Nested string interpolation quotes & braces
        assert!(is_balanced("\"hello ${\"world\"}\""));
        assert!(!is_balanced("\"hello ${\"world\""));
        assert!(!is_balanced("\"hello ${1 + (2\""));
        // Multi-quote strings (`"""..."""`, `'''...'''`), `${= expr =}`, `/regex/`, `#(...)`
        assert!(!is_balanced("doc = '''\n    line 1\n"));
        assert!(is_balanced("doc = '''\n    line 1\n    '''\n"));
        assert!(!is_balanced("doc = \"\"\"\n    val = ${1 + 2}\n"));
        assert!(is_balanced("doc = \"\"\"\n    val = ${1 + 2}\n    \"\"\"\n"));
        assert!(!is_balanced("s = \"\"\"\" line 1\n"));
        assert!(is_balanced("s = \"\"\"\" line 1\n\"\"\"\""));
        assert!(!is_balanced("inc = #(% + 1\n"));
        assert!(is_balanced("inc = #(% + 1)"));
        assert!(!is_balanced("f = #(do % + 1\n"));
        assert!(is_balanced("f = #(do % + 1\nend)"));
        assert!(is_balanced("xs = [1, #_(2 + 3), 4]"));
        assert!(!is_balanced("pat = /:i cat"));
        assert!(is_balanced("pat = /:i cat/"));
        assert!(!is_balanced("\"x=${= { :a 1 }\""));
        assert!(is_balanced("\"x=${= :a { :a 1 } =}\""));
        assert!(!is_balanced("s = 'unclosed { brace"));
        assert!(!is_balanced("s = 'escaped \\'"));
        assert!(is_balanced("s = 'don\\'t close { brace'"));
        assert!(is_balanced("s = 'trailing backslash \\\\'"));
        assert!(is_balanced("s = \"interp=${ 'a}b' }\""));
        // v2.1 set literals, qualified keywords, `@pub`, explicit `match`, and `cond do`
        assert!(!is_balanced("envs = #{:env/dev,\n"));
        assert!(is_balanced("envs = #{:env/dev,\n :env/prod}"));
        assert!(!is_balanced("f = x -> match x do\n  | :ok -> 1\n"));
        assert!(is_balanced("f = x -> match x do\n  | :ok -> 1\nend"));
        assert!(!is_balanced("cond do\n  | a -> 1\n"));
        assert!(is_balanced("cond do\n  | a -> 1\n  | else -> 2\nend"));
        assert!(is_balanced("if cond do 1 else 2 end"));
        assert!(is_balanced("@pub { foo, bar as baz }"));

        // Option I pure `do ... [else ...] end` balance checks.
        assert!(!is_balanced("if a do\n    1\nelse if b do\n    2\n"));
        assert!(is_balanced("if a do\n    1\nelse if b do\n    2\nelse\n    3\nend"));
        assert!(is_balanced("if a do 1 else if b do 2 else 3 end"));
        assert!(!is_balanced("if a do\n    1\nelse\n    if b do\n        2\n    end\n"));
        assert!(is_balanced("if a do\n    1\nelse\n    if b do\n        2\n    end\nend"));
        assert!(is_balanced("if a do\n    1\nelse if match x do | 1 -> true | _ -> false end do\n    2\nend"));
        assert!(!is_balanced("if-let x = o do\n    x\nelse if-let y = p do\n    y\n"));
        assert!(is_balanced("if-let x = o do\n    x\nelse if-let y = p do\n    y\nelse\n    0\nend"));
        assert!(is_balanced("when-match Ok v if v > 0 = r do\n    v\nelse\n    0\nend"));
    }

    #[test]
    fn repl_session_persists_definitions_without_replaying_io() {
        let mut session = ReplSession::new(false, false).unwrap();
        let mut out = Vec::new();

        assert_eq!(session.eval("effect Write", &mut out).unwrap(), None);
        assert_eq!(
            session
                .eval("fib = n -> if n <= 1 do n else fib (n - 1) + fib (n - 2) end", &mut out)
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
            session.eval("if-not false 42 0", &mut out2).unwrap(),
            Some(Data::Integer(42))
        );
        assert_eq!(
            session.eval("when true do Write \"ok\" end", &mut out2).unwrap(),
            None
        );
        assert_eq!(String::from_utf8(out2.clone()).unwrap(), "ok");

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

        // Define a session binding `fallback = 40` and a guarded `:use-value` restart helper.
        assert_eq!(session.eval("fallback = 40", &mut out).unwrap(), None);
        assert_eq!(
            session
                .eval(
                    "fetch = _ -> restart (raise :repl/missing ()) with do | :use-value v -> if is-int v do v else 0 end end",
                    &mut out,
                )
                .unwrap(),
            None
        );

        let recovered = session
            .eval_interactive("fetch () + 2", &mut out, |eff, snap| {
                assert_eq!(eff.restarts(), &["use-value".to_string()]);
                // Simulate the user typing `0 fallback` at the `restart>` prompt.
                parse_restart_choice("0 fallback", eff.restarts(), snap).unwrap()
            })
            .unwrap();
        assert_eq!(recovered, Some(Data::Integer(42)));

        // Simulate user choosing `a` (abort) -> returns clean error, session intact.
        let aborted = session.eval_interactive("fetch ()", &mut out, |eff, snap| {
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

        assert_eq!(session.type_of("count").unwrap(), "List[a] -> Int");
        assert_eq!(
            session.type_of("first").unwrap(),
            "List[a] -> a can raise :std/empty-list"
        );

        assert_eq!(session.eval("double = x -> x * 2", &mut out).unwrap(), None);
        assert_eq!(session.type_of("double").unwrap(), "Int -> Int");
        assert_eq!(session.eval("sq = x -> x * x", &mut out).unwrap(), None);
        assert_eq!(session.type_of("sq").unwrap(), "Num[a] => a -> a");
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

        // `std.os.cmd` (`Exec-Proc`) must be rejected cleanly in `--sandbox` mode.
        let proc_err = session
            .eval("use std.os.{ cmd }\ncmd [\"echo\", \"nope\"]", &mut out)
            .expect_err("std.os.cmd Exec-Proc must be denied in REPL sandbox");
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
    fn repl_std_os_cmd_exec_proc_and_grammar_rule_balance() {
        // Grammar rule with Raku negated character class containing `"` must balance cleanly.
        assert!(is_balanced(
            "grammar Q = do\n    token TOP { '\"' <-[\"]>* '\"' }\nend"
        ));
        assert!(!is_balanced(
            "grammar Q = do\n    token TOP { '\"' <-[\"]>*"
        ));

        // Default REPL denies `Exec-Proc` (`std.os.cmd`) clearly.
        let mut restricted = ReplSession::new(false, false).unwrap();
        let mut out = Vec::new();
        let err = restricted
            .eval("use std.os.{ cmd }\ncmd [\"echo\", \"hello\"]", &mut out)
            .expect_err("std.os.cmd must be denied without --allow-shell");
        assert!(err.contains("Exec-Proc"), "got: {}", err);

        // `--allow-shell` REPL handles `std.os.cmd` (`Exec-Proc`) end-to-end.
        #[cfg(unix)]
        {
            let mut shell_repl = ReplSession::new(false, true).unwrap();
            let res = shell_repl
                .eval("use std.os.{ cmd }\nmatch cmd [\"echo\", \"ok\"] do | Ok o -> unwrap (bytes-to-str o.stdout) | Err _ -> \"err\" end", &mut out)
                .expect("std.os.cmd Exec-Proc must succeed under --allow-shell");
            assert_eq!(res, Some(Data::string("ok\n")));
        }
    }

    #[test]
    fn repl_buffers_standalone_type_signatures_and_evaluates_inline_forms_immediately() {
        let mut repl = ReplSession::new(false, false).unwrap();
        let mut out = Vec::new();
        let mut buffer = String::new();

        // 1. Standalone function signature buffers until the binding arrives.
        assert_eq!(
            push_repl_line(&mut buffer, "combine :: Int -> Int -> Int\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "combine = x y -> x + y\n", &repl.session),
            BufferStatus::Ready
        );
        assert_eq!(repl.eval(&buffer, &mut out).unwrap(), None);
        buffer.clear();
        assert_eq!(
            repl.eval("combine 20 22", &mut out).unwrap(),
            Some(Data::Integer(42))
        );
        assert_eq!(repl.type_of("combine").unwrap(), "Int -> Int -> Int");

        // 2. Redefining an already-bound function via standalone `combine :: ...` also buffers.
        assert_eq!(
            push_repl_line(&mut buffer, "combine :: Int -> Int -> Int\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "combine = x y -> x * y\n", &repl.session),
            BufferStatus::Ready
        );
        assert_eq!(repl.eval(&buffer, &mut out).unwrap(), None);
        buffer.clear();
        assert_eq!(
            repl.eval("combine 6 7", &mut out).unwrap(),
            Some(Data::Integer(42))
        );

        // 3. Multi-line standalone signature buffers across continuation lines and completes on binding.
        assert_eq!(
            push_repl_line(&mut buffer, "greet ::\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "    r has { name :: String } =>\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "    r -> String\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "greet = r -> \"hi \" ~ r.name\n", &repl.session),
            BufferStatus::Ready
        );
        assert_eq!(repl.eval(&buffer, &mut out).unwrap(), None);
        buffer.clear();
        assert_eq!(
            repl.eval("record Person = { name :: String }", &mut out).unwrap(),
            None
        );
        assert_eq!(
            repl.eval("greet Person { name = \"Ada\" }", &mut out).unwrap(),
            Some(Data::string("hi Ada"))
        );

        // 4. Unbound simple value signature buffers, then binds cleanly.
        assert_eq!(
            push_repl_line(&mut buffer, "port :: Int\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "port = 8080\n", &repl.session),
            BufferStatus::Ready
        );
        assert_eq!(repl.eval(&buffer, &mut out).unwrap(), None);
        buffer.clear();
        assert_eq!(
            repl.eval("port", &mut out).unwrap(),
            Some(Data::Integer(8080))
        );

        // 5. Pressing Enter on a blank line cancels a pending standalone signature cleanly,
        //    while blank lines inside unclosed `do ... end` blocks continue buffering.
        assert_eq!(
            push_repl_line(&mut buffer, "oops :: Int -> Int\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "\n", &repl.session),
            BufferStatus::CanceledPendingSignature
        );
        assert!(buffer.is_empty());

        assert_eq!(
            push_repl_line(&mut buffer, "block-fn :: Int -> Int\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "block-fn = x -> do\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "    x + 1\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "end\n", &repl.session),
            BufferStatus::Ready
        );
        assert_eq!(repl.eval(&buffer, &mut out).unwrap(), None);
        buffer.clear();
        assert_eq!(
            repl.eval("block-fn 41", &mut out).unwrap(),
            Some(Data::Integer(42))
        );

        // 6. Inline typed binding (`x :: Int = 42`) executes immediately.
        assert_eq!(
            push_repl_line(&mut buffer, "x :: Int = 42\n", &repl.session),
            BufferStatus::Ready
        );
        assert_eq!(repl.eval(&buffer, &mut out).unwrap(), None);
        buffer.clear();

        // 7. Inline expression ascriptions (`(1 + 2) :: Int`, `x + 1 :: Int`, and
        //    `x :: Int` for an already-bound `x`) and typed lambdas execute immediately.
        for immediate in [
            "(1 + 2) :: Int\n",
            "x + 1 :: Int\n",
            "x :: Int\n",
            "y :: Int -> y + 1\n",
        ] {
            assert_eq!(
                push_repl_line(&mut buffer, immediate, &repl.session),
                BufferStatus::Ready,
                "expected immediate execution for `{}`",
                immediate.trim()
            );
            assert!(
                repl.eval(&buffer, &mut out).is_ok(),
                "expected `{}` to evaluate cleanly",
                immediate.trim()
            );
            buffer.clear();
        }

        // 8. `name :: multi` buffers across the header until clause lines arrive.
        assert_eq!(
            push_repl_line(&mut buffer, "tier-port :: multi\n", &repl.session),
            BufferStatus::Continue
        );
        assert_eq!(
            push_repl_line(&mut buffer, "    | :dev -> 8080\n", &repl.session),
            BufferStatus::Ready
        );
        assert_eq!(repl.eval(&buffer, &mut out).unwrap(), None);
        buffer.clear();
        assert_eq!(
            repl.eval("tier-port :dev", &mut out).unwrap(),
            Some(Data::Integer(8080))
        );
    }
}
