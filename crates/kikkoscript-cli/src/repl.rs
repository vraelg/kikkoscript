use std::io::{self, BufRead, Write};

use kikkoscript::{compile, kernel, run_with_handler, Data, Source};

fn is_balanced(input: &str) -> bool {
    let mut depth: isize = 0;
    let mut in_string = false;
    let mut escape = false;
    let mut in_comment = false;

    for ch in input.chars() {
        if in_comment {
            if ch == '\n' {
                in_comment = false;
            }
            continue;
        }
        if in_string {
            if escape {
                escape = false;
            } else if ch == '\\' {
                escape = true;
            } else if ch == '"' {
                in_string = false;
            }
            continue;
        }
        match ch {
            '#' => in_comment = true,
            '"' => in_string = true,
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => depth -= 1,
            _ => {}
        }
    }

    !in_string && depth <= 0
}

struct ReplSession {
    definitions: Vec<String>,
}

impl ReplSession {
    fn new() -> Self {
        ReplSession {
            definitions: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.definitions.clear();
    }

    fn eval(&mut self, input: &str, out: &mut dyn Write) -> Result<Option<Data>, String> {
        let mut program = String::new();
        for def in &self.definitions {
            program.push_str(def);
            program.push('\n');
        }
        program.push_str(input);

        let closure = compile(Source::source(&program)).map_err(|e| e.to_string())?;
        let mut performed_io = false;
        let val = run_with_handler(closure, |mut eff| {
            if eff.name() == "Write" || eff.is_warning() {
                performed_io = true;
            }
            kernel::handle_io(&mut eff, out).unwrap_or_else(|| Err(eff.format_unhandled()))
        })
        .map_err(|e| e.to_string())?;

        if val == Data::Unit {
            if !performed_io {
                self.definitions.push(input.trim_end().to_string());
            }
            Ok(None)
        } else {
            Ok(Some(val))
        }
    }
}

pub fn repl() -> Result<(), String> {
    println!(
        "KikkoScript {} REPL (commands: :clear, :quit / Ctrl-D)",
        env!("CARGO_PKG_VERSION")
    );

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut session = ReplSession::new();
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
                session.clear();
                println!("Cleared session bindings.");
                continue;
            }
        }

        buffer.push_str(&line);
        if !is_balanced(&buffer) {
            continue;
        }

        match session.eval(&buffer, &mut stdout) {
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
    }

    #[test]
    fn repl_session_persists_definitions_without_replaying_io() {
        let mut session = ReplSession::new();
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

        // Unhandled `warn` auto-resumes with `()` and does not break the session,
        // while unhandled conditions report their structured message + restarts.
        let mut out2 = Vec::new();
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
}
