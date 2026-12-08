//! Interactive `@jnthn`-style TUI Grammar Debugger (`kk debug-grammar`).
//!
//! Renders every `grammar-trace` event step-by-step directly in the terminal
//! using Jonathan Worthington's dual-color cursor visualization:
//! - **Green**: successfully matched input prefix (`input[..offset]`)
//! - **Yellow**: active rule cursor / matched token span (`input[offset..end]`)
//! - **Red**: failed rule or quantifier backtrack marker
//! - Interactive commands: `Enter` / `s` (step), `n` (next rule event),
//!   `b <rule>` (set breakpoint on rule), `c` (continue to breakpoint or end),
//!   `q` (quit).

use std::{
    collections::BTreeSet,
    io::{self, BufRead, Write},
    path::PathBuf,
};

use colored::Colorize;
use kikkoscript::{compile_with_prelude, run, Data, Source};

/// Single decoded trace event returned by `grammar-trace`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugEvent {
    pub kind: String,
    pub rule: String,
    pub depth: usize,
    pub offset: usize,
    pub end: usize,
    pub detail: String,
}

/// Renders one `@jnthn`-style dual-color frame showing the rule call depth,
/// event kind (`enter` / `match` / `fail` / `backtrack`), and colorized input
/// cursor view.
pub fn render_debug_frame(input: &str, ev: &DebugEvent, step_idx: usize, total: usize) -> String {
    let indent = "  ".repeat(ev.depth);
    let badge = match ev.kind.as_str() {
        "enter" => format!("-> {}", ev.rule).yellow().bold().to_string(),
        "match" => format!("OK {} [{}..{}]", ev.rule, ev.offset, ev.end)
            .green()
            .bold()
            .to_string(),
        "fail" => format!("FAIL {} @ {}", ev.rule, ev.offset)
            .red()
            .bold()
            .to_string(),
        "backtrack" => format!("BACKTRACK {} ({})", ev.rule, ev.detail)
            .red()
            .to_string(),
        other => format!("{} {}", other, ev.rule),
    };

    let safe_off = clamp_char_boundary(input, ev.offset);
    let safe_end = clamp_char_boundary(input, ev.end.max(safe_off));
    let matched_prefix = &input[..safe_off];
    let active_span = if safe_end > safe_off {
        &input[safe_off..safe_end]
    } else if safe_off < input.len() {
        let next_len = input[safe_off..].chars().next().unwrap().len_utf8();
        &input[safe_off..safe_off + next_len]
    } else {
        "<EOF>"
    };
    let rest_start = if safe_end > safe_off {
        safe_end
    } else if safe_off < input.len() {
        safe_off + input[safe_off..].chars().next().unwrap().len_utf8()
    } else {
        input.len()
    };
    let remainder = &input[rest_start..];

    let cursor_line = format!(
        "{}{}{}",
        matched_prefix.green(),
        if ev.kind == "fail" || ev.kind == "backtrack" {
            active_span.red().underline().bold()
        } else {
            active_span.yellow().underline().bold()
        },
        remainder.dimmed()
    );

    format!(
        "[{}/{}] {}{}\n  input: {}\n",
        step_idx + 1,
        total,
        indent,
        badge,
        cursor_line
    )
}

fn clamp_char_boundary(s: &str, mut idx: usize) -> usize {
    if idx >= s.len() {
        return s.len();
    }
    while idx > 0 && !s.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}

/// Runs the interactive TUI step loop over `events` against any `BufRead` /
/// `Write` pair (enabling deterministic unit testing as well as live TTY usage).
pub fn run_debugger_loop<R: BufRead, W: Write>(
    input: &str,
    events: &[DebugEvent],
    matched: bool,
    reader: &mut R,
    writer: &mut W,
) -> io::Result<()> {
    let mut breakpoints: BTreeSet<String> = BTreeSet::new();
    let mut continuing = false;
    let mut next_rule_depth: Option<usize> = None;
    let mut line = String::new();

    writeln!(
        writer,
        "KikkoScript Grammar Debugger ({} trace events; commands: [Enter/s] step, [n] next rule, [b <rule>] break, [d <rule>] unbreak, [c] continue, [q] quit)",
        events.len()
    )?;

    for (idx, ev) in events.iter().enumerate() {
        let hit_bp = ev.kind == "enter" && breakpoints.contains(&ev.rule);
        if let Some(target_depth) = next_rule_depth {
            if !hit_bp && (ev.depth > target_depth || ev.kind != "enter") {
                continue;
            }
            next_rule_depth = None;
        }
        if continuing && !hit_bp {
            continue;
        }
        continuing = false;
        write!(writer, "{}", render_debug_frame(input, ev, idx, events.len()))?;
        loop {
            write!(writer, "grammar-dbg> ")?;
            writer.flush()?;
            line.clear();
            let n = reader.read_line(&mut line)?;
            if n == 0 {
                return Ok(());
            }
            let cmd = line.trim();
            if cmd.is_empty() || cmd == "s" || cmd == "step" {
                break;
            } else if cmd == "n" || cmd == "next" {
                next_rule_depth = Some(ev.depth);
                break;
            } else if cmd == "c" || cmd == "continue" {
                continuing = true;
                break;
            } else if cmd == "q" || cmd == "quit" {
                return Ok(());
            } else if let Some(rule_name) = cmd.strip_prefix("b ").or_else(|| cmd.strip_prefix("break ")) {
                let r = rule_name.trim();
                if !r.is_empty() {
                    breakpoints.insert(r.to_string());
                    writeln!(writer, "  breakpoint set on rule `{}`", r)?;
                }
            } else if let Some(rule_name) = cmd.strip_prefix("d ").or_else(|| cmd.strip_prefix("delete ")) {
                let r = rule_name.trim();
                breakpoints.remove(r);
                writeln!(writer, "  breakpoint removed on rule `{}`", r)?;
            } else {
                writeln!(
                    writer,
                    "  unknown command `{}` (use Enter/s, n, b <rule>, d <rule>, c, or q)",
                    cmd
                )?;
            }
        }
    }

    writeln!(
        writer,
        "Parse finished: {}",
        if matched {
            "MATCHED".green().bold()
        } else {
            "NO MATCH".red().bold()
        }
    )?;
    Ok(())
}

/// Escapes an arbitrary string into a safe KikkoScript double-quoted string
/// body, neutralizing backslashes, quotes, control characters, and `#{...}`
/// interpolation injection.
pub fn escape_kk_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '#' => out.push_str("\\#"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

/// Evaluates `file`, runs `grammar-trace (grammar_expr, start_rule, input)`,
/// and launches the interactive TUI step debugger.
pub fn debug_grammar(
    path: PathBuf,
    grammar_expr: String,
    start_rule: String,
    input: String,
) -> Result<(), String> {
    let file_src = std::fs::read_to_string(&path)
        .map_err(|e| format!("Could not read '{}': {}", path.display(), e))?;
    let escaped_rule = escape_kk_string(&start_rule);
    let escaped_input = escape_kk_string(&input);
    let driver = format!(
        "{}\ngrammar-trace ({}, \"{}\", \"{}\")\n",
        file_src, grammar_expr, escaped_rule, escaped_input
    );
    let closure = compile_with_prelude(Source::named(&driver, &path.display().to_string()))
        .map_err(|e| e.to_string())?;
    let val = run(closure).map_err(|e| e.to_string())?;
    let (matched, events) = decode_trace_tuple(&val)?;

    let stdin = io::stdin();
    let mut reader = stdin.lock();
    let mut stdout = io::stdout();
    run_debugger_loop(&input, &events, matched, &mut reader, &mut stdout)
        .map_err(|e| format!("Debugger I/O error: {}", e))
}

fn decode_trace_tuple(val: &Data) -> Result<(bool, Vec<DebugEvent>), String> {
    let Data::Tuple(elems) = val else {
        return Err(format!("Expected `(Option Match, [TraceEvent])`, found `{}`", val));
    };
    if elems.len() != 2 {
        return Err("Expected 2-tuple from `grammar-trace`".to_string());
    }
    let matched = matches!(&elems[0], Data::Label(lbl) if lbl.0 == "Some");
    let Data::List(items) = &elems[1] else {
        return Err("Expected trace event list from `grammar-trace`".to_string());
    };
    let mut events = Vec::with_capacity(items.len());
    for item in items.iter() {
        let Data::Record(rec) = item else {
            return Err("Expected trace event record".to_string());
        };
        let get_str = |k: &str| match rec.get(k) {
            Some(Data::String(s)) => s.as_str().to_string(),
            _ => String::new(),
        };
        let get_usize = |k: &str| match rec.get(k) {
            Some(Data::Integer(n)) => (*n).max(0) as usize,
            _ => 0,
        };
        events.push(DebugEvent {
            kind: get_str("kind"),
            rule: get_str("rule"),
            depth: get_usize("depth"),
            offset: get_usize("offset"),
            end: get_usize("end"),
            detail: get_str("detail"),
        });
    }
    Ok((matched, events))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tui_grammar_debugger_steps_sets_breakpoints_and_continues() {
        let src = r#"
g = {
    top: Qr:s{ <pair>+ },
    pair: Qr:s{ $<k>=<ident> '=' $<v>=<digit>+ },
}
grammar-trace (g, "top", "port = 8080")
"#;
        let closure = compile_with_prelude(Source::source(src)).unwrap();
        let val = run(closure).unwrap();
        let (matched, events) = decode_trace_tuple(&val).unwrap();
        assert!(matched);
        assert!(events.len() >= 4);

        let mut reader = io::Cursor::new(b"b pair\nc\ns\nd pair\nc\n");
        let mut out = Vec::new();
        run_debugger_loop("port = 8080", &events, matched, &mut reader, &mut out).unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(rendered.contains("breakpoint set on rule `pair`"));
        assert!(rendered.contains("pair"));
        assert!(rendered.contains("MATCHED"));
    }

    #[test]
    fn escape_kk_string_neutralizes_interpolation_injection_and_supports_next_command() {
        let hostile = "hello #{1 + 2} \"quoted\"\r\n\t\\end";
        let escaped = escape_kk_string(hostile);
        let src = format!("\"{}\"", escaped);
        let closure = compile_with_prelude(Source::source(&src)).unwrap();
        let val = run(closure).unwrap();
        assert_eq!(val, Data::string(hostile));

        // Exercise `n` / `next` stepping over nested child rule events.
        let events = vec![
            DebugEvent {
                kind: "enter".into(),
                rule: "top".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: String::new(),
            },
            DebugEvent {
                kind: "enter".into(),
                rule: "child".into(),
                depth: 1,
                offset: 0,
                end: 0,
                detail: String::new(),
            },
            DebugEvent {
                kind: "match".into(),
                rule: "child".into(),
                depth: 1,
                offset: 0,
                end: 1,
                detail: String::new(),
            },
            DebugEvent {
                kind: "enter".into(),
                rule: "sibling".into(),
                depth: 0,
                offset: 1,
                end: 1,
                detail: String::new(),
            },
        ];
        let mut reader = io::Cursor::new(b"n\nq\n");
        let mut out = Vec::new();
        run_debugger_loop("ab", &events, true, &mut reader, &mut out).unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(rendered.contains("top"));
        assert!(!rendered.contains("child"));
        assert!(rendered.contains("sibling"));
    }
}
