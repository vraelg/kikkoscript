//! Interactive `@jnthn`-style TUI Grammar Debugger (`kk debug-grammar`).
//!
//! Renders every `grammar-trace` event step-by-step directly in the terminal
//! using Jonathan Worthington's dual-color cursor visualization plus live
//! rule call-stack breadcrumbs, active `$<name>` captures, Raku LTM decision
//! badges, deepest-offset failure diagnosis, and backtrack hotspot profiling:
//! - **Green**: successfully matched input prefix (`input[..offset]`)
//! - **Yellow**: active rule cursor / matched token span (`input[offset..end]`)
//! - **Cyan**: Raku S05 LTM (`|`) decision event
//! - **Red**: failed rule or quantifier/LTM backtrack marker
//! - Interactive commands: `Enter` / `s` (step), `n` (next rule), `u` (step out/up),
//!   `f <offset>` (jump to offset), `b <rule>` / `d <rule>` (break/unbreak),
//!   `w` / `why` (deepest-offset failure diagnosis), `r` / `summary` (rule & backtrack
//!   hotspot report), `c` (continue), `q` (quit).

use std::{
    collections::{BTreeMap, BTreeSet},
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
    pub captures: BTreeMap<String, String>,
}

/// Escapes C0/C1 terminal control characters (including ANSI CSI/OSC `ESC`)
/// before rendering untrusted grammar input or rule metadata to a TTY.
fn sanitize_terminal_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                let code = c as u32;
                if code <= 0xFF {
                    out.push_str(&format!("\\x{:02X}", code));
                } else {
                    out.push_str(&format!("\\u{{{:X}}}", code));
                }
            }
            c => out.push(c),
        }
    }
    out
}

/// Renders one `@jnthn`-style dual-color frame showing the rule call depth,
/// call-stack breadcrumb, event kind (`enter` / `match` / `fail` / `ltm` /
/// `backtrack`), active captures, and colorized input cursor view.
pub fn render_debug_frame_with_stack(
    input: &str,
    ev: &DebugEvent,
    step_idx: usize,
    total: usize,
    call_stack: &[String],
) -> String {
    let indent = "  ".repeat(ev.depth.min(64));
    let safe_rule = sanitize_terminal_text(&ev.rule);
    let safe_detail = sanitize_terminal_text(&ev.detail);
    let badge = match ev.kind.as_str() {
        "enter" => format!("-> {}", safe_rule).yellow().bold().to_string(),
        "match" => format!("OK {} [{}..{}]", safe_rule, ev.offset, ev.end)
            .green()
            .bold()
            .to_string(),
        "fail" => {
            if safe_detail.is_empty() {
                format!("FAIL {} @ {}..{}", safe_rule, ev.offset, ev.end)
                    .red()
                    .bold()
                    .to_string()
            } else {
                format!(
                    "FAIL {} @ {}..{} ({})",
                    safe_rule, ev.offset, ev.end, safe_detail
                )
                .red()
                .bold()
                .to_string()
            }
        }
        "ltm" => format!("LTM {} ({})", safe_rule, safe_detail)
            .cyan()
            .bold()
            .to_string(),
        "backtrack" => format!("BACKTRACK {} ({})", safe_rule, safe_detail)
            .red()
            .to_string(),
        other => format!("{} {}", sanitize_terminal_text(other), safe_rule),
    };

    let cursor_off = if ev.kind == "fail" && ev.end > ev.offset {
        ev.end
    } else {
        ev.offset
    };
    let safe_off = clamp_char_boundary(input, cursor_off);
    let safe_end = if ev.kind == "fail" {
        safe_off
    } else {
        clamp_char_boundary(input, ev.end.max(safe_off))
    };
    let matched_prefix = sanitize_terminal_text(&input[..safe_off]);
    let active_span = if safe_end > safe_off {
        sanitize_terminal_text(&input[safe_off..safe_end])
    } else if safe_off < input.len() {
        let next_len = input[safe_off..].chars().next().unwrap().len_utf8();
        sanitize_terminal_text(&input[safe_off..safe_off + next_len])
    } else {
        String::from("<EOF>")
    };
    let rest_start = if safe_end > safe_off {
        safe_end
    } else if safe_off < input.len() {
        safe_off + input[safe_off..].chars().next().unwrap().len_utf8()
    } else {
        input.len()
    };
    let remainder = sanitize_terminal_text(&input[rest_start..]);

    let cursor_line = format!(
        "{}{}{}",
        matched_prefix.green(),
        if ev.kind == "fail" || ev.kind == "backtrack" {
            active_span.red().underline().bold()
        } else if ev.kind == "ltm" {
            active_span.cyan().underline().bold()
        } else {
            active_span.yellow().underline().bold()
        },
        remainder.dimmed()
    );

    let prefix = &input[..safe_off];
    let line_no = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let line_start = prefix.rfind('\n').map(|i| i + 1).unwrap_or(0);
    let col_no = input[line_start..safe_off].chars().count() + 1;
    let mut out = format!(
        "[{}/{}] (L{}:C{}) {}{}\n",
        step_idx + 1,
        total,
        line_no,
        col_no,
        indent,
        badge
    );
    if !call_stack.is_empty() {
        let safe_stack: Vec<String> = call_stack.iter().map(|s| sanitize_terminal_text(s)).collect();
        out.push_str(&format!("  stack:    {}\n", safe_stack.join(" > ").dimmed()));
    }
    out.push_str(&format!("  input:    {}\n", cursor_line));
    if !ev.captures.is_empty() {
        let caps: Vec<String> = ev
            .captures
            .iter()
            .map(|(k, v)| {
                format!(
                    "$<{}>=\"{}\"",
                    sanitize_terminal_text(k),
                    escape_kk_string(v)
                )
            })
            .collect();
        out.push_str(&format!("  captures: {}\n", caps.join(", ").cyan()));
    }
    out
}

/// Renders one `@jnthn`-style dual-color frame without an explicit stack breadcrumb.
pub fn render_debug_frame(input: &str, ev: &DebugEvent, step_idx: usize, total: usize) -> String {
    render_debug_frame_with_stack(input, ev, step_idx, total, &[])
}

/// Computes and renders a `@jnthn`-style deepest-offset failure diagnosis
/// ("why did my parse fail?"), pointing to the exact line/column and rules
/// that failed at the furthest byte offset reached.
pub fn render_failure_diagnosis(input: &str, events: &[DebugEvent]) -> String {
    let mut deepest = 0usize;
    for ev in events {
        let reach = ev.end.max(ev.offset);
        if reach > deepest {
            deepest = reach;
        }
    }
    let safe_pos = clamp_char_boundary(input, deepest);
    let prefix = &input[..safe_pos];
    let line_no = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let line_start = prefix.rfind('\n').map(|i| i + 1).unwrap_or(0);
    let line_end = input[safe_pos..]
        .find('\n')
        .map(|off| safe_pos + off)
        .unwrap_or(input.len());
    let col_chars = input[line_start..safe_pos].chars().count();
    let line_text = sanitize_terminal_text(&input[line_start..line_end]);

    let mut failed_rules: Vec<String> = Vec::new();
    for ev in events {
        if ev.kind == "fail" && ev.end.max(ev.offset) == deepest {
            let safe_rule = sanitize_terminal_text(&ev.rule);
            let safe_detail = sanitize_terminal_text(&ev.detail);
            let entry = if safe_detail.is_empty() {
                format!("`{}`", safe_rule)
            } else {
                format!("`{}` ({})", safe_rule, safe_detail)
            };
            if !failed_rules.contains(&entry) {
                failed_rules.push(entry);
            }
        }
    }

    let mut out = String::new();
    out.push_str(&format!(
        "Deepest parse failure at byte {} (line {}, col {}):\n",
        safe_pos,
        line_no,
        col_chars + 1
    ));
    out.push_str(&format!("  {} | {}\n", line_no, line_text));
    let pad = " ".repeat(line_no.to_string().len() + 3 + col_chars);
    out.push_str(&format!("  {}^\n", pad));
    if failed_rules.is_empty() {
        out.push_str("  rules: (no failed rules recorded at deepest offset)\n");
    } else {
        out.push_str(&format!("  rules: {}\n", failed_rules.join(", ")));
    }
    out
}

/// Aggregates per-rule enter/match/fail/backtrack/ltm counts sorted by
/// backtracks descending to surface grammar performance hotspots.
pub fn render_rule_profile(events: &[DebugEvent]) -> String {
    #[derive(Default)]
    struct RuleStats {
        enters: usize,
        matches: usize,
        fails: usize,
        backtracks: usize,
        ltm: usize,
    }

    let mut stats: BTreeMap<String, RuleStats> = BTreeMap::new();
    for ev in events {
        let entry = stats.entry(ev.rule.clone()).or_default();
        match ev.kind.as_str() {
            "enter" => entry.enters += 1,
            "match" => entry.matches += 1,
            "fail" => entry.fails += 1,
            "backtrack" => entry.backtracks += 1,
            "ltm" => entry.ltm += 1,
            _ => {}
        }
    }

    let mut rows: Vec<(String, RuleStats)> = stats.into_iter().collect();
    rows.sort_by(|a, b| {
        b.1.backtracks
            .cmp(&a.1.backtracks)
            .then_with(|| b.1.fails.cmp(&a.1.fails))
            .then_with(|| b.1.enters.cmp(&a.1.enters))
            .then_with(|| a.0.cmp(&b.0))
    });

    let mut out = String::from("Rule & Backtrack Profile:\n");
    out.push_str("  rule                 enter  match  fail   backtrack  ltm\n");
    for (rule, s) in rows {
        out.push_str(&format!(
            "  {:<20} {:<6} {:<6} {:<6} {:<10} {}\n",
            rule, s.enters, s.matches, s.fails, s.backtracks, s.ltm
        ));
    }
    out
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
    let mut step_out_depth: Option<usize> = None;
    let mut jump_offset: Option<usize> = None;
    let mut call_stack: Vec<String> = Vec::new();
    let mut line = String::new();

    writeln!(
        writer,
        "KikkoScript Grammar Debugger ({} trace events; commands: [Enter/s] step, [n] next, [u] up, [f <off>] find offset, [b/d <rule>] break, [w] why, [r] summary, [c] continue, [q] quit)",
        events.len()
    )?;

    for (idx, ev) in events.iter().enumerate() {
        // Maintain live rule call-stack breadcrumb across skipped events too.
        if ev.kind == "enter" {
            call_stack.truncate(ev.depth);
            call_stack.push(ev.rule.clone());
        } else if ev.kind == "match" || ev.kind == "fail" {
            call_stack.truncate(ev.depth + 1);
            if call_stack.last().map(String::as_str) != Some(ev.rule.as_str()) {
                call_stack.truncate(ev.depth);
                call_stack.push(ev.rule.clone());
            }
        }

        let hit_bp = ev.kind == "enter" && breakpoints.contains(&ev.rule);
        if let Some(target_depth) = next_rule_depth {
            if !hit_bp && (ev.depth > target_depth || ev.kind != "enter") {
                if ev.kind == "match" || ev.kind == "fail" {
                    call_stack.truncate(ev.depth);
                }
                continue;
            }
            next_rule_depth = None;
        }
        if let Some(out_depth) = step_out_depth {
            if !hit_bp && ev.depth >= out_depth {
                if ev.kind == "match" || ev.kind == "fail" {
                    call_stack.truncate(ev.depth);
                }
                continue;
            }
            step_out_depth = None;
        }
        if let Some(target_off) = jump_offset {
            if !hit_bp && ev.offset < target_off && ev.end < target_off {
                if ev.kind == "match" || ev.kind == "fail" {
                    call_stack.truncate(ev.depth);
                }
                continue;
            }
            jump_offset = None;
        }
        if continuing && !hit_bp {
            if ev.kind == "match" || ev.kind == "fail" {
                call_stack.truncate(ev.depth);
            }
            continue;
        }
        continuing = false;
        write!(
            writer,
            "{}",
            render_debug_frame_with_stack(input, ev, idx, events.len(), &call_stack)
        )?;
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
            } else if cmd == "u" || cmd == "up" {
                if ev.depth == 0 {
                    continuing = true;
                } else {
                    step_out_depth = Some(ev.depth);
                }
                break;
            } else if let Some(off_str) = cmd.strip_prefix("f ").or_else(|| cmd.strip_prefix("find ")) {
                match off_str.trim().parse::<usize>() {
                    Ok(target) => {
                        jump_offset = Some(target);
                        break;
                    }
                    Err(_) => {
                        writeln!(writer, "  invalid byte offset `{}`", off_str.trim())?;
                    }
                }
            } else if cmd == "w" || cmd == "why" {
                write!(writer, "{}", render_failure_diagnosis(input, events))?;
            } else if cmd == "r" || cmd == "summary" || cmd == "p" || cmd == "profile" {
                write!(writer, "{}", render_rule_profile(events))?;
            } else if cmd == "c" || cmd == "continue" {
                continuing = true;
                break;
            } else if cmd == "q" || cmd == "quit" {
                return Ok(());
            } else if let Some(rule_name) =
                cmd.strip_prefix("b ").or_else(|| cmd.strip_prefix("break "))
            {
                let r = rule_name.trim();
                if !r.is_empty() {
                    breakpoints.insert(r.to_string());
                    writeln!(writer, "  breakpoint set on rule `{}`", r)?;
                }
            } else if let Some(rule_name) =
                cmd.strip_prefix("d ").or_else(|| cmd.strip_prefix("delete "))
            {
                let r = rule_name.trim();
                breakpoints.remove(r);
                writeln!(writer, "  breakpoint removed on rule `{}`", r)?;
            } else {
                writeln!(
                    writer,
                    "  unknown command `{}` (use Enter/s, n, u, f <off>, b/d <rule>, w, r, c, or q)",
                    cmd
                )?;
            }
        }
        if ev.kind == "match" || ev.kind == "fail" {
            call_stack.truncate(ev.depth);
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
    if !matched {
        write!(writer, "{}", render_failure_diagnosis(input, events))?;
    }
    write!(writer, "{}", render_rule_profile(events))?;
    Ok(())
}

/// Escapes an arbitrary string into a safe KikkoScript double-quoted string
/// body via `kikkoscript::escape_kk_string`, neutralizing backslashes, quotes,
/// control characters, and `#{...}` interpolation injection.
pub fn escape_kk_string(s: &str) -> String {
    kikkoscript::escape_kk_string(s)
}

/// Evaluates `file`, runs `grammar-trace grammar_expr start_rule input`,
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
        "{}\ngrammar-trace ({}) \"{}\" \"{}\"\n",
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
        let captures = match rec.get("captures") {
            Some(Data::Map(m)) => m
                .iter()
                .filter_map(|(k, v)| match (k, v) {
                    (Data::String(ks), Data::String(vs)) => {
                        Some((ks.as_str().to_string(), vs.as_str().to_string()))
                    }
                    _ => None,
                })
                .collect(),
            _ => BTreeMap::new(),
        };
        events.push(DebugEvent {
            kind: get_str("kind"),
            rule: get_str("rule"),
            depth: get_usize("depth"),
            offset: get_usize("offset"),
            end: get_usize("end"),
            detail: get_str("detail"),
            captures,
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
grammar G do
    rule top { <pair>+ }
    rule pair { $<k>=<ident> '=' $<v>=<digit>+ }
end
grammar-trace G "top" "port = 8080"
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
        let hostile = "hello ${1 + 2} \"quoted\"\r\n\t\\end";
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
                captures: BTreeMap::new(),
            },
            DebugEvent {
                kind: "enter".into(),
                rule: "child".into(),
                depth: 1,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
            DebugEvent {
                kind: "match".into(),
                rule: "child".into(),
                depth: 1,
                offset: 0,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
            DebugEvent {
                kind: "enter".into(),
                rule: "sibling".into(),
                depth: 0,
                offset: 1,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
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

    #[test]
    fn jnthn_debugger_captures_deepest_failure_why_up_find_and_profile() {
        // 1. Live captures, call-stack breadcrumb, `u` (step out), `f <off>`, and `r` (profile).
        let src_ok = r#"
grammar G do
    rule top { <pair>+ }
    rule pair { $<k>=<ident> '=' $<v>=<digit>+ }
end
grammar-trace G "top" "port = 8080\nhost = 443"
"#;
        let closure = compile_with_prelude(Source::source(src_ok)).unwrap();
        let val = run(closure).unwrap();
        let (matched, events) = decode_trace_tuple(&val).unwrap();
        assert!(matched);
        let mut reader = io::Cursor::new(b"s\ns\nu\nf 12\nr\nc\n");
        let mut out = Vec::new();
        run_debugger_loop("port = 8080\nhost = 443", &events, matched, &mut reader, &mut out)
            .unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(rendered.contains("captures:"), "must display active captures: {}", rendered);
        assert!(rendered.contains("port") && rendered.contains("8080"));
        assert!(rendered.contains("stack:"), "must display call-stack breadcrumb");
        assert!(rendered.contains("Rule & Backtrack Profile:"));

        // 2. Deepest-offset failure diagnosis (`w` / `why` and auto-report on NO MATCH).
        let src_fail = r#"
grammar G do
    rule top { ^ <pair> $ }
    rule pair { $<k>=<ident> '=' $<v>=<digit>+ }
end
grammar-trace G "top" "port = oops"
"#;
        let closure2 = compile_with_prelude(Source::source(src_fail)).unwrap();
        let val2 = run(closure2).unwrap();
        let (matched2, events2) = decode_trace_tuple(&val2).unwrap();
        assert!(!matched2);
        let mut reader2 = io::Cursor::new(b"w\nc\n");
        let mut out2 = Vec::new();
        run_debugger_loop("port = oops", &events2, matched2, &mut reader2, &mut out2).unwrap();
        let rendered2 = String::from_utf8(out2).unwrap();
        assert!(
            rendered2.contains("Deepest parse failure at byte 7"),
            "must pinpoint deepest failure byte 7, got:\n{}",
            rendered2
        );
        assert!(
            rendered2.contains("<digit>"),
            "must report expected <digit>, got:\n{}",
            rendered2
        );
        assert!(rendered2.contains("NO MATCH"));
    }
}
