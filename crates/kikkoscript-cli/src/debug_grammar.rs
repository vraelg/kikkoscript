//! Interactive `@jnthn`-style TUI Grammar Debugger (`kk debug-grammar`).
//!
//! Renders every `grammar-trace` event step-by-step directly in the terminal
//! using Jonathan Worthington's dual-color cursor visualization plus live
//! rule call-stack breadcrumbs, active `$<name>` captures, Raku LTM decision
//! badges, deepest-offset failure diagnosis, and rule-attributed backtrack
//! hotspot profiling:
//! - **Green**: successfully matched input prefix (`input[..offset]`)
//! - **Yellow**: active rule cursor / matched token span (`input[offset..end]`)
//! - **Cyan**: Raku S05 LTM (`|`) decision event
//! - **Red**: failed rule or quantifier/LTM backtrack marker
//! - Interactive commands: `Enter` / `s` (step), `n` (next), `u` (step out/up),
//!   `p` / `prev` / `back` (step back), `goto <step>` (jump to 1-based step),
//!   `f <offset>` (jump to byte offset), `b <rule>` / `d <rule>` (break/unbreak),
//!   `ignore <rule>` / `unignore <rule>`, `break-fail` / `bf`, `i` / `info`,
//!   `t` / `tree`, `w` / `why` (deepest failure diagnosis), `r` / `profile` /
//!   `summary` (rule & backtrack hotspot report), `c` (continue), `q` (quit).

use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead, Read, Write},
    path::Path,
};

use kikkoscript::{Data, Host, Source};

use crate::{cli::DebugGrammarOpts, status};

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

/// Aggregated per-rule profile statistics with LTM / backtrack attribution
/// charged to the enclosing grammar rule on the call stack.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RuleStats {
    pub enters: usize,
    pub matches: usize,
    pub fails: usize,
    pub backtracks: usize,
    pub ltm: usize,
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

fn truncate_chars(s: &str, max_chars: usize) -> String {
    let mut out = String::new();
    for (idx, ch) in s.chars().enumerate() {
        if idx >= max_chars {
            out.push_str("...");
            break;
        }
        out.push(ch);
    }
    out
}

/// Slices an 80-char terminal viewport around `(safe_off, safe_end)` so large
/// multi-kilobyte inputs remain crisp and legible on every debugger step.
fn viewport_slices(
    input: &str,
    safe_off: usize,
    safe_end: usize,
    rest_start: usize,
) -> (String, String, String) {
    const MAX_PREFIX: usize = 30;
    const MAX_ACTIVE: usize = 24;
    const MAX_SUFFIX: usize = 26;

    let raw_prefix = sanitize_terminal_text(&input[..safe_off]);
    let prefix_chars: Vec<char> = raw_prefix.chars().collect();
    let matched_prefix = if prefix_chars.len() > MAX_PREFIX {
        let start = prefix_chars.len() - MAX_PREFIX;
        let tail: String = prefix_chars[start..].iter().collect();
        format!("...{}", tail)
    } else {
        raw_prefix
    };

    let raw_active = if safe_end > safe_off {
        sanitize_terminal_text(&input[safe_off..safe_end])
    } else if safe_off < input.len() {
        let next_len = input[safe_off..].chars().next().unwrap().len_utf8();
        sanitize_terminal_text(&input[safe_off..safe_off + next_len])
    } else {
        String::from("<EOF>")
    };
    let active_span = truncate_chars(&raw_active, MAX_ACTIVE);

    let raw_rem = sanitize_terminal_text(&input[rest_start..]);
    let remainder = truncate_chars(&raw_rem, MAX_SUFFIX);

    (matched_prefix, active_span, remainder)
}

/// Renders one `@jnthn`-style dual-color frame showing the rule call depth,
/// call-stack breadcrumb, event kind (`enter` / `match` / `fail` / `ltm` /
/// `backtrack`), rule pattern detail, active captures, and 80-char windowed
/// colorized input cursor view.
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
        "enter" => status::yellow_bold(&format!("-> {}", safe_rule)),
        "match" => status::green_bold(&format!("OK {} [{}..{}]", safe_rule, ev.offset, ev.end)),
        "fail" => {
            if safe_detail.is_empty() {
                status::red_bold(&format!("FAIL {} @ {}..{}", safe_rule, ev.offset, ev.end))
            } else {
                status::red_bold(&format!(
                    "FAIL {} @ {}..{} ({})",
                    safe_rule, ev.offset, ev.end, safe_detail
                ))
            }
        }
        "ltm" => status::cyan_bold(&format!("LTM {} ({})", safe_rule, safe_detail)),
        "backtrack" => status::red(&format!("BACKTRACK {} ({})", safe_rule, safe_detail)),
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
    let rest_start = if safe_end > safe_off {
        safe_end
    } else if safe_off < input.len() {
        safe_off + input[safe_off..].chars().next().unwrap().len_utf8()
    } else {
        input.len()
    };
    let (matched_prefix, active_span, remainder) =
        viewport_slices(input, safe_off, safe_end, rest_start);

    let cursor_line = format!(
        "{}{}{}",
        status::green(&matched_prefix),
        if ev.kind == "fail" || ev.kind == "backtrack" {
            status::red_underline_bold(&active_span)
        } else if ev.kind == "ltm" {
            status::cyan_underline_bold(&active_span)
        } else {
            status::yellow_underline_bold(&active_span)
        },
        status::dimmed(&remainder)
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
        let safe_stack: Vec<String> = call_stack
            .iter()
            .map(|s| sanitize_terminal_text(s))
            .collect();
        out.push_str(&format!(
            "  stack:    {}\n",
            status::dimmed(&safe_stack.join(" > "))
        ));
    }
    if ev.kind == "enter" && !safe_detail.is_empty() {
        out.push_str(&format!(
            "  pattern:  {}\n",
            status::dimmed(&truncate_chars(&safe_detail, 72))
        ));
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
        out.push_str(&format!(
            "  captures: {}\n",
            status::cyan(&caps.join(", "))
        ));
    }
    out
}

/// Renders one `@jnthn`-style dual-color frame without an explicit stack breadcrumb.
pub fn render_debug_frame(input: &str, ev: &DebugEvent, step_idx: usize, total: usize) -> String {
    render_debug_frame_with_stack(input, ev, step_idx, total, &[])
}

/// Precomputes the live rule call-stack snapshot at every trace event so
/// forward/backward time-travel, `goto`, and `info` are always O(1) and exact.
pub fn compute_event_stacks(events: &[DebugEvent]) -> Vec<Vec<String>> {
    let mut out = Vec::with_capacity(events.len());
    let mut stack: Vec<String> = Vec::new();
    for ev in events {
        if ev.kind == "enter" {
            stack.truncate(ev.depth);
            stack.push(ev.rule.clone());
            out.push(stack.clone());
        } else if ev.kind == "match" || ev.kind == "fail" {
            stack.truncate(ev.depth + 1);
            if stack.last().map(String::as_str) != Some(ev.rule.as_str()) {
                stack.truncate(ev.depth);
                stack.push(ev.rule.clone());
            }
            out.push(stack.clone());
            stack.truncate(ev.depth);
        } else {
            out.push(stack.clone());
        }
    }
    out
}

/// Computes deepest-offset failure information (`(byte_offset, line, col, failed_rules)`).
fn analyze_failure(input: &str, events: &[DebugEvent]) -> (usize, usize, usize, Vec<String>) {
    let mut deepest_fail: Option<usize> = None;
    for ev in events {
        if ev.kind == "fail" {
            let reach = ev.end.max(ev.offset);
            deepest_fail = Some(deepest_fail.map_or(reach, |d| d.max(reach)));
        }
    }
    let deepest = match deepest_fail {
        Some(d) => d,
        None => events
            .iter()
            .map(|ev| ev.end.max(ev.offset))
            .max()
            .unwrap_or(0),
    };
    let safe_pos = clamp_char_boundary(input, deepest);
    let prefix = &input[..safe_pos];
    let line_no = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let line_start = prefix.rfind('\n').map(|i| i + 1).unwrap_or(0);
    let col_chars = input[line_start..safe_pos].chars().count();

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
    (safe_pos, line_no, col_chars, failed_rules)
}

/// Computes and renders a `@jnthn`-style deepest-offset failure diagnosis
/// ("why did my parse fail?"), pointing to the exact line/column and rules
/// that failed at the furthest failing byte offset reached.
pub fn render_failure_diagnosis(input: &str, events: &[DebugEvent]) -> String {
    let (safe_pos, line_no, col_chars, failed_rules) = analyze_failure(input, events);
    let prefix = &input[..safe_pos];
    let line_start = prefix.rfind('\n').map(|i| i + 1).unwrap_or(0);
    let line_end = input[safe_pos..]
        .find('\n')
        .map(|off| safe_pos + off)
        .unwrap_or(input.len());
    let line_text = sanitize_terminal_text(&input[line_start..line_end]);
    let caret_col = sanitize_terminal_text(&input[line_start..safe_pos]).chars().count();

    let mut out = String::new();
    out.push_str(&format!(
        "Deepest parse failure at byte {} (line {}, col {}):\n",
        safe_pos,
        line_no,
        col_chars + 1
    ));
    out.push_str(&format!("  {} | {}\n", line_no, line_text));
    let pad = " ".repeat(line_no.to_string().len() + 3 + caret_col);
    out.push_str(&format!("  {}^\n", pad));
    if failed_rules.is_empty() {
        out.push_str("  rules: (no failed rules recorded at deepest offset)\n");
    } else {
        out.push_str(&format!("  rules: {}\n", failed_rules.join(", ")));
    }
    out
}

/// Computes per-rule enter/match/fail/backtrack/ltm counts attributing
/// `<ltm>` and `<quant>` events to the enclosing grammar rule on the stack.
pub fn compute_rule_profile(events: &[DebugEvent]) -> Vec<(String, RuleStats)> {
    let mut stats: BTreeMap<String, RuleStats> = BTreeMap::new();
    let mut stack: Vec<String> = Vec::new();
    for ev in events {
        match ev.kind.as_str() {
            "enter" => {
                stack.truncate(ev.depth);
                stack.push(ev.rule.clone());
                stats.entry(ev.rule.clone()).or_default().enters += 1;
            }
            "match" => {
                stats.entry(ev.rule.clone()).or_default().matches += 1;
                stack.truncate(ev.depth);
            }
            "fail" => {
                stats.entry(ev.rule.clone()).or_default().fails += 1;
                stack.truncate(ev.depth);
            }
            "backtrack" => {
                let owner = stack.last().cloned().unwrap_or_else(|| ev.rule.clone());
                stats.entry(owner).or_default().backtracks += 1;
            }
            "ltm" => {
                let owner = stack.last().cloned().unwrap_or_else(|| ev.rule.clone());
                stats.entry(owner).or_default().ltm += 1;
            }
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
    rows
}

/// Aggregates per-rule enter/match/fail/backtrack/ltm counts sorted by
/// backtracks descending to surface grammar performance hotspots.
pub fn render_rule_profile(events: &[DebugEvent]) -> String {
    let rows = compute_rule_profile(events);
    let mut out = String::from("Rule & Backtrack Profile:\n");
    out.push_str("  rule                 enter  match  fail   backtrack  ltm\n");
    for (rule, s) in rows {
        out.push_str(&format!(
            "  {:<20} {:<6} {:<6} {:<6} {:<10} {}\n",
            sanitize_terminal_text(&rule),
            s.enters,
            s.matches,
            s.fails,
            s.backtracks,
            s.ltm
        ));
    }
    out
}

/// Renders an indented trace tree of matched rules up through `upto_idx` (inclusive).
pub fn render_match_tree(input: &str, events: &[DebugEvent], upto_idx: usize) -> String {
    let mut out = String::from("Matched Rules Tree:\n");
    let mut any = false;
    for ev in events.iter().take(upto_idx.saturating_add(1)) {
        if ev.kind == "match" {
            any = true;
            let indent = "  ".repeat(ev.depth.min(64) + 1);
            let s = clamp_char_boundary(input, ev.offset);
            let e = clamp_char_boundary(input, ev.end.max(s));
            let text = truncate_chars(&sanitize_terminal_text(&input[s..e]), 40);
            out.push_str(&format!(
                "{}{} [{}..{}] \"{}\"\n",
                indent,
                sanitize_terminal_text(&ev.rule),
                ev.offset,
                ev.end,
                text
            ));
        }
    }
    if !any {
        out.push_str("  (no rules matched yet)\n");
    }
    out
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Renders a zero-dependency machine-readable JSON report for `--json` mode.
pub fn render_json_report(input: &str, events: &[DebugEvent], matched: bool) -> String {
    let profile = compute_rule_profile(events);
    let (fail_off, fail_line, fail_col, fail_rules) = analyze_failure(input, events);
    let mut out = String::from("{\n");
    out.push_str(&format!("  \"matched\": {},\n", matched));
    out.push_str(&format!("  \"eventCount\": {},\n", events.len()));
    out.push_str(&format!(
        "  \"diagnosis\": {{\"offset\": {}, \"line\": {}, \"col\": {}, \"rules\": [",
        fail_off,
        fail_line,
        fail_col + 1
    ));
    for (i, r) in fail_rules.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&json_escape(r));
    }
    out.push_str("]},\n  \"profile\": [\n");
    for (i, (rule, st)) in profile.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"rule\": {}, \"enters\": {}, \"matches\": {}, \"fails\": {}, \"backtracks\": {}, \"ltm\": {}}}{}\n",
            json_escape(rule),
            st.enters,
            st.matches,
            st.fails,
            st.backtracks,
            st.ltm,
            if i + 1 < profile.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n  \"events\": [\n");
    for (i, ev) in events.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"step\": {}, \"kind\": {}, \"rule\": {}, \"depth\": {}, \"offset\": {}, \"end\": {}, \"detail\": {}, \"captures\": {{",
            i + 1,
            json_escape(&ev.kind),
            json_escape(&ev.rule),
            ev.depth,
            ev.offset,
            ev.end,
            json_escape(&ev.detail)
        ));
        for (ci, (k, v)) in ev.captures.iter().enumerate() {
            if ci > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("{}: {}", json_escape(k), json_escape(v)));
        }
        out.push_str(&format!(
            "}}}}{}\n",
            if i + 1 < events.len() { "," } else { "" }
        ));
    }
    out.push_str("  ]\n}\n");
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StepMode {
    Stop,
    Continue,
    Next { target_depth: usize },
    StepOut { target_depth: usize },
    FindOffset(usize),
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
    let stacks = compute_event_stacks(events);
    let mut breakpoints: BTreeSet<String> = BTreeSet::new();
    let mut ignored: BTreeSet<String> = BTreeSet::new();
    let mut break_on_fail = false;
    let mut mode = StepMode::Stop;
    let mut line = String::new();

    writeln!(
        writer,
        "KikkoScript Grammar Debugger ({} trace events; commands: [Enter/s] step, [n] next, [u] up, [p/back] prev, [goto N], [f <off>], [b/d <rule>], [ignore <rule>], [break-fail], [i] info, [t] tree, [w] why, [r] profile, [c] continue, [q] quit)",
        events.len()
    )?;

    let mut idx = 0usize;
    while idx < events.len() {
        let ev = &events[idx];
        let hit_bp = ev.kind == "enter" && breakpoints.contains(&ev.rule);
        let hit_fail = break_on_fail && ev.kind == "fail";
        let is_ignored = ignored.contains(&ev.rule);

        let should_stop = if hit_bp || hit_fail {
            true
        } else if is_ignored && mode != StepMode::Stop {
            false
        } else {
            match mode {
                StepMode::Stop => !is_ignored,
                StepMode::Continue => false,
                StepMode::Next { target_depth } => {
                    ev.depth <= target_depth
                        && matches!(ev.kind.as_str(), "enter" | "match" | "fail")
                }
                StepMode::StepOut { target_depth } => {
                    if target_depth == 0 {
                        ev.depth == 0 && matches!(ev.kind.as_str(), "match" | "fail")
                    } else {
                        ev.depth < target_depth
                    }
                }
                StepMode::FindOffset(target_off) => {
                    ev.offset >= target_off || ev.end >= target_off
                }
            }
        };

        if !should_stop {
            idx += 1;
            continue;
        }

        write!(
            writer,
            "{}",
            render_debug_frame_with_stack(input, ev, idx, events.len(), &stacks[idx])
        )?;

        let next_idx = loop {
            write!(writer, "grammar-dbg> ")?;
            writer.flush()?;
            line.clear();
            let n = reader.read_line(&mut line)?;
            if n == 0 {
                return Ok(());
            }
            let cmd = line.trim();
            if cmd.is_empty() || cmd == "s" || cmd == "step" {
                mode = StepMode::Stop;
                break idx + 1;
            } else if cmd == "p" || cmd == "prev" || cmd == "back" {
                if idx == 0 {
                    writeln!(writer, "  already at step 1")?;
                } else {
                    mode = StepMode::Stop;
                    break idx - 1;
                }
            } else if let Some(step_str) = cmd.strip_prefix("goto ") {
                match step_str.trim().parse::<usize>() {
                    Ok(step) if step >= 1 && step <= events.len() => {
                        mode = StepMode::Stop;
                        break step - 1;
                    }
                    _ => {
                        writeln!(
                            writer,
                            "  invalid step `{}` (valid range: 1..={})",
                            step_str.trim(),
                            events.len()
                        )?;
                    }
                }
            } else if cmd == "n" || cmd == "next" {
                mode = StepMode::Next {
                    target_depth: ev.depth,
                };
                break idx + 1;
            } else if cmd == "u" || cmd == "up" {
                mode = StepMode::StepOut {
                    target_depth: ev.depth,
                };
                break idx + 1;
            } else if let Some(off_str) = cmd.strip_prefix("f ").or_else(|| cmd.strip_prefix("find "))
            {
                match off_str.trim().parse::<usize>() {
                    Ok(target) => {
                        mode = StepMode::FindOffset(target);
                        break idx + 1;
                    }
                    Err(_) => {
                        writeln!(writer, "  invalid byte offset `{}`", off_str.trim())?;
                    }
                }
            } else if cmd == "w" || cmd == "why" {
                write!(writer, "{}", render_failure_diagnosis(input, events))?;
            } else if cmd == "r" || cmd == "summary" || cmd == "profile" {
                write!(writer, "{}", render_rule_profile(events))?;
            } else if cmd == "t" || cmd == "tree" {
                write!(writer, "{}", render_match_tree(input, events, idx))?;
            } else if cmd == "i" || cmd == "info" {
                writeln!(
                    writer,
                    "  step:       {}/{}",
                    idx + 1,
                    events.len()
                )?;
                writeln!(
                    writer,
                    "  event:      {} `{}` (depth {}, bytes {}..{})",
                    ev.kind,
                    sanitize_terminal_text(&ev.rule),
                    ev.depth,
                    ev.offset,
                    ev.end
                )?;
                if !ev.detail.is_empty() {
                    writeln!(writer, "  detail:     {}", sanitize_terminal_text(&ev.detail))?;
                }
                writeln!(
                    writer,
                    "  stack:      {}",
                    stacks[idx]
                        .iter()
                        .map(|s| sanitize_terminal_text(s))
                        .collect::<Vec<_>>()
                        .join(" > ")
                )?;
                writeln!(
                    writer,
                    "  break-fail: {}",
                    if break_on_fail { "on" } else { "off" }
                )?;
                if !breakpoints.is_empty() {
                    let bps: Vec<&str> = breakpoints.iter().map(String::as_str).collect();
                    writeln!(writer, "  breaks:     {}", bps.join(", "))?;
                }
                if !ignored.is_empty() {
                    let ign: Vec<&str> = ignored.iter().map(String::as_str).collect();
                    writeln!(writer, "  ignored:    {}", ign.join(", "))?;
                }
            } else if cmd == "break-fail" || cmd == "bf" {
                break_on_fail = !break_on_fail;
                writeln!(
                    writer,
                    "  break-on-fail {}",
                    if break_on_fail { "enabled" } else { "disabled" }
                )?;
            } else if let Some(rule_name) = cmd.strip_prefix("ignore ") {
                let r = rule_name.trim();
                if !r.is_empty() {
                    ignored.insert(r.to_string());
                    writeln!(writer, "  ignoring rule `{}`", r)?;
                }
            } else if let Some(rule_name) = cmd.strip_prefix("unignore ") {
                let r = rule_name.trim();
                ignored.remove(r);
                writeln!(writer, "  stopped ignoring rule `{}`", r)?;
            } else if cmd == "c" || cmd == "continue" {
                mode = StepMode::Continue;
                break idx + 1;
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
                    "  unknown command `{}` (use Enter/s, n, u, p/back, goto N, f <off>, b/d <rule>, ignore <rule>, break-fail, i, t, w, r, c, or q)",
                    cmd
                )?;
            }
        };
        idx = next_idx;
    }

    writeln!(
        writer,
        "Parse finished: {}",
        if matched {
            status::green_bold("MATCHED")
        } else {
            status::red_bold("NO MATCH")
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

fn load_input_text(opts: &DebugGrammarOpts) -> Result<String, String> {
    if let Some(ref path) = opts.input_file {
        if path == Path::new("-") {
            let mut buf = String::new();
            io::stdin()
                .read_to_string(&mut buf)
                .map_err(|e| format!("Could not read stdin: {}", e))?;
            Ok(buf)
        } else {
            std::fs::read_to_string(path)
                .map_err(|e| format!("Could not read input file '{}': {}", path.display(), e))
        }
    } else {
        opts.input
            .clone()
            .ok_or_else(|| "Missing input text for `kk debug-grammar`".to_string())
    }
}

/// Evaluates `file` inside a resource-bounded `Host` (no ambient OS/shell/IO),
/// runs `grammar-trace grammar_expr start_rule input`, and dispatches either
/// non-interactive report modes (`--json`, `--why`, `--profile`, `--trace`) or
/// the interactive `@jnthn`-style TUI step debugger.
pub fn debug_grammar(opts: DebugGrammarOpts) -> Result<(), String> {
    let file_src = std::fs::read_to_string(&opts.path)
        .map_err(|e| format!("Could not read '{}': {}", opts.path.display(), e))?;
    let input = load_input_text(&opts)?;
    let escaped_rule = escape_kk_string(&opts.start_rule);
    let escaped_input = escape_kk_string(&input);
    let driver = format!(
        "{}\ngrammar-trace ({}) \"{}\" \"{}\"\n",
        file_src, opts.grammar_expr, escaped_rule, escaped_input
    );

    let mut host = Host::sandbox(10_000_000)
        .with_memory_budget(64 * 1024 * 1024)
        .with_max_frames(1024);
    let val = host
        .eval_source(Source::named(&driver, &opts.path.display().to_string()))
        .map_err(|e| e.to_string())?;
    let (matched, events) = decode_trace_tuple(&val)?;

    if opts.json {
        print!("{}", render_json_report(&input, &events, matched));
        return Ok(());
    }

    if opts.why || opts.profile || opts.trace {
        if opts.trace {
            let stacks = compute_event_stacks(&events);
            for (idx, ev) in events.iter().enumerate() {
                print!(
                    "{}",
                    render_debug_frame_with_stack(&input, ev, idx, events.len(), &stacks[idx])
                );
            }
        }
        if opts.why {
            print!("{}", render_failure_diagnosis(&input, &events));
        }
        if opts.profile {
            print!("{}", render_rule_profile(&events));
        }
        return Ok(());
    }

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

    fn run_trace(src: &str) -> (bool, Vec<DebugEvent>) {
        let val = Host::sandbox(5_000_000).eval_str(src).unwrap();
        decode_trace_tuple(&val).unwrap()
    }

    #[test]
    fn tui_grammar_debugger_steps_sets_breakpoints_and_continues() {
        let src = r#"
grammar G do
    rule top { <pair>+ }
    rule pair { $<k>=<ident> '=' $<v>=<digit>+ }
end
grammar-trace G "top" "port = 8080"
"#;
        let (matched, events) = run_trace(src);
        assert!(matched);
        assert!(events.len() >= 4);

        let mut reader = io::Cursor::new(b"b pair\nc\ns\nd pair\nc\n");
        let mut out = Vec::new();
        run_debugger_loop("port = 8080", &events, matched, &mut reader, &mut out).unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(rendered.contains("breakpoint set on rule `pair`"));
        assert!(rendered.contains("pair"));
        assert!(rendered.contains("pattern:"));
        assert!(rendered.contains("MATCHED"));
    }

    #[test]
    fn escape_kk_string_neutralizes_interpolation_injection_and_supports_next_command() {
        let hostile = "hello ${1 + 2} \"quoted\"\r\n\t\\end";
        let escaped = escape_kk_string(hostile);
        let src = format!("\"{}\"", escaped);
        let val = Host::sandbox(1_000_000).eval_str(&src).unwrap();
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
        let src_ok = r#"
grammar G do
    rule top { <pair>+ }
    rule pair { $<k>=<ident> '=' $<v>=<digit>+ }
end
grammar-trace G "top" "port = 8080\nhost = 443"
"#;
        let (matched, events) = run_trace(src_ok);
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

        let src_fail = r#"
grammar G do
    rule top { ^ <pair> $ }
    rule pair { $<k>=<ident> '=' $<v>=<digit>+ }
end
grammar-trace G "top" "port = oops"
"#;
        let (matched2, events2) = run_trace(src_fail);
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

    #[test]
    fn time_travel_goto_ignore_break_fail_info_tree_viewport_and_json() {
        let src = r#"
grammar G do
    rule top { <ws> <item>+ }
    token ws { \s* }
    regex item { 'ab' 'c' | 'a' 'x' }
end
grammar-trace G "top" "ax"
"#;
        let (matched, events) = run_trace(src);
        assert!(matched);

        // LTM/backtrack attribution must credit `item` rather than `<ltm>`.
        let profile = compute_rule_profile(&events);
        assert!(
            !profile.iter().any(|(r, _)| r == "<ltm>"),
            "profile must attribute ltm/backtrack to enclosing rule, got {:?}",
            profile
        );

        // Exercise back/prev, goto, ignore, break-fail, info, tree.
        let mut reader = io::Cursor::new(b"s\np\ngoto 3\ni\nt\nignore ws\nbreak-fail\nc\n");
        let mut out = Vec::new();
        run_debugger_loop("ax", &events, matched, &mut reader, &mut out).unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(rendered.contains("step:       3/"));
        assert!(rendered.contains("Matched Rules Tree:"));
        assert!(rendered.contains("ignoring rule `ws`"));
        assert!(rendered.contains("break-on-fail enabled"));

        // Long input must be windowed to an 80-char viewport with `...`.
        let long_input = format!("{}TARGET{}", "a".repeat(120), "z".repeat(120));
        let ev = DebugEvent {
            kind: "match".into(),
            rule: "tok".into(),
            depth: 1,
            offset: 120,
            end: 126,
            detail: "TARGET".into(),
            captures: BTreeMap::new(),
        };
        let frame = render_debug_frame(&long_input, &ev, 0, 1);
        assert!(frame.contains("..."));
        assert!(frame.contains("TARGET"));
        assert!(frame.len() < 400);

        // JSON report must be well-formed and include matched/profile/events.
        let json = render_json_report("ax", &events, matched);
        assert!(json.contains("\"matched\": true"));
        assert!(json.contains("\"profile\": ["));
        assert!(json.contains("\"events\": ["));
    }
}
