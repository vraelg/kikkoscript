//! Interactive `@jnthn`-style TUI Grammar Debugger (`kk debug-grammar`).
//!
//! Renders every `grammar-trace` event step-by-step directly in the terminal
//! using Jonathan Worthington's dual-color cursor visualization plus live
//! rule call-stack breadcrumbs, active `$<name>` captures, Raku S05 LTM (`|`),
//! conjunction (`&`/`&&`), goal-matching (`~`), and cut (`::`/`:::`) badges,
//! deepest-offset and `FAILGOAL` failure diagnosis, conditional breakpoints,
//! and rule-attributed backtrack hotspot profiling:
//! - **Green**: successfully matched input prefix (`input[..offset]`)
//! - **Yellow**: active rule cursor / matched token span (`input[offset..end]`)
//! - **Cyan**: Raku S05 LTM (`|`) or conjunction (`&`/`&&`) event
//! - **Magenta**: Raku S05 goal-matching (`~`) open/close or cut (`::`/`:::`) event
//! - **Red**: failed rule, missing `~` closing goal, or backtrack marker
//! - Stepping & run-until: `Enter`/`s` (step), `n` (next), `u` (up/out),
//!   `p`/`back` (step back), `goto N`, `f <off>`, `rf` (run to fail),
//!   `rb` (run to backtrack), `rg` (run to goal), `until <rule>`, `c`, `q`.
//! - Breakpoints & filters: `b`/`bp <rule> [if <cond> | @ <off>]`, `bp list`,
//!   `bp rm [<rule|#N>]`, `d <rule|#N>`, `ignore`/`unignore <rule>`,
//!   `break-fail`/`bf`, `break-backtrack`/`bb`, `break-goal`/`bg`.
//! - Inspection: `i` (info), `l` (multiline context), `g` (goals), `t` (tree),
//!   `w` (why / failure diagnosis), `r` (rule profile), `h` (help).

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, BufRead, Read, Write},
    path::{Path, PathBuf},
    sync::Arc,
};

use kikkoscript::{
    common::regex::{parse_grammar_spans, GrammarOptions, RegexProgram},
    extract_referenced_modules,
    json::escape_string as json_escape,
    Data, Host, Module, ParseError, Source, TraceEvent, TraceEventKind,
};

use crate::{
    cli::DebugGrammarOpts,
    deps::ResolveOptions,
    doc::load_workspace_member_candidates,
    manifest::WorkspaceContext,
    status,
};

/// Aggregated per-rule profile statistics with LTM, backtrack, conjunction,
/// goal-matching, and cut attribution charged to the enclosing grammar rule on
/// the call stack.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RuleStats {
    pub enters: usize,
    pub matches: usize,
    pub fails: usize,
    pub backtracks: usize,
    pub ltm: usize,
    pub conj: usize,
    pub goals: usize,
    pub cuts: usize,
}

/// Numeric comparator used by conditional breakpoints (`offset >= 10`, `depth == 3`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BreakCmp {
    Eq,
    Ge,
    Le,
    Gt,
    Lt,
}

impl BreakCmp {
    fn eval(self, lhs: usize, rhs: usize) -> bool {
        match self {
            BreakCmp::Eq => lhs == rhs,
            BreakCmp::Ge => lhs >= rhs,
            BreakCmp::Le => lhs <= rhs,
            BreakCmp::Gt => lhs > rhs,
            BreakCmp::Lt => lhs < rhs,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            BreakCmp::Eq => "==",
            BreakCmp::Ge => ">=",
            BreakCmp::Le => "<=",
            BreakCmp::Gt => ">",
            BreakCmp::Lt => "<",
        }
    }
}

/// Optional condition attached to a rule breakpoint (`b expr if fail`, `b expr @ 12`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BreakCond {
    Always,
    OnFail,
    OnMatch,
    Offset(BreakCmp, usize),
    Depth(BreakCmp, usize),
    Line(BreakCmp, usize),
    Prefix(String),
    Capture { name: String, value: String },
}

/// Returns `true` for synthetic VM-emitted operator event names attributed to
/// their enclosing grammar rule on the call stack.
#[inline]
fn is_synthetic_event_rule(rule: &str) -> bool {
    matches!(rule, "<ltm>" | "<quant>" | "<conj>" | "<cut>")
}

/// Precomputes sorted 0-based byte start offsets for every 1-indexed line in
/// `input` (`line_starts[0] == 0`, followed by `nl_idx + 1` for each `\n`).
pub fn compute_line_starts(input: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (idx, b) in input.bytes().enumerate() {
        if b == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

/// Returns the 1-indexed line number for `offset` in `O(log lines)` time using
/// the precomputed `line_starts` table from [`compute_line_starts`].
pub fn line_number_at(input: &str, line_starts: &[usize], offset: usize) -> usize {
    let safe_off = clamp_char_boundary(input, offset);
    line_starts.partition_point(|&start| start <= safe_off).max(1)
}

/// Rule breakpoint with optional condition (`@jnthn` `Grammar::Debugger` parity).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Breakpoint {
    pub rule: String,
    pub cond: BreakCond,
}

impl Breakpoint {
    pub fn describe(&self) -> String {
        let r = sanitize_terminal_text(&self.rule);
        match &self.cond {
            BreakCond::Always => r,
            BreakCond::OnFail => format!("{} if fail", r),
            BreakCond::OnMatch => format!("{} if match", r),
            BreakCond::Offset(cmp, n) => format!("{} if offset {} {}", r, cmp.as_str(), n),
            BreakCond::Depth(cmp, n) => format!("{} if depth {} {}", r, cmp.as_str(), n),
            BreakCond::Line(cmp, n) => format!("{} if line {} {}", r, cmp.as_str(), n),
            BreakCond::Prefix(pfx) => {
                format!("{} if prefix \"{}\"", r, sanitize_terminal_text(pfx))
            }
            BreakCond::Capture { name, value } => format!(
                "{} if capture {}=\"{}\"",
                r,
                sanitize_terminal_text(name),
                sanitize_terminal_text(value)
            ),
        }
    }

    pub fn matches(
        &self,
        input: &str,
        line_starts: &[usize],
        ev: &TraceEvent,
        stack_owner: Option<&str>,
    ) -> bool {
        let is_synthetic = is_synthetic_event_rule(&ev.rule);
        let rule_matches =
            ev.rule == self.rule || (is_synthetic && stack_owner == Some(self.rule.as_str()));
        if !rule_matches {
            return false;
        }
        let is_entry_or_synthetic = ev.kind == TraceEventKind::Enter || is_synthetic;
        match &self.cond {
            BreakCond::Always => is_entry_or_synthetic,
            BreakCond::OnFail => {
                ev.kind == TraceEventKind::Fail
                    || (ev.kind == TraceEventKind::Goal && ev.detail.starts_with("missing "))
            }
            BreakCond::OnMatch => ev.kind == TraceEventKind::Match,
            BreakCond::Offset(cmp, n) => is_entry_or_synthetic && cmp.eval(ev.offset, *n),
            BreakCond::Depth(cmp, n) => is_entry_or_synthetic && cmp.eval(ev.depth, *n),
            BreakCond::Line(cmp, n) => {
                if !is_entry_or_synthetic {
                    return false;
                }
                let line_no = line_number_at(input, line_starts, ev.offset);
                cmp.eval(line_no, *n)
            }
            BreakCond::Prefix(pfx) => {
                if !is_entry_or_synthetic {
                    return false;
                }
                let safe_off = clamp_char_boundary(input, ev.offset);
                input[safe_off..].starts_with(pfx.as_str())
            }
            BreakCond::Capture { name, value } => {
                ev.captures.get(name).map(String::as_str) == Some(value.as_str())
            }
        }
    }
}

/// Initial interactive debugger settings (populated from CLI flags).
#[derive(Debug, Clone, Default)]
pub struct DebuggerConfig {
    pub breakpoints: Vec<Breakpoint>,
    pub ignored: BTreeSet<String>,
    pub break_on_fail: bool,
    pub break_on_backtrack: bool,
    pub break_on_goal: bool,
}

fn unquote_bp_arg(raw: &str) -> String {
    let t = raw.trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')))
    {
        t[1..t.len() - 1].to_string()
    } else {
        t.to_string()
    }
}

fn parse_cmp_usize(rest: &str, field: &str) -> Result<(BreakCmp, usize), String> {
    let s = rest.trim();
    let (cmp, num_str) = if let Some(r) = s.strip_prefix(">=") {
        (BreakCmp::Ge, r)
    } else if let Some(r) = s.strip_prefix("<=") {
        (BreakCmp::Le, r)
    } else if let Some(r) = s.strip_prefix("==") {
        (BreakCmp::Eq, r)
    } else if let Some(r) = s.strip_prefix('>') {
        (BreakCmp::Gt, r)
    } else if let Some(r) = s.strip_prefix('<') {
        (BreakCmp::Lt, r)
    } else if let Some(r) = s.strip_prefix('=') {
        (BreakCmp::Eq, r)
    } else {
        return Err(format!(
            "Expected comparison operator (`==`, `>=`, `<=`, `>`, `<`) after `{}`",
            field
        ));
    };
    let val = num_str
        .trim()
        .parse::<usize>()
        .map_err(|_| format!("Invalid integer `{}` in `{}` condition", num_str.trim(), field))?;
    Ok((cmp, val))
}

/// Parses a breakpoint specification such as:
/// - `expr`
/// - `expr @ 12` / `expr @= 12`
/// - `expr if fail` / `expr if match`
/// - `expr if offset >= 12` / `depth == 2` / `line >= 3`
/// - `expr if prefix "("` / `expr if capture k=port`
pub fn parse_breakpoint_spec(spec: &str) -> Result<Breakpoint, String> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return Err("Breakpoint specification cannot be empty".to_string());
    }
    if let Some((lhs, rhs)) = trimmed.split_once(" if ") {
        let rule = lhs.trim();
        if rule.is_empty() || rule.contains(char::is_whitespace) {
            return Err(format!("Invalid rule name `{}` before `if`", rule));
        }
        let cond_str = rhs.trim();
        let cond = if cond_str == "fail" {
            BreakCond::OnFail
        } else if cond_str == "match" {
            BreakCond::OnMatch
        } else if let Some(rest) = cond_str.strip_prefix("offset") {
            let (cmp, n) = parse_cmp_usize(rest, "offset")?;
            BreakCond::Offset(cmp, n)
        } else if let Some(rest) = cond_str.strip_prefix("depth") {
            let (cmp, n) = parse_cmp_usize(rest, "depth")?;
            BreakCond::Depth(cmp, n)
        } else if let Some(rest) = cond_str.strip_prefix("line") {
            let (cmp, n) = parse_cmp_usize(rest, "line")?;
            BreakCond::Line(cmp, n)
        } else if let Some(rest) = cond_str.strip_prefix("prefix ") {
            let pfx = unquote_bp_arg(rest);
            if pfx.is_empty() {
                return Err("`prefix` condition requires a non-empty string".to_string());
            }
            BreakCond::Prefix(pfx)
        } else if let Some(rest) = cond_str.strip_prefix("capture ") {
            let Some((k, v)) = rest.split_once('=') else {
                return Err("`capture` condition expects `name=value`".to_string());
            };
            let name = k.trim();
            if name.is_empty() {
                return Err("`capture` condition requires a capture name before `=`".to_string());
            }
            BreakCond::Capture {
                name: name.to_string(),
                value: unquote_bp_arg(v),
            }
        } else {
            return Err(format!(
                "Unknown breakpoint condition `{}` (expected `fail`, `match`, `offset`, `depth`, `line`, `prefix`, or `capture`)",
                cond_str
            ));
        };
        return Ok(Breakpoint {
            rule: rule.to_string(),
            cond,
        });
    }
    if let Some((lhs, rhs)) = trimmed.split_once("@=") {
        let rule = lhs.trim();
        if rule.is_empty() || rule.contains(char::is_whitespace) {
            return Err(format!("Invalid rule name `{}` before `@=`", rule));
        }
        let off = rhs
            .trim()
            .parse::<usize>()
            .map_err(|_| format!("Invalid byte offset `{}` after `@=`", rhs.trim()))?;
        return Ok(Breakpoint {
            rule: rule.to_string(),
            cond: BreakCond::Offset(BreakCmp::Eq, off),
        });
    }
    if let Some((lhs, rhs)) = trimmed.split_once('@') {
        let rule = lhs.trim();
        if rule.is_empty() || rule.contains(char::is_whitespace) {
            return Err(format!("Invalid rule name `{}` before `@`", rule));
        }
        let off = rhs
            .trim()
            .parse::<usize>()
            .map_err(|_| format!("Invalid byte offset `{}` after `@`", rhs.trim()))?;
        return Ok(Breakpoint {
            rule: rule.to_string(),
            cond: BreakCond::Offset(BreakCmp::Ge, off),
        });
    }
    if trimmed.contains(char::is_whitespace) {
        return Err(format!(
            "Invalid breakpoint spec `{}` (use `<rule>`, `<rule> @ <off>`, or `<rule> if <cond>`)",
            trimmed
        ));
    }
    Ok(Breakpoint {
        rule: trimmed.to_string(),
        cond: BreakCond::Always,
    })
}

/// Escapes C0/C1 terminal control characters (including ANSI CSI/OSC `ESC`),
/// Unicode BiDi overrides/isolates, and invisible line-breaking format
/// characters before rendering untrusted grammar input or rule metadata to a TTY.
fn sanitize_terminal_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control()
                || matches!(
                    c,
                    '\u{00A0}'
                        | '\u{061C}'
                        | '\u{200B}'
                        | '\u{200E}'
                        | '\u{200F}'
                        | '\u{2028}'
                        | '\u{2029}'
                        | '\u{FEFF}'
                        | '\u{202A}'..='\u{202E}'
                        | '\u{2066}'..='\u{2069}'
                ) =>
            {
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
    } else if let Some(ch) = input[safe_off..].chars().next() {
        sanitize_terminal_text(&input[safe_off..safe_off + ch.len_utf8()])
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
    ev: &TraceEvent,
    step_idx: usize,
    total: usize,
    call_stack: &[String],
) -> String {
    let indent = "  ".repeat(ev.depth.min(64));
    let safe_rule = sanitize_terminal_text(&ev.rule);
    let safe_detail = sanitize_terminal_text(&ev.detail);
    let is_goal_fail =
        ev.kind == TraceEventKind::Goal && ev.detail.starts_with("missing ");
    let badge = match ev.kind {
        TraceEventKind::Enter => status::yellow_bold(&format!("-> {}", safe_rule)),
        TraceEventKind::Match => {
            status::green_bold(&format!("OK {} [{}..{}]", safe_rule, ev.offset, ev.end))
        }
        TraceEventKind::Fail => {
            if safe_detail.is_empty() {
                status::red_bold(&format!("FAIL {} @ {}..{}", safe_rule, ev.offset, ev.end))
            } else {
                status::red_bold(&format!(
                    "FAIL {} @ {}..{} ({})",
                    safe_rule, ev.offset, ev.end, safe_detail
                ))
            }
        }
        TraceEventKind::Ltm => status::cyan_bold(&format!("LTM {} ({})", safe_rule, safe_detail)),
        TraceEventKind::Conj => status::cyan_bold(&format!("CONJ {} ({})", safe_rule, safe_detail)),
        TraceEventKind::Goal if is_goal_fail => {
            status::red_bold(&format!("GOAL FAIL {} ({})", safe_rule, safe_detail))
        }
        TraceEventKind::Goal => {
            status::magenta_bold(&format!("GOAL {} ({})", safe_rule, safe_detail))
        }
        TraceEventKind::Cut => status::magenta_bold(&format!("CUT {} ({})", safe_rule, safe_detail)),
        TraceEventKind::Backtrack => {
            status::red(&format!("BACKTRACK {} ({})", safe_rule, safe_detail))
        }
        other => format!("{} {}", sanitize_terminal_text(other.as_str()), safe_rule),
    };

    let cursor_off = if ev.kind == TraceEventKind::Fail && ev.end > ev.offset {
        ev.end
    } else {
        ev.offset
    };
    let safe_off = clamp_char_boundary(input, cursor_off);
    let safe_end = if ev.kind == TraceEventKind::Fail || is_goal_fail {
        safe_off
    } else {
        clamp_char_boundary(input, ev.end.max(safe_off))
    };
    let rest_start = if safe_end > safe_off {
        safe_end
    } else if let Some(ch) = input[safe_off..].chars().next() {
        safe_off + ch.len_utf8()
    } else {
        input.len()
    };
    let (matched_prefix, active_span, remainder) =
        viewport_slices(input, safe_off, safe_end, rest_start);

    let cursor_line = format!(
        "{}{}{}",
        status::green(&matched_prefix),
        if matches!(ev.kind, TraceEventKind::Fail | TraceEventKind::Backtrack) || is_goal_fail {
            status::red_underline_bold(&active_span)
        } else if matches!(ev.kind, TraceEventKind::Ltm | TraceEventKind::Conj) {
            status::cyan_underline_bold(&active_span)
        } else if matches!(ev.kind, TraceEventKind::Goal | TraceEventKind::Cut) {
            status::magenta_underline_bold(&active_span)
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
    if ev.kind == TraceEventKind::Enter && !safe_detail.is_empty() {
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
                let safe_key = truncate_chars(&sanitize_terminal_text(k), 48);
                let safe_val = truncate_chars(
                    &sanitize_terminal_text(&escape_kk_string(&truncate_chars(v, 72))),
                    96,
                );
                format!("$<{}>=\"{}\"", safe_key, safe_val)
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
#[cfg(test)]
pub fn render_debug_frame(input: &str, ev: &TraceEvent, step_idx: usize, total: usize) -> String {
    render_debug_frame_with_stack(input, ev, step_idx, total, &[])
}

/// Precomputes the live rule call-stack snapshot at every trace event so
/// forward/backward time-travel, `goto`, and `info` are always O(1) and exact.
pub fn compute_event_stacks(events: &[TraceEvent]) -> Vec<Vec<String>> {
    let mut out = Vec::with_capacity(events.len());
    let mut stack: Vec<String> = Vec::new();
    for ev in events {
        if ev.kind == TraceEventKind::Enter {
            stack.truncate(ev.depth);
            stack.push(ev.rule.clone());
            out.push(stack.clone());
        } else if matches!(ev.kind, TraceEventKind::Match | TraceEventKind::Fail) {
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
fn analyze_failure(
    input: &str,
    events: &[TraceEvent],
    parse_err: Option<&ParseError>,
) -> (usize, usize, usize, Vec<String>) {
    let deepest = if let Some(err) = parse_err {
        err.offset
    } else {
        let mut deepest_fail: Option<usize> = None;
        for ev in events {
            if ev.kind == TraceEventKind::Fail
                || (ev.kind == TraceEventKind::Goal && ev.detail.starts_with("missing "))
            {
                let reach = ev.end.max(ev.offset);
                deepest_fail = Some(deepest_fail.map_or(reach, |d| d.max(reach)));
            }
        }
        match deepest_fail {
            Some(d) => d,
            None => events
                .iter()
                .map(|ev| ev.end.max(ev.offset))
                .max()
                .unwrap_or(0),
        }
    };
    let safe_pos = clamp_char_boundary(input, deepest);
    let prefix = &input[..safe_pos];
    let line_no = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let line_start = prefix.rfind('\n').map(|i| i + 1).unwrap_or(0);
    let col_chars = input[line_start..safe_pos].chars().count();

    let mut failed_rules: Vec<String> = Vec::new();
    for ev in events {
        let is_fail = ev.kind == TraceEventKind::Fail
            || (ev.kind == TraceEventKind::Goal && ev.detail.starts_with("missing "));
        if is_fail && ev.end.max(ev.offset) == deepest {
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
/// ("why did my parse fail?"), prioritizing committed `::` / `~` goal-matching
/// [`ParseError`] diagnostics when available.
pub fn render_failure_diagnosis_with_error(
    input: &str,
    events: &[TraceEvent],
    parse_err: Option<&ParseError>,
) -> String {
    let (safe_pos, line_no, col_chars, failed_rules) = analyze_failure(input, events, parse_err);
    let prefix = &input[..safe_pos];
    let line_start = prefix.rfind('\n').map(|i| i + 1).unwrap_or(0);
    let line_end = input[safe_pos..]
        .find('\n')
        .map(|off| safe_pos + off)
        .unwrap_or(input.len());
    let line_text = sanitize_terminal_text(&input[line_start..line_end]);
    let caret_col = sanitize_terminal_text(&input[line_start..safe_pos])
        .chars()
        .count();

    let committed_tag = if parse_err.is_some_and(|e| e.committed) {
        " [committed]"
    } else {
        ""
    };
    let mut out = String::new();
    out.push_str(&format!(
        "Deepest parse failure at byte {} (line {}, col {}){}:\n",
        safe_pos,
        line_no,
        col_chars + 1,
        committed_tag
    ));
    out.push_str(&format!("  {} | {}\n", line_no, line_text));
    let pad = " ".repeat(line_no.to_string().len() + 3 + caret_col);
    out.push_str(&format!("  {}^\n", pad));
    if let Some(err) = parse_err {
        out.push_str(&format!(
            "  error: {}\n",
            sanitize_terminal_text(&err.message)
        ));
    }
    if failed_rules.is_empty() {
        out.push_str("  rules: (no failed rules recorded at deepest offset)\n");
    } else {
        out.push_str(&format!("  rules: {}\n", failed_rules.join(", ")));
    }
    out
}

/// Renders multi-line numbered input context (2 lines before/after) around the
/// active event cursor (`l` / `list` / `context`).
pub fn render_multiline_context(input: &str, ev: &TraceEvent) -> String {
    let cursor_off = if ev.kind == TraceEventKind::Fail && ev.end > ev.offset {
        ev.end
    } else {
        ev.offset
    };
    let safe_off = clamp_char_boundary(input, cursor_off);
    let lines: Vec<&str> = input.split('\n').collect();
    let cur_line_idx = input[..safe_off].bytes().filter(|&b| b == b'\n').count();
    let line_start = input[..safe_off].rfind('\n').map(|i| i + 1).unwrap_or(0);
    let raw_col = input[line_start..safe_off].chars().count();
    let caret_col = sanitize_terminal_text(&input[line_start..safe_off])
        .chars()
        .count();

    let first_line = cur_line_idx.saturating_sub(2);
    let last_line = (cur_line_idx + 2).min(lines.len().saturating_sub(1));
    let num_width = (last_line + 1).to_string().len();

    let mut out = format!(
        "Input Context around byte {} (L{}:C{}):\n",
        safe_off,
        cur_line_idx + 1,
        raw_col + 1
    );
    for idx in first_line..=last_line {
        let marker = if idx == cur_line_idx { ">" } else { " " };
        let raw_line = lines.get(idx).copied().unwrap_or("");
        let clean = sanitize_terminal_text(raw_line.strip_suffix('\r').unwrap_or(raw_line));
        out.push_str(&format!(
            "  {} {:>width$} | {}\n",
            marker,
            idx + 1,
            clean,
            width = num_width
        ));
        if idx == cur_line_idx {
            let pad = " ".repeat(num_width + 3 + caret_col);
            out.push_str(&format!("    {}^\n", pad));
        }
    }
    out
}

/// Renders all Raku S05 `~` goal-matching events recorded through `upto_idx`
/// (`g` / `goals`).
pub fn render_goal_events(events: &[TraceEvent], upto_idx: usize) -> String {
    let mut out = String::from("Goal-Matching Events (`~`):\n");
    let mut shown = 0usize;
    for (i, ev) in events
        .iter()
        .enumerate()
        .take(upto_idx.saturating_add(1))
    {
        if ev.kind == TraceEventKind::Goal {
            shown += 1;
            out.push_str(&format!(
                "  step {:<4} [{}..{}] <{}> {}\n",
                i + 1,
                ev.offset,
                ev.end,
                sanitize_terminal_text(&ev.rule),
                sanitize_terminal_text(&ev.detail)
            ));
        }
    }
    if shown == 0 {
        let total_goals = events
            .iter()
            .filter(|ev| ev.kind == TraceEventKind::Goal)
            .count();
        if total_goals == 0 {
            out.push_str("  (no goal-matching events in this trace)\n");
        } else {
            out.push_str(&format!(
                "  (no goal events yet; {} later in trace — use `rg` to jump to next goal)\n",
                total_goals
            ));
        }
    }
    out
}

fn render_debugger_help() -> &'static str {
    concat!(
        "KikkoScript Grammar Debugger Commands (`@jnthn` Grammar::Debugger style):\n",
        "  Stepping:\n",
        "    Enter / s / step        Step forward 1 event\n",
        "    n / next                Step over nested subrules at current depth\n",
        "    u / up                  Step out of current rule\n",
        "    p / prev / back         Step backward 1 event (time-travel)\n",
        "    goto <N>                Jump to 1-based step number N\n",
        "    f <off> / find <off>    Run forward to byte offset >= off\n",
        "  Run-Until:\n",
        "    c / continue            Continue until next breakpoint or end\n",
        "    rf / run-fail           Run until next rule or goal failure\n",
        "    rb / run-backtrack      Run until next backtrack event\n",
        "    rg / run-goal           Run until next `~` goal-matching event\n",
        "    until <rule>            Run until entering <rule>\n",
        "  Breakpoints & Filters:\n",
        "    b / bp <spec>           Add breakpoint: <rule>, <rule> @ <off>, <rule> @= <off>,\n",
        "                            <rule> if fail|match|offset|depth|line|prefix|capture\n",
        "    bp / bp list            List active breakpoints, ignores, and event toggles\n",
        "    d / bp rm [<rule|#N>]   Remove breakpoint by rule name, #index, or all (`bp rm`)\n",
        "    ignore / unignore <r>   Suppress or restore stepping stops on rule <r>\n",
        "    bf / break-fail         Toggle automatic break on failures\n",
        "    bb / break-backtrack    Toggle automatic break on backtracks\n",
        "    bg / break-goal         Toggle automatic break on `~` goal events\n",
        "  Inspection & Analysis:\n",
        "    i / info                Show current frame details and debugger state\n",
        "    l / list / context      Show multi-line input context around cursor\n",
        "    g / goals               Show Raku S05 `~` goal-matching events so far\n",
        "    t / tree                Show matched rules tree up to current step\n",
        "    w / why                 Show deepest / committed / FAILGOAL diagnosis\n",
        "    r / profile / summary   Show per-rule enter/fail/backtrack/LTM/goal/cut profile\n",
        "    h / help / ?            Show this help message\n",
        "    q / quit                Exit debugger\n",
    )
}

/// Computes per-rule enter/match/fail/backtrack/ltm/conj/goal/cut counts
/// attributing `<ltm>`, `<quant>`, `<conj>`, and `<cut>` events to the
/// enclosing grammar rule on the stack.
pub fn compute_rule_profile(events: &[TraceEvent]) -> Vec<(String, RuleStats)> {
    let mut stats: BTreeMap<String, RuleStats> = BTreeMap::new();
    let mut stack: Vec<String> = Vec::new();
    for ev in events {
        match ev.kind {
            TraceEventKind::Enter => {
                stack.truncate(ev.depth);
                stack.push(ev.rule.clone());
                stats.entry(ev.rule.clone()).or_default().enters += 1;
            }
            TraceEventKind::Match => {
                stats.entry(ev.rule.clone()).or_default().matches += 1;
                stack.truncate(ev.depth);
            }
            TraceEventKind::Fail => {
                stats.entry(ev.rule.clone()).or_default().fails += 1;
                stack.truncate(ev.depth);
            }
            TraceEventKind::Backtrack => {
                let owner = stack.last().cloned().unwrap_or_else(|| ev.rule.clone());
                stats.entry(owner).or_default().backtracks += 1;
            }
            TraceEventKind::Ltm => {
                let owner = stack.last().cloned().unwrap_or_else(|| ev.rule.clone());
                stats.entry(owner).or_default().ltm += 1;
            }
            TraceEventKind::Conj => {
                let owner = stack.last().cloned().unwrap_or_else(|| ev.rule.clone());
                stats.entry(owner).or_default().conj += 1;
            }
            TraceEventKind::Goal => {
                let owner = stack.last().cloned().unwrap_or_else(|| ev.rule.clone());
                stats.entry(owner).or_default().goals += 1;
            }
            TraceEventKind::Cut => {
                let owner = stack.last().cloned().unwrap_or_else(|| ev.rule.clone());
                stats.entry(owner).or_default().cuts += 1;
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

/// Aggregates per-rule enter/match/fail/backtrack/ltm/goal/cut/conj counts
/// sorted by backtracks descending to surface grammar performance hotspots.
pub fn render_rule_profile(events: &[TraceEvent]) -> String {
    let rows = compute_rule_profile(events);
    let mut out = String::from("Rule & Backtrack Profile:\n");
    out.push_str(
        "  rule                 enter  match  fail   backtrack  ltm   goal  cut   conj\n",
    );
    for (rule, s) in rows {
        out.push_str(&format!(
            "  {:<20} {:<6} {:<6} {:<6} {:<10} {:<5} {:<5} {:<5} {}\n",
            sanitize_terminal_text(&rule),
            s.enters,
            s.matches,
            s.fails,
            s.backtracks,
            s.ltm,
            s.goals,
            s.cuts,
            s.conj
        ));
    }
    out
}

/// Renders an indented trace tree of matched rules up through `upto_idx` (inclusive).
pub fn render_match_tree(input: &str, events: &[TraceEvent], upto_idx: usize) -> String {
    let mut out = String::from("Matched Rules Tree:\n");
    let mut any = false;
    for ev in events.iter().take(upto_idx.saturating_add(1)) {
        if ev.kind == TraceEventKind::Match {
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

/// Renders a zero-dependency machine-readable JSON report for `--json` mode,
/// including structured `ParseError` goal/committed metadata when available.
pub fn render_json_report_with_error(
    input: &str,
    events: &[TraceEvent],
    matched: bool,
    parse_err: Option<&ParseError>,
) -> String {
    let profile = compute_rule_profile(events);
    let (fail_off, fail_line, fail_col, fail_rules) = analyze_failure(input, events, parse_err);
    let mut out = String::from("{\n");
    out.push_str(&format!("  \"matched\": {},\n", matched));
    out.push_str(&format!("  \"eventCount\": {},\n", events.len()));
    let committed = parse_err.is_some_and(|e| e.committed);
    let err_msg_json = match parse_err {
        Some(err) => json_escape(&err.message),
        None => "null".to_string(),
    };
    out.push_str(&format!(
        "  \"diagnosis\": {{\"offset\": {}, \"line\": {}, \"col\": {}, \"committed\": {}, \"message\": {}, \"rules\": [",
        fail_off,
        fail_line,
        fail_col + 1,
        committed,
        err_msg_json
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
            "    {{\"rule\": {}, \"enters\": {}, \"matches\": {}, \"fails\": {}, \"backtracks\": {}, \"ltm\": {}, \"conj\": {}, \"goals\": {}, \"cuts\": {}}}{}\n",
            json_escape(rule),
            st.enters,
            st.matches,
            st.fails,
            st.backtracks,
            st.ltm,
            st.conj,
            st.goals,
            st.cuts,
            if i + 1 < profile.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n  \"events\": [\n");
    for (i, ev) in events.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"step\": {}, \"kind\": {}, \"rule\": {}, \"depth\": {}, \"offset\": {}, \"end\": {}, \"detail\": {}, \"captures\": {{",
            i + 1,
            json_escape(ev.kind.as_str()),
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

/// Renders a zero-dependency machine-readable JSON report for `--json` mode.
#[cfg(test)]
pub fn render_json_report(input: &str, events: &[TraceEvent], matched: bool) -> String {
    render_json_report_with_error(input, events, matched, None)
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

#[derive(Debug, Clone, PartialEq, Eq)]
enum StepMode {
    Stop,
    ForceStop,
    Continue,
    Next { target_depth: usize },
    StepOut { target_depth: usize },
    FindOffset(usize),
    RunToFail,
    RunToBacktrack,
    RunToGoal,
    RunToRule(String),
}

fn is_fail_event(ev: &TraceEvent) -> bool {
    ev.kind == TraceEventKind::Fail
        || (ev.kind == TraceEventKind::Goal && ev.detail.starts_with("missing "))
}

/// Runs the interactive TUI step loop over `events` against any `BufRead` /
/// `Write` pair with default debugger configuration.
#[cfg(test)]
pub fn run_debugger_loop<R: BufRead, W: Write>(
    input: &str,
    events: &[TraceEvent],
    matched: bool,
    reader: &mut R,
    writer: &mut W,
) -> io::Result<()> {
    run_debugger_loop_with_options(
        input,
        events,
        matched,
        None,
        DebuggerConfig::default(),
        reader,
        writer,
    )
}

/// Runs the interactive TUI step loop over `events` with optional [`ParseError`]
/// and pre-configured [`DebuggerConfig`] (CLI `--break`, `--break-fail`,
/// `--ignore`).
pub fn run_debugger_loop_with_options<R: BufRead, W: Write>(
    input: &str,
    events: &[TraceEvent],
    matched: bool,
    parse_err: Option<&ParseError>,
    config: DebuggerConfig,
    reader: &mut R,
    writer: &mut W,
) -> io::Result<()> {
    let stacks = compute_event_stacks(events);
    let line_starts = compute_line_starts(input);
    let mut breakpoints: Vec<Breakpoint> = config.breakpoints;
    let mut ignored: BTreeSet<String> = config.ignored;
    let mut break_on_fail = config.break_on_fail;
    let mut break_on_backtrack = config.break_on_backtrack;
    let mut break_on_goal = config.break_on_goal;
    let mut mode = StepMode::Stop;
    let mut line = String::new();

    writeln!(
        writer,
        "KikkoScript Grammar Debugger ({} trace events; type `h` for help — [Enter/s] step, [n] next, [u] up, [p] prev, [rf/rb/rg] run-until, [b/bp] break, [l] context, [g] goals, [w] why, [r] profile, [c] continue, [q] quit)",
        events.len()
    )?;

    let mut idx = 0usize;
    while idx < events.len() {
        let ev = &events[idx];
        let owner = stacks[idx].last().map(String::as_str);
        let hit_bp = breakpoints
            .iter()
            .any(|bp| bp.matches(input, &line_starts, ev, owner));
        let hit_fail = break_on_fail && is_fail_event(ev);
        let hit_bt = break_on_backtrack && ev.kind == TraceEventKind::Backtrack;
        let hit_goal = break_on_goal && ev.kind == TraceEventKind::Goal;
        let is_ignored = ignored.contains(&ev.rule);

        let should_stop = if matches!(mode, StepMode::ForceStop)
            || hit_bp
            || hit_fail
            || hit_bt
            || hit_goal
        {
            true
        } else if is_ignored && !matches!(mode, StepMode::Stop | StepMode::RunToRule(_)) {
            false
        } else {
            match &mode {
                StepMode::Stop => !is_ignored,
                StepMode::ForceStop => true,
                StepMode::Continue => false,
                StepMode::Next { target_depth } => {
                    ev.depth <= *target_depth
                        && matches!(
                            ev.kind,
                            TraceEventKind::Enter | TraceEventKind::Match | TraceEventKind::Fail
                        )
                }
                StepMode::StepOut { target_depth } => {
                    if *target_depth == 0 {
                        ev.depth == 0
                            && matches!(ev.kind, TraceEventKind::Match | TraceEventKind::Fail)
                    } else {
                        ev.depth < *target_depth
                    }
                }
                StepMode::FindOffset(target_off) => {
                    ev.offset >= *target_off || ev.end >= *target_off
                }
                StepMode::RunToFail => is_fail_event(ev),
                StepMode::RunToBacktrack => ev.kind == TraceEventKind::Backtrack,
                StepMode::RunToGoal => ev.kind == TraceEventKind::Goal,
                StepMode::RunToRule(target_rule) => {
                    ev.kind == TraceEventKind::Enter && ev.rule == *target_rule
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
            } else if cmd == "h" || cmd == "help" || cmd == "?" {
                write!(writer, "{}", render_debugger_help())?;
            } else if cmd == "p" || cmd == "prev" || cmd == "back" {
                if idx == 0 {
                    writeln!(writer, "  already at step 1")?;
                } else {
                    let prev_visible = (0..idx).rev().find(|&j| {
                        let pev = &events[j];
                        let powner = stacks[j].last().map(String::as_str);
                        !ignored.contains(&pev.rule)
                            || breakpoints
                                .iter()
                                .any(|bp| bp.matches(input, &line_starts, pev, powner))
                            || (break_on_fail && is_fail_event(pev))
                            || (break_on_backtrack && pev.kind == TraceEventKind::Backtrack)
                            || (break_on_goal && pev.kind == TraceEventKind::Goal)
                    });
                    if let Some(target_idx) = prev_visible {
                        mode = StepMode::ForceStop;
                        break target_idx;
                    } else {
                        writeln!(writer, "  already at first visible step")?;
                    }
                }
            } else if let Some(step_str) = cmd.strip_prefix("goto ") {
                match step_str.trim().parse::<usize>() {
                    Ok(step) if step >= 1 && step <= events.len() => {
                        mode = StepMode::ForceStop;
                        break step - 1;
                    }
                    _ => {
                        writeln!(
                            writer,
                            "  invalid step `{}` (valid range: 1..={})",
                            sanitize_terminal_text(step_str.trim()),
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
            } else if let Some(off_str) =
                cmd.strip_prefix("f ").or_else(|| cmd.strip_prefix("find "))
            {
                match off_str.trim().parse::<usize>() {
                    Ok(target) => {
                        mode = StepMode::FindOffset(target);
                        break idx + 1;
                    }
                    Err(_) => {
                        writeln!(
                            writer,
                            "  invalid byte offset `{}`",
                            sanitize_terminal_text(off_str.trim())
                        )?;
                    }
                }
            } else if cmd == "rf" || cmd == "run-fail" {
                mode = StepMode::RunToFail;
                break idx + 1;
            } else if cmd == "rb" || cmd == "run-backtrack" {
                mode = StepMode::RunToBacktrack;
                break idx + 1;
            } else if cmd == "rg" || cmd == "run-goal" {
                mode = StepMode::RunToGoal;
                break idx + 1;
            } else if let Some(target_rule) = cmd
                .strip_prefix("until ")
                .or_else(|| cmd.strip_prefix("run "))
            {
                let r = target_rule.trim();
                if r.is_empty() {
                    writeln!(writer, "  expected rule name after `until`")?;
                } else {
                    mode = StepMode::RunToRule(r.to_string());
                    break idx + 1;
                }
            } else if cmd == "w" || cmd == "why" {
                write!(
                    writer,
                    "{}",
                    render_failure_diagnosis_with_error(input, events, parse_err)
                )?;
            } else if cmd == "r" || cmd == "summary" || cmd == "profile" {
                write!(writer, "{}", render_rule_profile(events))?;
            } else if cmd == "t" || cmd == "tree" {
                write!(writer, "{}", render_match_tree(input, events, idx))?;
            } else if cmd == "l" || cmd == "list" || cmd == "context" {
                write!(writer, "{}", render_multiline_context(input, ev))?;
            } else if cmd == "g" || cmd == "goals" {
                write!(writer, "{}", render_goal_events(events, idx))?;
            } else if cmd == "i" || cmd == "info" {
                writeln!(writer, "  step:            {}/{}", idx + 1, events.len())?;
                writeln!(
                    writer,
                    "  event:           {} `{}` (depth {}, bytes {}..{})",
                    ev.kind,
                    sanitize_terminal_text(&ev.rule),
                    ev.depth,
                    ev.offset,
                    ev.end
                )?;
                if !ev.detail.is_empty() {
                    writeln!(
                        writer,
                        "  detail:          {}",
                        sanitize_terminal_text(&ev.detail)
                    )?;
                }
                writeln!(
                    writer,
                    "  stack:           {}",
                    stacks[idx]
                        .iter()
                        .map(|s| sanitize_terminal_text(s))
                        .collect::<Vec<_>>()
                        .join(" > ")
                )?;
                writeln!(
                    writer,
                    "  break-fail:      {}",
                    if break_on_fail { "on" } else { "off" }
                )?;
                writeln!(
                    writer,
                    "  break-backtrack: {}",
                    if break_on_backtrack { "on" } else { "off" }
                )?;
                writeln!(
                    writer,
                    "  break-goal:      {}",
                    if break_on_goal { "on" } else { "off" }
                )?;
                if !breakpoints.is_empty() {
                    let bps: Vec<String> = breakpoints
                        .iter()
                        .enumerate()
                        .map(|(bi, bp)| format!("#{} {}", bi + 1, bp.describe()))
                        .collect();
                    writeln!(writer, "  breaks:          {}", bps.join(", "))?;
                }
                if !ignored.is_empty() {
                    let ign: Vec<String> = ignored
                        .iter()
                        .map(|r| sanitize_terminal_text(r))
                        .collect();
                    writeln!(writer, "  ignored:         {}", ign.join(", "))?;
                }
            } else if cmd == "break-fail" || cmd == "bf" {
                break_on_fail = !break_on_fail;
                writeln!(
                    writer,
                    "  break-on-fail {}",
                    if break_on_fail { "enabled" } else { "disabled" }
                )?;
            } else if cmd == "break-backtrack" || cmd == "bb" {
                break_on_backtrack = !break_on_backtrack;
                writeln!(
                    writer,
                    "  break-on-backtrack {}",
                    if break_on_backtrack {
                        "enabled"
                    } else {
                        "disabled"
                    }
                )?;
            } else if cmd == "break-goal" || cmd == "bg" {
                break_on_goal = !break_on_goal;
                writeln!(
                    writer,
                    "  break-on-goal {}",
                    if break_on_goal { "enabled" } else { "disabled" }
                )?;
            } else if let Some(rule_name) = cmd.strip_prefix("ignore ") {
                let r = rule_name.trim();
                if !r.is_empty() {
                    ignored.insert(r.to_string());
                    writeln!(writer, "  ignoring rule `{}`", sanitize_terminal_text(r))?;
                }
            } else if let Some(rule_name) = cmd.strip_prefix("unignore ") {
                let r = rule_name.trim();
                ignored.remove(r);
                writeln!(
                    writer,
                    "  stopped ignoring rule `{}`",
                    sanitize_terminal_text(r)
                )?;
            } else if cmd == "c" || cmd == "continue" {
                mode = StepMode::Continue;
                break idx + 1;
            } else if cmd == "q" || cmd == "quit" {
                return Ok(());
            } else if cmd == "bp" || cmd == "bp list" || cmd == "breakpoints" {
                if breakpoints.is_empty() {
                    writeln!(writer, "  no rule breakpoints set")?;
                } else {
                    for (bi, bp) in breakpoints.iter().enumerate() {
                        writeln!(writer, "  #{} {}", bi + 1, bp.describe())?;
                    }
                }
                writeln!(
                    writer,
                    "  toggles: break-fail={}, break-backtrack={}, break-goal={}",
                    if break_on_fail { "on" } else { "off" },
                    if break_on_backtrack { "on" } else { "off" },
                    if break_on_goal { "on" } else { "off" }
                )?;
                if !ignored.is_empty() {
                    let ign: Vec<String> = ignored
                        .iter()
                        .map(|r| sanitize_terminal_text(r))
                        .collect();
                    writeln!(writer, "  ignored: {}", ign.join(", "))?;
                }
            } else if cmd == "bp rm" || cmd == "bp clear" {
                let cleared = breakpoints.len();
                breakpoints.clear();
                writeln!(writer, "  cleared {} breakpoint(s)", cleared)?;
            } else if let Some(target) = cmd
                .strip_prefix("bp rm ")
                .or_else(|| cmd.strip_prefix("d "))
                .or_else(|| cmd.strip_prefix("delete "))
            {
                let t = target.trim();
                if let Some(num_str) = t.strip_prefix('#') {
                    match num_str.parse::<usize>() {
                        Ok(n) if n >= 1 && n <= breakpoints.len() => {
                            let removed = breakpoints.remove(n - 1);
                            writeln!(writer, "  breakpoint removed: `{}`", removed.describe())?;
                        }
                        _ => {
                            writeln!(
                                writer,
                                "  invalid breakpoint index `{}`",
                                sanitize_terminal_text(t)
                            )?;
                        }
                    }
                } else {
                    let before = breakpoints.len();
                    breakpoints.retain(|bp| bp.rule != t);
                    if breakpoints.len() < before {
                        writeln!(
                            writer,
                            "  breakpoint removed on rule `{}`",
                            sanitize_terminal_text(t)
                        )?;
                    } else {
                        writeln!(
                            writer,
                            "  no breakpoint on rule `{}`",
                            sanitize_terminal_text(t)
                        )?;
                    }
                }
            } else if let Some(spec) = cmd
                .strip_prefix("bp ")
                .or_else(|| cmd.strip_prefix("b "))
                .or_else(|| cmd.strip_prefix("break "))
            {
                match parse_breakpoint_spec(spec) {
                    Ok(bp) => {
                        let desc = bp.describe();
                        let is_uncond = bp.cond == BreakCond::Always;
                        if !breakpoints.contains(&bp) {
                            breakpoints.push(bp);
                        }
                        if is_uncond {
                            writeln!(writer, "  breakpoint set on rule `{}`", desc)?;
                        } else {
                            writeln!(writer, "  breakpoint set: `{}`", desc)?;
                        }
                    }
                    Err(msg) => {
                        writeln!(writer, "  {}", sanitize_terminal_text(&msg))?;
                    }
                }
            } else {
                writeln!(
                    writer,
                    "  unknown command `{}` (type `h` for help)",
                    sanitize_terminal_text(cmd)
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
        write!(
            writer,
            "{}",
            render_failure_diagnosis_with_error(input, events, parse_err)
        )?;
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

const MAX_DEBUG_GRAMMAR_BYTES: u64 = 16 * 1024 * 1024;
const MAX_DEBUG_GRAMMAR_SIBLING_FILES: usize = 64;
const MAX_DEBUG_GRAMMAR_DIR_ENTRIES: usize = MAX_DEBUG_GRAMMAR_SIBLING_FILES * 64;
const MAX_DEBUG_GRAMMAR_MODULE_DEPTH: usize = 16;

struct ModuleLoadBudget {
    files_loaded: usize,
    bytes_remaining: usize,
}

fn is_safe_module_segment(name: &str) -> bool {
    !name.is_empty() && name != "." && name != ".." && !name.contains(['/', '\\', '\0'])
}

fn inspect_no_symlink(path: &Path) -> Result<Option<fs::Metadata>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "Security error: symlink `{}` is forbidden while loading grammar modules",
                    path.display()
                ));
            }
            Ok(Some(meta))
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!("Could not inspect `{}`: {}", path.display(), err)),
    }
}

fn read_module_source_bounded(
    path: &Path,
    budget: &mut ModuleLoadBudget,
) -> Result<Arc<Source>, String> {
    if budget.files_loaded >= MAX_DEBUG_GRAMMAR_SIBLING_FILES {
        return Err(format!(
            "Grammar module tree exceeded maximum sibling file limit ({} files)",
            MAX_DEBUG_GRAMMAR_SIBLING_FILES
        ));
    }
    let contents = crate::manifest::read_regular_utf8_nofollow_bounded(path, budget.bytes_remaining)?;
    budget.files_loaded += 1;
    budget.bytes_remaining = budget.bytes_remaining.saturating_sub(contents.len());
    Ok(Source::named(&contents, &path.display().to_string()))
}

fn find_dir_entry_point(dir: &Path) -> Result<Option<PathBuf>, String> {
    let mod_path = dir.join("mod.kk");
    let main_path = dir.join("main.kk");
    let mod_meta = inspect_no_symlink(&mod_path)?;
    let main_meta = inspect_no_symlink(&main_path)?;
    let has_mod = mod_meta.as_ref().is_some_and(fs::Metadata::is_file);
    let has_main = main_meta.as_ref().is_some_and(fs::Metadata::is_file);
    if has_mod && has_main {
        return Err(format!(
            "Two potential entry points (`{}` and `{}`) for module directory `{}`",
            mod_path.display(),
            main_path.display(),
            dir.display()
        ));
    }
    if has_mod {
        Ok(Some(mod_path))
    } else if has_main {
        Ok(Some(main_path))
    } else {
        Ok(None)
    }
}

fn load_subdir_children(
    dir: &Path,
    skip_entry_files: bool,
    depth: usize,
    budget: &mut ModuleLoadBudget,
) -> Result<Vec<Module>, String> {
    load_subdir_children_with_entry_cap(
        dir,
        skip_entry_files,
        depth,
        budget,
        MAX_DEBUG_GRAMMAR_DIR_ENTRIES,
    )
}

fn load_subdir_children_with_entry_cap(
    dir: &Path,
    skip_entry_files: bool,
    depth: usize,
    budget: &mut ModuleLoadBudget,
    max_entries: usize,
) -> Result<Vec<Module>, String> {
    if depth > MAX_DEBUG_GRAMMAR_MODULE_DEPTH {
        return Err(format!(
            "Grammar module directory nesting exceeded maximum depth ({}) at `{}`",
            MAX_DEBUG_GRAMMAR_MODULE_DEPTH,
            dir.display()
        ));
    }
    let rd = fs::read_dir(dir)
        .map_err(|err| format!("Could not read module directory `{}`: {}", dir.display(), err))?;
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in rd {
        let entry = entry.map_err(|err| {
            format!(
                "Could not read entry in module directory `{}`: {}",
                dir.display(),
                err
            )
        })?;
        if paths.len() >= max_entries {
            return Err(format!(
                "Grammar module directory `{}` exceeded maximum directory entry limit ({})",
                dir.display(),
                max_entries
            ));
        }
        paths.push(entry.path());
    }
    paths.sort();

    let mut file_children: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut subdirs: BTreeMap<String, PathBuf> = BTreeMap::new();

    for p in paths {
        let Some(name) = p.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        let is_kk_file = p.extension().and_then(|e| e.to_str()) == Some("kk");
        // Skip ignored build/VCS/Nix output directories (`.git`, `target`,
        // `result`, hidden non-`.kk` entries) before symlink inspection so a
        // Nix `./result` symlink does not falsely trigger symlink rejection.
        if !is_kk_file && (name.starts_with('.') || matches!(name, "target" | "result")) {
            continue;
        }
        let Some(meta) = inspect_no_symlink(&p)? else {
            continue;
        };
        if meta.is_dir() {
            subdirs.insert(name.to_string(), p);
        } else if meta.is_file() && is_kk_file {
            let Some(stem) = p.file_stem().and_then(|s| s.to_str()) else {
                continue;
            };
            if (skip_entry_files && matches!(stem, "mod" | "main"))
                || stem.ends_with("-test")
                || stem.ends_with("_test")
            {
                continue;
            }
            file_children.insert(stem.to_string(), p);
        }
    }

    let mut children = Vec::new();
    for (name, file_path) in file_children {
        let src = read_module_source_bounded(&file_path, budget)?;
        let nested = if let Some(sub_dir) = subdirs.remove(&name) {
            if let Some(dup_entry) = find_dir_entry_point(&sub_dir)? {
                return Err(format!(
                    "Duplicate child module `{}` (found both `{}` and `{}`)",
                    name,
                    file_path.display(),
                    dup_entry.display()
                ));
            }
            load_subdir_children_with_entry_cap(&sub_dir, false, depth + 1, budget, max_entries)?
        } else {
            Vec::new()
        };
        children.push(Module::from_parts(src, nested).with_name(name));
    }

    for (name, sub_dir) in subdirs {
        if let Some(entry_path) = find_dir_entry_point(&sub_dir)? {
            let src = read_module_source_bounded(&entry_path, budget)?;
            let nested =
                load_subdir_children_with_entry_cap(&sub_dir, true, depth + 1, budget, max_entries)?;
            children.push(Module::from_parts(src, nested).with_name(name));
        }
    }

    children.sort_by_key(Module::name);
    Ok(children)
}

fn load_named_child_module(
    dir: &Path,
    name: &str,
    depth: usize,
    budget: &mut ModuleLoadBudget,
) -> Result<Option<Module>, String> {
    if !is_safe_module_segment(name) {
        return Ok(None);
    }
    if depth > MAX_DEBUG_GRAMMAR_MODULE_DEPTH {
        return Err(format!(
            "Grammar module directory nesting exceeded maximum depth ({}) at `{}`",
            MAX_DEBUG_GRAMMAR_MODULE_DEPTH,
            dir.display()
        ));
    }

    let file_candidate = dir.join(format!("{}.kk", name));
    let dir_candidate = dir.join(name);
    let file_meta = inspect_no_symlink(&file_candidate)?;
    let dir_meta = inspect_no_symlink(&dir_candidate)?;

    if let Some(fm) = file_meta {
        if !fm.is_file() {
            return Err(format!(
                "Refusing to read `{}` because it is not a regular file",
                file_candidate.display()
            ));
        }
        let src = read_module_source_bounded(&file_candidate, budget)?;
        let nested = if dir_meta.as_ref().is_some_and(fs::Metadata::is_dir) {
            if let Some(dup_entry) = find_dir_entry_point(&dir_candidate)? {
                return Err(format!(
                    "Duplicate child module `{}` (found both `{}` and `{}`)",
                    name,
                    file_candidate.display(),
                    dup_entry.display()
                ));
            }
            load_subdir_children(&dir_candidate, false, depth + 1, budget)?
        } else {
            Vec::new()
        };
        return Ok(Some(Module::from_parts(src, nested).with_name(name)));
    }

    if dir_meta.as_ref().is_some_and(fs::Metadata::is_dir) {
        if let Some(entry_path) = find_dir_entry_point(&dir_candidate)? {
            let src = read_module_source_bounded(&entry_path, budget)?;
            let nested = load_subdir_children(&dir_candidate, true, depth + 1, budget)?;
            return Ok(Some(Module::from_parts(src, nested).with_name(name)));
        }
    }

    Ok(None)
}

fn collect_module_tree_refs(module: &Module, out: &mut BTreeSet<String>) {
    out.extend(extract_referenced_modules(module.source()));
    for child in module.children() {
        collect_module_tree_refs(child, out);
    }
}

/// Loads `path` together with any referenced sibling modules (transitively,
/// including companion directories and enclosing Umibudo package modules when
/// applicable) into a single [`Module`] tree ready for `Host::compile_module_bytecode`.
/// Preserves standalone single-file `.kk` scripts without `@pub` or `use`, while
/// enforcing `O_NOFOLLOW` symlink rejection and cumulative byte/file/depth caps.
pub(crate) fn load_debug_grammar_module(path: &Path, grammar_expr: &str) -> Result<Module, String> {
    let clean_path = crate::manifest::strip_trailing_slashes(path);
    let file_src = crate::manifest::read_regular_utf8_nofollow_bounded(
        &clean_path,
        MAX_DEBUG_GRAMMAR_BYTES as usize,
    )?;
    let driver = format!("{}\n({})\n", file_src, grammar_expr);
    if driver.len() > MAX_DEBUG_GRAMMAR_BYTES as usize {
        return Err(format!(
            "Grammar driver source for `{}` exceeds maximum size limit ({} bytes)",
            path.display(),
            MAX_DEBUG_GRAMMAR_BYTES
        ));
    }
    let driver_source = Source::named(&driver, &path.display().to_string());
    let initial_refs = extract_referenced_modules(&driver_source);
    if initial_refs.is_empty() {
        return Ok(Module::from_parts(driver_source, Vec::new()));
    }

    let parent_dir = clean_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let self_stem = clean_path.file_stem().and_then(|s| s.to_str());
    let companion_dir = self_stem
        .filter(|s| is_safe_module_segment(s))
        .map(|s| parent_dir.join(s))
        .filter(|d| fs::symlink_metadata(d).is_ok_and(|m| !m.file_type().is_symlink() && m.is_dir()));

    let mut budget = ModuleLoadBudget {
        files_loaded: 0,
        bytes_remaining: (MAX_DEBUG_GRAMMAR_BYTES as usize).saturating_sub(driver.len()),
    };

    let mut loaded: BTreeMap<String, Module> = BTreeMap::new();
    let mut visited_names: BTreeSet<String> = BTreeSet::new();
    let mut queue: Vec<String> = initial_refs.into_iter().collect();

    while let Some(name) = queue.pop() {
        if self_stem == Some(name.as_str()) || !visited_names.insert(name.clone()) {
            continue;
        }
        let mut found = load_named_child_module(parent_dir, &name, 1, &mut budget)?;
        if found.is_none() {
            if let Some(ref cdir) = companion_dir {
                found = load_named_child_module(cdir, &name, 1, &mut budget)?;
            }
        }
        if let Some(child_mod) = found {
            let mut nested_refs = BTreeSet::new();
            collect_module_tree_refs(&child_mod, &mut nested_refs);
            for dep in nested_refs {
                if self_stem != Some(dep.as_str()) && !visited_names.contains(&dep) {
                    queue.push(dep);
                }
            }
            loaded.insert(name, child_mod);
        }
    }

    // If any referenced module was not found as a local sibling, check whether
    // `parent_dir` lives inside an Umibudo package and resolve `lib`, package
    // name, or offline `[dependencies]` candidates.
    let unresolved: Vec<String> = visited_names
        .iter()
        .filter(|n| !loaded.contains_key(*n))
        .cloned()
        .collect();
    if !unresolved.is_empty() {
        match WorkspaceContext::discover(parent_dir) {
            Ok(ws_ctx) => {
                if let Ok(member) = ws_ctx.select_single_package(None, "kk debug-grammar") {
                    let resolve_opts = ResolveOptions {
                        lock_root: ws_ctx.lock_root.clone(),
                        allow_fetch: false,
                        locked: false,
                        verify_lock_if_present: true,
                        include_dev: false,
                    };
                    let pkg_candidates =
                        load_workspace_member_candidates(&ws_ctx, &member, &resolve_opts)?;
                    let mut pkg_queue: Vec<String> = unresolved;
                    let mut pkg_seen: BTreeSet<String> = loaded.keys().cloned().collect();
                    while let Some(name) = pkg_queue.pop() {
                        if self_stem == Some(name.as_str()) || !pkg_seen.insert(name.clone()) {
                            continue;
                        }
                        if let Some(cand) = pkg_candidates.get(&name) {
                            if budget.files_loaded >= MAX_DEBUG_GRAMMAR_SIBLING_FILES {
                                return Err(format!(
                                    "Grammar module tree exceeded maximum sibling file limit ({} files)",
                                    MAX_DEBUG_GRAMMAR_SIBLING_FILES
                                ));
                            }
                            budget.files_loaded += 1;
                            if !cand.is_isolated_scope() {
                                let mut dep_refs = BTreeSet::new();
                                collect_module_tree_refs(cand, &mut dep_refs);
                                for dep in dep_refs {
                                    if self_stem != Some(dep.as_str()) && !pkg_seen.contains(&dep) {
                                        pkg_queue.push(dep);
                                    }
                                }
                            }
                            loaded.insert(name, cand.clone());
                        }
                    }
                }
            }
            Err(err) if err == "The manifest file could not be found" => {}
            Err(err) => return Err(err),
        }
    }

    Ok(Module::from_parts(
        driver_source,
        loaded.into_values().collect(),
    ))
}

fn read_bounded_utf8<R: io::Read>(
    reader: R,
    max_bytes: u64,
    label: &str,
) -> Result<String, String> {
    let mut buf = Vec::new();
    reader
        .take(max_bytes.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| format!("Could not read {}: {}", label, e))?;
    if (buf.len() as u64) > max_bytes {
        return Err(format!(
            "{} exceeds maximum size limit ({} bytes)",
            label, max_bytes
        ));
    }
    String::from_utf8(buf).map_err(|_| format!("{} contains invalid UTF-8", label))
}

fn load_input_text(opts: &DebugGrammarOpts) -> Result<String, String> {
    if let Some(ref path) = opts.input_file {
        if path == Path::new("-") {
            read_bounded_utf8(io::stdin(), MAX_DEBUG_GRAMMAR_BYTES, "stdin")
        } else {
            crate::manifest::read_regular_utf8_nofollow_bounded(
                path,
                MAX_DEBUG_GRAMMAR_BYTES as usize,
            )
        }
    } else {
        opts.input
            .clone()
            .ok_or_else(|| "Missing input text for `kk debug-grammar`".to_string())
    }
}

fn extract_grammar_rules(val: &Data) -> Result<BTreeMap<String, Arc<RegexProgram>>, String> {
    let Data::Record(rec) = val else {
        return Err(format!(
            "Expected a grammar Record of Regex rules, found `{}`",
            val.format_preview(128)
        ));
    };
    let mut rules = BTreeMap::new();
    for (name, rule_val) in rec.iter() {
        match rule_val {
            Data::Regex(rx) => {
                rules.insert(name.clone(), Arc::clone(rx));
            }
            other => {
                return Err(format!(
                    "Grammar rule `{}` must be a Regex, found `{}`",
                    name,
                    other.format_preview(128)
                ));
            }
        }
    }
    Ok(rules)
}

fn trace_grammar_data(
    grammar_val: &Data,
    start_rule: &str,
    input: &str,
    max_steps: usize,
) -> Result<(bool, Option<ParseError>, Vec<TraceEvent>), String> {
    let rules = extract_grammar_rules(grammar_val)?;
    let mut step_budget = max_steps;
    let opts = GrammarOptions {
        max_steps,
        ..GrammarOptions::default()
    };
    let (res, events) =
        parse_grammar_spans(&rules, start_rule, input, opts, &mut step_budget, true);
    match res {
        Ok(_) => Ok((true, None, events)),
        Err(err) => Ok((false, Some(err), events)),
    }
}

/// Evaluates `file` inside a resource-bounded `Host` (no ambient OS/shell/IO)
/// to obtain the compiled grammar record, then traces it directly via
/// `kikkoscript::common::regex::parse_grammar_spans`, dispatching either
/// non-interactive report modes (`--json`, `--why`, `--profile`, `--trace`) or
/// the interactive `@jnthn`-style TUI step debugger.
pub fn debug_grammar(opts: DebugGrammarOpts) -> Result<(), String> {
    let mut initial_breaks = Vec::with_capacity(opts.breaks.len());
    for spec in &opts.breaks {
        let bp = parse_breakpoint_spec(spec).map_err(|e| {
            format!(
                "Invalid `--break` specification `{}`: {}",
                sanitize_terminal_text(spec),
                sanitize_terminal_text(&e)
            )
        })?;
        if !initial_breaks.contains(&bp) {
            initial_breaks.push(bp);
        }
    }
    let config = DebuggerConfig {
        breakpoints: initial_breaks,
        ignored: opts.ignores.iter().cloned().collect(),
        break_on_fail: opts.break_fail,
        break_on_backtrack: false,
        break_on_goal: false,
    };

    let module = load_debug_grammar_module(&opts.path, &opts.grammar_expr)?;
    let input = load_input_text(&opts)?;

    let mut host = Host::sandbox(10_000_000)
        .with_memory_budget(64 * 1024 * 1024)
        .with_max_frames(1024);
    let bytecode = host
        .compile_module_bytecode(&module)
        .map_err(|e| e.to_string())?;
    let grammar_val = host.run_bytecode(bytecode).map_err(|e| e.to_string())?;
    let max_steps = opts.max_steps.unwrap_or(10_000_000);
    let (matched, parse_err, events) =
        trace_grammar_data(&grammar_val, &opts.start_rule, &input, max_steps)?;

    if opts.json {
        print!(
            "{}",
            render_json_report_with_error(&input, &events, matched, parse_err.as_ref())
        );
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
            print!(
                "{}",
                render_failure_diagnosis_with_error(&input, &events, parse_err.as_ref())
            );
        }
        if opts.profile {
            print!("{}", render_rule_profile(&events));
        }
        return Ok(());
    }

    let stdin = io::stdin();
    let mut reader = stdin.lock();
    let mut stdout = io::stdout();
    run_debugger_loop_with_options(
        &input,
        &events,
        matched,
        parse_err.as_ref(),
        config,
        &mut reader,
        &mut stdout,
    )
    .map_err(|e| format!("Debugger I/O error: {}", e))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_trace(grammar_src: &str, start_rule: &str, input: &str) -> (bool, Vec<TraceEvent>) {
        let (matched, _, events) = run_trace_full(grammar_src, start_rule, input);
        (matched, events)
    }

    fn run_trace_full(
        grammar_src: &str,
        start_rule: &str,
        input: &str,
    ) -> (bool, Option<ParseError>, Vec<TraceEvent>) {
        let grammar_val = Host::sandbox(5_000_000).eval_str(grammar_src).unwrap();
        trace_grammar_data(&grammar_val, start_rule, input, 10_000_000).unwrap()
    }

    #[test]
    fn tui_grammar_debugger_steps_sets_breakpoints_and_continues() {
        let src = r#"
grammar G do
    rule top { <pair>+ }
    rule pair { $<k>=<ident> '=' $<v>=<digit>+ }
end
G
"#;
        let (matched, events) = run_trace(src, "top", "port = 8080");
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
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "top".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "child".into(),
                depth: 1,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "child".into(),
                depth: 1,
                offset: 0,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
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
G
"#;
        let (matched, events) = run_trace(src_ok, "top", "port = 8080\nhost = 443");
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
G
"#;
        let (matched2, events2) = run_trace(src_fail, "top", "port = oops");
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
G
"#;
        let (matched, events) = run_trace(src, "top", "ax");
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
        assert!(rendered.contains("step:            3/"));
        assert!(rendered.contains("Matched Rules Tree:"));
        assert!(rendered.contains("ignoring rule `ws`"));
        assert!(rendered.contains("break-on-fail enabled"));

        // Long input must be windowed to an 80-char viewport with `...`.
        let long_input = format!("{}TARGET{}", "a".repeat(120), "z".repeat(120));
        let ev = TraceEvent {
            kind: TraceEventKind::Match,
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

    #[test]
    fn wave6_jnthn_conditional_breakpoints_run_until_goals_conj_cut_and_context() {
        let src = r#"
grammar Lang do
    rule top { ^ <stmt>+ $ }
    rule stmt { <kw-let> | <paren> }
    rule kw-let { [ <ident> & 'let' ] :: <ident> '=' <digit>+ }
    rule paren { '(' ~ ')' <ident>+ }
end
Lang
"#;
        let bad_input = "let x = 1\n( foo bar";
        let (matched, parse_err, events) = run_trace_full(src, "top", bad_input);
        assert!(!matched);
        let err = parse_err.as_ref().expect("unclosed paren must yield ParseError");
        assert!(err.committed);
        assert!(err.message.contains("Expected closing ')'"));
        assert!(err.message.contains("line 2:1"));

        // Profile must attribute conj, goal, and cut counts to enclosing rules.
        let profile = compute_rule_profile(&events);
        let kw_stats = profile
            .iter()
            .find(|(r, _)| r == "kw-let")
            .map(|(_, s)| s)
            .expect("kw-let stats must exist");
        assert!(kw_stats.conj >= 1, "expected conj attribution on kw-let");
        assert!(kw_stats.cuts >= 1, "expected cut attribution on kw-let");
        let paren_stats = profile
            .iter()
            .find(|(r, _)| r == "paren")
            .map(|(_, s)| s)
            .expect("paren stats must exist");
        assert!(paren_stats.goals >= 2, "expected goal open + missing events on paren");

        // JSON report includes structured committed FAILGOAL message and new counters.
        let json = render_json_report_with_error(bad_input, &events, matched, parse_err.as_ref());
        assert!(json.contains("\"committed\": true"));
        assert!(json.contains("Expected closing ')'"));
        assert!(json.contains("\"goals\":"));
        assert!(json.contains("\"cuts\":"));
        assert!(json.contains("\"conj\":"));

        // Conditional breakpoint specs parse and match accurately.
        let bp_fail = parse_breakpoint_spec("paren if fail").unwrap();
        assert_eq!(bp_fail.cond, BreakCond::OnFail);
        let bp_off = parse_breakpoint_spec("paren @ 10").unwrap();
        assert_eq!(bp_off.cond, BreakCond::Offset(BreakCmp::Ge, 10));
        let bp_pfx = parse_breakpoint_spec("paren if prefix \"(\"").unwrap();
        assert_eq!(bp_pfx.cond, BreakCond::Prefix("(".into()));
        let bp_cap = parse_breakpoint_spec("pair if capture k=host").unwrap();
        assert_eq!(
            bp_cap.cond,
            BreakCond::Capture {
                name: "k".into(),
                value: "host".into()
            }
        );
        assert!(parse_breakpoint_spec("paren if bogus").is_err());

        // Interactive session exercising `h`, `bp <cond>`, `bp list`, `rg`, `l`,
        // `g`, `rf`, `w`, `bb`, `bg`, `bp rm #1`, `bp rm`, `until`, and `c`.
        let mut reader = io::Cursor::new(
            b"h\nbp paren if fail\nbp list\nrg\nl\ng\nrf\nw\nbb\nbg\nbp rm #1\nbp rm\nc\n",
        );
        let mut out = Vec::new();
        run_debugger_loop_with_options(
            bad_input,
            &events,
            matched,
            parse_err.as_ref(),
            DebuggerConfig::default(),
            &mut reader,
            &mut out,
        )
        .unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(rendered.contains("Grammar::Debugger style"));
        assert!(rendered.contains("breakpoint set: `paren if fail`"));
        assert!(rendered.contains("#1 paren if fail"));
        assert!(rendered.contains("GOAL paren (open '(' expecting ')')"));
        assert!(rendered.contains("Input Context around byte"));
        assert!(rendered.contains("Goal-Matching Events (`~`):"));
        assert!(rendered.contains("GOAL FAIL paren (missing closing ')'"));
        assert!(rendered.contains("[committed]"));
        assert!(rendered.contains("Expected closing ')' (to match '(' at line 2:1)"));
        assert!(rendered.contains("break-on-backtrack enabled"));
        assert!(rendered.contains("break-on-goal enabled"));
        assert!(rendered.contains("breakpoint removed: `paren if fail`"));
    }

    #[test]
    fn wave6_r1_audit_regressions_prev_goto_ignore_bidi_and_tab_column() {
        // M3: `p`/`prev` must step backward past ignored rules and `goto N` must land on step N.
        let events = vec![
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "top".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "ws".into(),
                depth: 1,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "ws".into(),
                depth: 1,
                offset: 0,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "item".into(),
                depth: 1,
                offset: 1,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
            },
        ];
        let mut cfg = DebuggerConfig::default();
        cfg.ignored.insert("ws".to_string());
        // Step 1 (`top`), `s` jumps over ignored `ws` (steps 2 & 3) to step 4 (`item`),
        // `p` jumps backward past ignored `ws` back to step 1 (`top`),
        // `goto 2` forces landing directly on ignored step 2 (`ws`).
        let mut reader = io::Cursor::new(b"s\np\ngoto 2\nq\n");
        let mut out = Vec::new();
        run_debugger_loop_with_options(" x", &events, true, None, cfg, &mut reader, &mut out)
            .unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(rendered.contains("[4/4]"), "must reach step 4: {}", rendered);
        assert!(
            rendered.matches("[1/4]").count() == 2,
            "`p` must return to step 1 past ignored ws: {}",
            rendered
        );
        assert!(
            rendered.contains("[2/4]"),
            "`goto 2` must land directly on ignored step 2: {}",
            rendered
        );

        // M2: BiDi overrides and ANSI ESC are escaped in `sanitize_terminal_text` and ignored/error echo.
        let dirty = "a\x1b[31m\u{202E}b";
        let clean = sanitize_terminal_text(dirty);
        assert!(!clean.contains('\x1b'));
        assert!(!clean.contains('\u{202E}'));
        assert!(clean.contains("\\x1B"));
        assert!(clean.contains("\\u{202E}"));

        // L3: `render_multiline_context` reports raw source column (C3) on tabbed line while placing caret accurately.
        let tab_ev = TraceEvent {
            kind: TraceEventKind::Enter,
            rule: "tok".into(),
            depth: 1,
            offset: 2,
            end: 2,
            detail: String::new(),
            captures: BTreeMap::new(),
        };
        let ctx = render_multiline_context("\tfoo", &tab_ev);
        assert!(
            ctx.contains("(L1:C3)"),
            "expected raw source column C3 on tabbed line, got:\n{}",
            ctx
        );
        assert!(ctx.contains("\\tfoo"), "expected sanitized tab, got:\n{}", ctx);
    }

    #[test]
    fn wave12a_breakpoint_matches_synthetic_events_by_enclosing_stack_owner() {
        let input = "0123456789abc";
        let line_starts = compute_line_starts(input);

        let bp_always = parse_breakpoint_spec("expr").unwrap();
        let bp_off = parse_breakpoint_spec("expr @ 10").unwrap();
        let bp_fail = parse_breakpoint_spec("expr if fail").unwrap();

        for (kind, synth_rule) in [
            (TraceEventKind::Ltm, "<ltm>"),
            (TraceEventKind::Backtrack, "<quant>"),
            (TraceEventKind::Conj, "<conj>"),
            (TraceEventKind::Cut, "<cut>"),
        ] {
            let ev_at_10 = TraceEvent {
                kind,
                rule: synth_rule.into(),
                depth: 2,
                offset: 10,
                end: 11,
                detail: "synthetic".into(),
                captures: BTreeMap::new(),
            };
            // Matches when enclosed by `expr`.
            assert!(
                bp_always.matches(input, &line_starts, &ev_at_10, Some("expr")),
                "b expr must hit synthetic {} inside expr",
                synth_rule
            );
            assert!(
                bp_off.matches(input, &line_starts, &ev_at_10, Some("expr")),
                "b expr @ 10 must hit synthetic {} at offset 10 inside expr",
                synth_rule
            );
            // Must NOT match inside a different rule or with no owner.
            assert!(
                !bp_always.matches(input, &line_starts, &ev_at_10, Some("other")),
                "b expr must not hit synthetic {} inside other",
                synth_rule
            );
            assert!(
                !bp_off.matches(input, &line_starts, &ev_at_10, Some("other")),
                "b expr @ 10 must not hit synthetic {} inside other",
                synth_rule
            );
            assert!(
                !bp_always.matches(input, &line_starts, &ev_at_10, None),
                "b expr must not hit synthetic {} with no stack owner",
                synth_rule
            );
            // `if fail` does not trigger on non-fail synthetic events.
            assert!(
                !bp_fail.matches(input, &line_starts, &ev_at_10, Some("expr")),
                "b expr if fail must not fire on synthetic {}",
                synth_rule
            );

            // Offset condition still respected on synthetic events.
            let ev_at_4 = TraceEvent {
                offset: 4,
                end: 5,
                ..ev_at_10
            };
            assert!(
                !bp_off.matches(input, &line_starts, &ev_at_4, Some("expr")),
                "b expr @ 10 must not hit synthetic {} at offset 4",
                synth_rule
            );
        }

        // End-to-end trace loop: `b expr` stops on synthetic `<ltm>` / `<conj>` / `<cut>`
        // inside `expr` while skipping synthetic events inside `other`.
        let src = r#"
grammar G do
    rule top { <other> <expr> }
    rule other { [ <ident> & 'ab' ] :: }
    rule expr { [ <ident> & 'let' ] :: [ 'x' | 'xy' ] }
end
G
"#;
        let text = "ab let xy";
        let (matched, events) = run_trace(src, "top", text);
        assert!(matched);
        let stacks = compute_event_stacks(&events);
        assert!(
            events.iter().enumerate().any(|(i, ev)| {
                is_synthetic_event_rule(&ev.rule)
                    && stacks[i].last().map(String::as_str) == Some("expr")
            }),
            "expected synthetic events inside `expr`"
        );
        assert!(
            events.iter().enumerate().any(|(i, ev)| {
                is_synthetic_event_rule(&ev.rule)
                    && stacks[i].last().map(String::as_str) == Some("other")
            }),
            "expected synthetic events inside `other`"
        );

        let mut cfg = DebuggerConfig::default();
        cfg.breakpoints.push(parse_breakpoint_spec("expr").unwrap());
        let mut reader = io::Cursor::new(b"c\nc\nc\nc\nc\nc\nc\nc\n");
        let mut out = Vec::new();
        run_debugger_loop_with_options(text, &events, matched, None, cfg, &mut reader, &mut out)
            .unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(
            rendered.contains("CONJ <conj>") || rendered.contains("CUT <cut>") || rendered.contains("LTM <ltm>"),
            "b expr must stop on synthetic events inside expr, got:\n{}",
            rendered
        );
        // None of the stopped frames should have `stack:    top > other` on a synthetic event.
        for block in rendered.split('[').skip(1) {
            if block.contains("LTM <ltm>")
                || block.contains("CUT <cut>")
                || block.contains("CONJ <conj>")
                || block.contains("BACKTRACK <quant>")
            {
                assert!(
                    !block.contains("top > other\n"),
                    "b expr must not break on synthetic events inside `other`, got:\n{}",
                    block
                );
            }
        }
    }

    #[test]
    fn wave12a_line_starts_binary_search_parity_and_multiline_breakpoints() {
        let linear_line = |s: &str, off: usize| -> usize {
            let safe = clamp_char_boundary(s, off);
            s[..safe].bytes().filter(|&b| b == b'\n').count() + 1
        };

        let samples = [
            "",
            "single",
            "\n",
            "\n\n",
            "a\nb\nc",
            "a\nb\n",
            "a\r\nb\r\nc",
            "a\r\nb\r\n",
            "é\nλ\r\n🦀end",
        ];
        for s in samples {
            let starts = compute_line_starts(s);
            for off in 0..=s.len() + 3 {
                assert_eq!(
                    line_number_at(s, &starts, off),
                    linear_line(s, off),
                    "line mismatch on {:?} at offset {}",
                    s,
                    off
                );
            }
        }

        // Verify explicit coordinates on CRLF and multi-byte UTF-8 input.
        let crlf = "first\r\nsecond\r\nthird";
        let crlf_starts = compute_line_starts(crlf);
        assert_eq!(crlf_starts, vec![0, 7, 15]);
        assert_eq!(line_number_at(crlf, &crlf_starts, 0), 1);
        assert_eq!(line_number_at(crlf, &crlf_starts, 5), 1); // `\r`
        assert_eq!(line_number_at(crlf, &crlf_starts, 6), 1); // `\n`
        assert_eq!(line_number_at(crlf, &crlf_starts, 7), 2); // `s`
        assert_eq!(line_number_at(crlf, &crlf_starts, 15), 3); // `t`
        assert_eq!(line_number_at(crlf, &crlf_starts, crlf.len()), 3); // EOF

        // Multi-line breakpoint trigger (`b item if line == 3`) in debugger loop.
        let src = r#"
grammar Lines do
    rule top { <item>+ }
    rule item { <ident> }
end
Lines
"#;
        let text = "alpha\nbeta\r\ngamma\ndelta";
        let (matched, events) = run_trace(src, "top", text);
        assert!(matched);
        let mut cfg = DebuggerConfig::default();
        cfg.breakpoints
            .push(parse_breakpoint_spec("item if line == 3").unwrap());
        let mut reader = io::Cursor::new(b"c\nq\n");
        let mut out = Vec::new();
        run_debugger_loop_with_options(text, &events, matched, None, cfg, &mut reader, &mut out)
            .unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(
            rendered.contains("(L3:C1)"),
            "expected breakpoint to land on line 3 col 1 (`gamma`), got:\n{}",
            rendered
        );
        assert!(
            !rendered.contains("(L2:C1)"),
            "must skip line 2 (`beta`) when breaking on line == 3, got:\n{}",
            rendered
        );
    }

    #[cfg(unix)]
    #[test]
    fn wave12a_load_debug_grammar_module_rejects_symlink_sibling() {
        use std::os::unix::fs::symlink;

        let dir = std::env::temp_dir().join(format!(
            "kk_dbg_symlink_sib_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let real_tok = dir.join("real_tokens.kk");
        fs::write(&real_tok, "@pub { T }\ngrammar T do\n    token a { 'a' }\nend\n").unwrap();
        symlink(&real_tok, dir.join("tokens.kk")).unwrap();

        let main_kk = dir.join("main.kk");
        fs::write(
            &main_kk,
            "use tokens.{ T }\ngrammar G do\n    ..T\n    rule top { <a> }\nend\n",
        )
        .unwrap();

        let err = load_debug_grammar_module(&main_kk, "G")
            .expect_err("symlinked sibling module must be rejected");
        assert!(
            err.contains("Security error") && err.contains("symlink"),
            "unexpected error: {}",
            err
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn wave12a_load_subdir_children_skips_ignored_result_symlink() {
        use std::os::unix::fs::symlink;

        let base = std::env::temp_dir().join(format!(
            "kk_dbg_result_symlink_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        let pkg_dir = base.join("pkg");
        let nix_store_dir = base.join("nix_out");
        fs::create_dir_all(&pkg_dir).unwrap();
        fs::create_dir_all(&nix_store_dir).unwrap();

        // Ignored symlinks (`result`, `target`, `.git`) inside a module subdir
        // must be skipped cleanly before symlink inspection.
        symlink(&nix_store_dir, pkg_dir.join("result")).unwrap();
        symlink(&nix_store_dir, pkg_dir.join("target")).unwrap();
        symlink(&nix_store_dir, pkg_dir.join(".git")).unwrap();

        fs::write(
            pkg_dir.join("mod.kk"),
            "@pub { G }\nuse child.{ T }\ngrammar G do\n    ..T\n    rule top { <a> }\nend\n",
        )
        .unwrap();
        fs::write(
            pkg_dir.join("child.kk"),
            "@pub { T }\ngrammar T do\n    token a { 'a' }\nend\n",
        )
        .unwrap();

        let main_kk = base.join("main.kk");
        fs::write(&main_kk, "use pkg.{ G }\n").unwrap();

        let loaded = load_debug_grammar_module(&main_kk, "G")
            .expect("Nix `./result`, `target`, and `.git` symlinks must be ignored");
        assert_eq!(loaded.children().len(), 1);
        assert_eq!(loaded.children()[0].name().as_deref(), Some("pkg"));
        assert_eq!(loaded.children()[0].children().len(), 1);
        assert_eq!(
            loaded.children()[0].children()[0].name().as_deref(),
            Some("child")
        );

        // A symlinked `.kk` file named `result.kk` is still rejected.
        let real_extra = base.join("real_extra.kk");
        fs::write(&real_extra, "x = 1\n").unwrap();
        symlink(&real_extra, pkg_dir.join("result.kk")).unwrap();
        let err_kk = load_debug_grammar_module(&main_kk, "G")
            .expect_err("symlinked `result.kk` must still be rejected");
        assert!(
            err_kk.contains("Security error") && err_kk.contains("symlink"),
            "unexpected error: {}",
            err_kk
        );
        fs::remove_file(pkg_dir.join("result.kk")).unwrap();

        // A non-ignored symlinked subdir inside `pkg/` is still rejected.
        symlink(&nix_store_dir, pkg_dir.join("evil_sub")).unwrap();
        let err_sub = load_debug_grammar_module(&main_kk, "G")
            .expect_err("non-ignored symlinked subdir must still be rejected");
        assert!(
            err_sub.contains("Security error") && err_sub.contains("symlink"),
            "unexpected error: {}",
            err_sub
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn wave12a_load_subdir_children_caps_directory_entries() {
        let base = std::env::temp_dir().join(format!(
            "kk_dbg_entry_cap_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        for idx in 0..8 {
            fs::write(base.join(format!("noise_{}.txt", idx)), "ignored").unwrap();
        }
        let mut budget = ModuleLoadBudget {
            files_loaded: 0,
            bytes_remaining: MAX_DEBUG_GRAMMAR_BYTES as usize,
        };
        let err = load_subdir_children_with_entry_cap(&base, false, 1, &mut budget, 4)
            .expect_err("directory exceeding max entry cap must fail closed");
        assert!(
            err.contains("exceeded maximum directory entry limit"),
            "unexpected error: {}",
            err
        );

        let _ = fs::remove_dir_all(&base);
    }
}
