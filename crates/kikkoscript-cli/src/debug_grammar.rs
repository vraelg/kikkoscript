//! Interactive `@jnthn`-style TUI Grammar Debugger (`kk debug-grammar` 2.0).
//!
//! Renders every `grammar-trace` event step-by-step directly in the terminal
//! using Jonathan Worthington's dual-color cursor visualization plus live
//! rule call-stack breadcrumbs, active `$<name>` captures, Raku S05 LTM (`|`),
//! conjunction (`&`/`&&`), goal-matching (`~`), and cut (`::`/`:::`) provenance
//! stacks, deepest-offset and `FAILGOAL` failure diagnosis, conditional
//! breakpoints, metric watchpoints, LTM-DFA inspection/telemetry/verification/
//! benchmarking, folded flamegraphs, byte heatmaps, bytecode disassembly,
//! highlight scanning, and rule-attributed step/alloc/backtrack profiling:
//! - **Green**: successfully matched input prefix (`input[..offset]`)
//! - **Yellow**: active rule cursor / matched token span (`input[offset..end]`)
//! - **Cyan**: Raku S05 LTM (`|`) or conjunction (`&`/`&&`) event
//! - **Magenta**: Raku S05 goal-matching (`~`) open/close or cut (`::`/`:::`) event
//! - **Red**: failed rule, missing `~` closing goal, or backtrack marker
//! - Stepping & run-until: `Enter`/`s` (step), `n` (next), `u` (up/out),
//!   `p`/`back` (step back), `goto N`, `f <off>`, `rf` (run to fail),
//!   `rb` (run to backtrack), `rg` (run to goal), `until <rule>`, `c`, `q`.
//! - Breakpoints, watchpoints & filters: `b`/`bp <rule> [if <cond> | @ <off>]`,
//!   `bp list`, `bp rm [<rule|#N>]`, `d <rule|#N>`, `watch <metric> [>= N]`,
//!   `watch list`, `watch rm <id>`, `ignore`/`unignore <rule>`,
//!   `break-fail`/`bf`, `break-backtrack`/`bb`, `break-goal`/`bg`.
//! - Inspection & DFA tools: `i` (info), `l` (multiline context), `g` (goals),
//!   `t` (tree/trace), `w` (why / failure diagnosis), `r`/`profile [--sort KEY]`,
//!   `heatmap`, `dfa [rule]`, `why-fallback`, `diff-dfa`, `bench [N]`,
//!   `disasm [rule]`, `h` (help).

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as FmtWrite,
    fs,
    io::{self, BufRead, Read, Write},
    path::{Path, PathBuf},
    sync::Arc,
    time::{Duration, Instant},
};

use kikkoscript::{
    common::regex::{
        flatten_non_overlapping, CompiledGrammar, DfaBranchInspection, DfaFallbackReason,
        DfaSiteInspection, DfaTelemetry, FirstSet, FlatScanResult, GrammarOptions, ParseError,
        RegexProgram, RuleId, SliceContext, SpanNode, DEFAULT_MAX_RULE_DEPTH,
    },
    extract_referenced_modules,
    json::escape_string as json_escape,
    Data, Host, Module, Source, TraceEvent, TraceEventKind,
};

use crate::{
    cli::{DebugGrammarOpts, ProfileSort},
    deps::ResolveOptions,
    doc::load_workspace_member_candidates,
    manifest::WorkspaceContext,
    status,
};

/// Aggregated per-rule profile statistics with step/allocation deltas plus LTM,
/// backtrack, conjunction, goal-matching, and cut attribution charged to the
/// enclosing grammar rule on the call stack.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RuleStats {
    pub enters: usize,
    pub matches: usize,
    pub fails: usize,
    pub backtracks: usize,
    pub steps_excl: usize,
    pub steps_incl: usize,
    pub alloc_delta: usize,
    pub alloc_peak: usize,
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

/// Returns the 1-indexed `(line, col)` coordinates for `offset` in
/// `O(log lines + col)` time using the precomputed `line_starts` table from
/// [`compute_line_starts`].
pub fn offset_to_line_col(input: &str, line_starts: &[usize], offset: usize) -> (usize, usize) {
    let safe_off = clamp_char_boundary(input, offset);
    let line_no = line_starts.partition_point(|&start| start <= safe_off).max(1);
    let line_start = line_starts
        .get(line_no - 1)
        .copied()
        .unwrap_or(0)
        .min(safe_off);
    let safe_line_start = clamp_char_boundary(input, line_start);
    let col_no = input[safe_line_start..safe_off].chars().count() + 1;
    (line_no, col_no)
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

/// Monotonic runtime metric monitored by an interactive [`Watchpoint`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WatchMetric {
    FurthestPos,
    AllocUsed,
    StepsUsed,
    Backtracks { rule: Option<String> },
}

impl WatchMetric {
    pub fn describe(&self) -> String {
        match self {
            WatchMetric::FurthestPos => "furthest_pos".to_string(),
            WatchMetric::AllocUsed => "alloc_used".to_string(),
            WatchMetric::StepsUsed => "steps_used".to_string(),
            WatchMetric::Backtracks { rule: None } => "backtracks".to_string(),
            WatchMetric::Backtracks { rule: Some(r) } => {
                format!("backtracks {}", sanitize_terminal_text(r))
            }
        }
    }
}

/// Interactive watchpoint firing when a monotonic trace metric increases
/// (when `threshold` is `None`) or crosses a numeric threshold (`>= N`, etc.).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Watchpoint {
    pub id: usize,
    pub metric: WatchMetric,
    pub threshold: Option<(BreakCmp, usize)>,
}

impl Watchpoint {
    pub fn describe(&self) -> String {
        match self.threshold {
            Some((cmp, n)) => format!("{} {} {}", self.metric.describe(), cmp.as_str(), n),
            None => self.metric.describe(),
        }
    }
}

/// Precomputed cumulative trace metrics enabling O(1) / O(log B) watchpoint
/// evaluation across forward stepping and backward time-travel.
#[derive(Debug, Clone)]
pub struct TraceMetrics {
    furthest_pos: Vec<usize>,
    total_backtracks: Vec<usize>,
    rule_bt_indices: BTreeMap<String, Vec<usize>>,
}

impl TraceMetrics {
    pub fn build(events: &[TraceEvent], stacks: &[Arc<Vec<String>>]) -> Self {
        let mut furthest_pos = Vec::with_capacity(events.len());
        let mut total_backtracks = Vec::with_capacity(events.len());
        let mut rule_bt_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut max_pos = 0usize;
        let mut bt_count = 0usize;
        for (idx, ev) in events.iter().enumerate() {
            let reach = ev.end.max(ev.offset);
            if reach > max_pos {
                max_pos = reach;
            }
            furthest_pos.push(max_pos);
            if ev.kind == TraceEventKind::Backtrack {
                bt_count = bt_count.saturating_add(1);
                let owner = stacks
                    .get(idx)
                    .and_then(|s| s.last())
                    .cloned()
                    .unwrap_or_else(|| ev.rule.clone());
                rule_bt_indices.entry(owner).or_default().push(idx);
            }
            total_backtracks.push(bt_count);
        }
        TraceMetrics {
            furthest_pos,
            total_backtracks,
            rule_bt_indices,
        }
    }

    pub fn furthest_pos_at(&self, idx: usize) -> usize {
        self.furthest_pos.get(idx).copied().unwrap_or(0)
    }

    pub fn value_at(&self, metric: &WatchMetric, events: &[TraceEvent], idx: usize) -> usize {
        match metric {
            WatchMetric::FurthestPos => self.furthest_pos.get(idx).copied().unwrap_or(0),
            WatchMetric::AllocUsed => events.get(idx).map_or(0, |e| e.alloc_bytes),
            WatchMetric::StepsUsed => events.get(idx).map_or(0, |e| e.steps_used),
            WatchMetric::Backtracks { rule: None } => {
                self.total_backtracks.get(idx).copied().unwrap_or(0)
            }
            WatchMetric::Backtracks { rule: Some(r) } => self
                .rule_bt_indices
                .get(r)
                .map_or(0, |indices| indices.partition_point(|&i| i <= idx)),
        }
    }
}

/// Evaluates all active watchpoints at trace index `idx`, returning
/// `(watch_id, description, prev_value, cur_value)` for every triggered watchpoint.
pub fn check_watchpoints(
    watchpoints: &[Watchpoint],
    metrics: &TraceMetrics,
    events: &[TraceEvent],
    idx: usize,
) -> Vec<(usize, String, usize, usize)> {
    let mut hits = Vec::new();
    for wp in watchpoints {
        let prev = if idx == 0 {
            0
        } else {
            metrics.value_at(&wp.metric, events, idx - 1)
        };
        let cur = metrics.value_at(&wp.metric, events, idx);
        let triggered = match wp.threshold {
            None => cur > prev,
            Some((cmp, target)) => match cmp {
                BreakCmp::Ge | BreakCmp::Gt | BreakCmp::Eq => {
                    if idx == 0 {
                        cur > 0 && cmp.eval(cur, target)
                    } else {
                        cur != prev && !cmp.eval(prev, target) && cmp.eval(cur, target)
                    }
                }
                BreakCmp::Le | BreakCmp::Lt => cur != prev && cmp.eval(cur, target),
            },
        };
        if triggered {
            hits.push((wp.id, wp.describe(), prev, cur));
        }
    }
    hits
}

/// Parses a watchpoint specification such as:
/// - `furthest_pos` / `furthest_pos >= 12`
/// - `alloc_used` / `alloc_used >= 4096`
/// - `steps_used` / `steps_used >= 500`
/// - `backtracks` / `backtracks >= 3` / `backtracks expr` / `backtracks expr >= 3`
pub fn parse_watchpoint_spec(id: usize, spec: &str) -> Result<Watchpoint, String> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return Err(
            "Watchpoint specification cannot be empty (expected `furthest_pos`, `alloc_used`, `steps_used`, or `backtracks [rule]`)"
                .to_string(),
        );
    }

    fn starts_with_cmp_after_sym(s: &str) -> bool {
        if let Some(rest) = s
            .strip_prefix(">=")
            .or_else(|| s.strip_prefix("<="))
            .or_else(|| s.strip_prefix("=="))
            .or_else(|| s.strip_prefix("!="))
        {
            return !rest.contains('>');
        }
        if let Some(rest) = s
            .strip_prefix('>')
            .or_else(|| s.strip_prefix('<'))
            .or_else(|| s.strip_prefix('='))
        {
            let trimmed = rest.trim_start();
            return !trimmed.is_empty() && trimmed.bytes().all(|b| b.is_ascii_digit());
        }
        false
    }

    fn split_metric_head(input: &str) -> (&str, &str) {
        let mut iter = input.char_indices().peekable();
        while let Some((i, ch)) = iter.next() {
            if ch == ':' && input[i..].starts_with(":sym<") {
                let body_start = i + ":sym<".len();
                let mut closed_end = None;
                for (j, sc) in input[body_start..].char_indices() {
                    let abs_j = body_start + j;
                    if sc == '>' && abs_j > body_start {
                        let after = &input[abs_j + 1..];
                        if after.is_empty()
                            || after.starts_with(char::is_whitespace)
                            || starts_with_cmp_after_sym(after)
                        {
                            closed_end = Some(abs_j + 1);
                            break;
                        }
                    }
                }
                if let Some(end_idx) = closed_end {
                    while let Some(&(next_i, _)) = iter.peek() {
                        if next_i < end_idx {
                            iter.next();
                        } else {
                            break;
                        }
                    }
                    continue;
                }
            }
            if ch.is_whitespace() || matches!(ch, '>' | '<' | '=') {
                return (&input[..i], input[i..].trim());
            }
        }
        (input, "")
    }

    let (head, rest) = split_metric_head(trimmed);
    let (metric, cmp_tail) = match head {
        "furthest_pos" | "furthest-pos" => (WatchMetric::FurthestPos, rest),
        "alloc_used" | "alloc-used" => (WatchMetric::AllocUsed, rest),
        "steps_used" | "steps-used" => (WatchMetric::StepsUsed, rest),
        "backtracks" | "backtrack" => {
            if rest.is_empty()
                || rest.starts_with('>')
                || rest.starts_with('<')
                || rest.starts_with('=')
            {
                (WatchMetric::Backtracks { rule: None }, rest)
            } else {
                let (rule_tok, after_rule) = split_metric_head(rest);
                if rule_tok.is_empty() {
                    (WatchMetric::Backtracks { rule: None }, after_rule)
                } else {
                    (
                        WatchMetric::Backtracks {
                            rule: Some(rule_tok.to_string()),
                        },
                        after_rule,
                    )
                }
            }
        }
        other => {
            return Err(format!(
                "Unknown watchpoint metric `{}` (expected `furthest_pos`, `alloc_used`, `steps_used`, or `backtracks [rule]`)",
                other
            ));
        }
    };

    let threshold = if cmp_tail.is_empty() {
        None
    } else {
        Some(parse_cmp_usize(cmp_tail, head)?)
    };

    Ok(Watchpoint {
        id,
        metric,
        threshold,
    })
}

/// Active open Raku S05 `~` goal-matching frame on the provenance stack.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActiveGoal {
    pub label: String,
    pub open_offset: usize,
    pub rule: String,
    pub depth: usize,
}

/// Cut barrier category recorded on the provenance stack (`::` vs `:::`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CutKind {
    CutAlt,
    CutRule,
}

impl CutKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            CutKind::CutAlt => "CutAlt (::)",
            CutKind::CutRule => "CutRule (:::)",
        }
    }
}

/// Active cut barrier provenance frame (`::` / `:::`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActiveCut {
    pub kind: CutKind,
    pub offset: usize,
    pub rule: String,
    pub depth: usize,
}

/// Immutable O(1)-shared snapshot of active open `Goal` and `Cut` provenance
/// stacks at a single trace index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventProvenance {
    goals: Arc<Vec<ActiveGoal>>,
    cuts: Arc<Vec<ActiveCut>>,
}

impl Default for EventProvenance {
    fn default() -> Self {
        Self {
            goals: Arc::new(Vec::new()),
            cuts: Arc::new(Vec::new()),
        }
    }
}

impl EventProvenance {
    pub fn goals(&self) -> &[ActiveGoal] {
        self.goals.as_slice()
    }

    pub fn cuts(&self) -> &[ActiveCut] {
        self.cuts.as_slice()
    }
}

fn parse_goal_open_label(detail: &str) -> String {
    if let Some(rest) = detail.strip_prefix("open ") {
        if let Some((open_desc, goal_desc)) = rest.split_once(" expecting ") {
            return format!("{} ~ {}", open_desc.trim(), goal_desc.trim());
        }
        return rest.trim().to_string();
    }
    detail.trim().to_string()
}

/// Hard cap on retained active open `Goal` provenance frames per snapshot.
pub const MAX_ACTIVE_GOALS: usize = 128;

/// Hard cap on retained active `Cut` provenance frames per snapshot.
pub const MAX_ACTIVE_CUTS: usize = 128;

/// Precomputes the live active `Goal` (`~`) and `Cut` (`::`/`:::`) provenance
/// stacks at every trace event in a single O(N) pass with `Arc` structural
/// sharing across unchanged snapshots and bounded per-snapshot depth.
pub fn compute_event_provenance(
    events: &[TraceEvent],
    stacks: &[Arc<Vec<String>>],
) -> Vec<EventProvenance> {
    let mut out = Vec::with_capacity(events.len());
    let mut goals: Vec<ActiveGoal> = Vec::new();
    let mut cuts: Vec<ActiveCut> = Vec::new();
    let empty_goals: Arc<Vec<ActiveGoal>> = Arc::new(Vec::new());
    let empty_cuts: Arc<Vec<ActiveCut>> = Arc::new(Vec::new());
    let mut cached_goals: Arc<Vec<ActiveGoal>> = Arc::clone(&empty_goals);
    let mut cached_cuts: Arc<Vec<ActiveCut>> = Arc::clone(&empty_cuts);
    let mut goals_dirty = false;
    let mut cuts_dirty = false;

    let snapshot = |goals: &Vec<ActiveGoal>,
                    cuts: &Vec<ActiveCut>,
                    cached_goals: &mut Arc<Vec<ActiveGoal>>,
                    cached_cuts: &mut Arc<Vec<ActiveCut>>,
                    goals_dirty: &mut bool,
                    cuts_dirty: &mut bool,
                    empty_goals: &Arc<Vec<ActiveGoal>>,
                    empty_cuts: &Arc<Vec<ActiveCut>>|
     -> EventProvenance {
        if *goals_dirty {
            if goals.is_empty() {
                *cached_goals = Arc::clone(empty_goals);
            } else if cached_goals.as_slice() != goals.as_slice() {
                *cached_goals = Arc::new(goals.clone());
            }
            *goals_dirty = false;
        }
        if *cuts_dirty {
            if cuts.is_empty() {
                *cached_cuts = Arc::clone(empty_cuts);
            } else if cached_cuts.as_slice() != cuts.as_slice() {
                *cached_cuts = Arc::new(cuts.clone());
            }
            *cuts_dirty = false;
        }
        EventProvenance {
            goals: Arc::clone(cached_goals),
            cuts: Arc::clone(cached_cuts),
        }
    };

    let pop_matching_goal = |goals: &mut Vec<ActiveGoal>, depth: usize, rule: &str| -> bool {
        if let Some(pos) = goals
            .iter()
            .rposition(|g| g.depth == depth && g.rule == rule)
        {
            goals.remove(pos);
            true
        } else if let Some(pos) = goals.iter().rposition(|g| g.depth >= depth) {
            goals.remove(pos);
            true
        } else {
            false
        }
    };

    for (idx, ev) in events.iter().enumerate() {
        match ev.kind {
            TraceEventKind::Enter => {
                let before_g = goals.len();
                goals.retain(|g| g.depth < ev.depth);
                if goals.len() != before_g {
                    goals_dirty = true;
                }
                let before_c = cuts.len();
                cuts.retain(|c| c.depth < ev.depth);
                if cuts.len() != before_c {
                    cuts_dirty = true;
                }
                out.push(snapshot(
                    &goals,
                    &cuts,
                    &mut cached_goals,
                    &mut cached_cuts,
                    &mut goals_dirty,
                    &mut cuts_dirty,
                    &empty_goals,
                    &empty_cuts,
                ));
            }
            TraceEventKind::Match | TraceEventKind::Fail => {
                let before_g = goals.len();
                goals.retain(|g| g.depth <= ev.depth);
                if goals.len() != before_g {
                    goals_dirty = true;
                }
                let before_c = cuts.len();
                cuts.retain(|c| c.depth <= ev.depth);
                if cuts.len() != before_c {
                    cuts_dirty = true;
                }
                out.push(snapshot(
                    &goals,
                    &cuts,
                    &mut cached_goals,
                    &mut cached_cuts,
                    &mut goals_dirty,
                    &mut cuts_dirty,
                    &empty_goals,
                    &empty_cuts,
                ));
                let after_g = goals.len();
                goals.retain(|g| g.depth < ev.depth);
                if goals.len() != after_g {
                    goals_dirty = true;
                }
                let after_c = cuts.len();
                cuts.retain(|c| c.depth < ev.depth);
                if cuts.len() != after_c {
                    cuts_dirty = true;
                }
            }
            TraceEventKind::Goal => {
                if ev.detail.starts_with("open ") {
                    if goals.len() >= MAX_ACTIVE_GOALS {
                        let drop_count = goals.len() - MAX_ACTIVE_GOALS + 1;
                        goals.drain(..drop_count);
                    }
                    goals.push(ActiveGoal {
                        label: parse_goal_open_label(&ev.detail),
                        open_offset: ev.offset,
                        rule: ev.rule.clone(),
                        depth: ev.depth,
                    });
                    goals_dirty = true;
                    out.push(snapshot(
                        &goals,
                        &cuts,
                        &mut cached_goals,
                        &mut cached_cuts,
                        &mut goals_dirty,
                        &mut cuts_dirty,
                        &empty_goals,
                        &empty_cuts,
                    ));
                } else if ev.detail.starts_with("matched ") {
                    if pop_matching_goal(&mut goals, ev.depth, &ev.rule) {
                        goals_dirty = true;
                    }
                    out.push(snapshot(
                        &goals,
                        &cuts,
                        &mut cached_goals,
                        &mut cached_cuts,
                        &mut goals_dirty,
                        &mut cuts_dirty,
                        &empty_goals,
                        &empty_cuts,
                    ));
                } else if ev.detail.starts_with("missing ") {
                    out.push(snapshot(
                        &goals,
                        &cuts,
                        &mut cached_goals,
                        &mut cached_cuts,
                        &mut goals_dirty,
                        &mut cuts_dirty,
                        &empty_goals,
                        &empty_cuts,
                    ));
                    if pop_matching_goal(&mut goals, ev.depth, &ev.rule) {
                        goals_dirty = true;
                    }
                } else {
                    out.push(snapshot(
                        &goals,
                        &cuts,
                        &mut cached_goals,
                        &mut cached_cuts,
                        &mut goals_dirty,
                        &mut cuts_dirty,
                        &empty_goals,
                        &empty_cuts,
                    ));
                }
            }
            TraceEventKind::Cut => {
                let kind = if ev.detail.contains(":::") || ev.detail.contains("rule") {
                    CutKind::CutRule
                } else {
                    CutKind::CutAlt
                };
                let owner = stacks
                    .get(idx)
                    .and_then(|s| s.last())
                    .cloned()
                    .unwrap_or_else(|| ev.rule.clone());
                if let Some(existing) = cuts
                    .iter_mut()
                    .rev()
                    .find(|c| c.depth == ev.depth && c.kind == kind)
                {
                    if existing.offset != ev.offset || existing.rule != owner {
                        existing.offset = ev.offset;
                        existing.rule = owner;
                        cuts_dirty = true;
                    }
                } else {
                    if cuts.len() >= MAX_ACTIVE_CUTS {
                        let drop_count = cuts.len() - MAX_ACTIVE_CUTS + 1;
                        cuts.drain(..drop_count);
                    }
                    cuts.push(ActiveCut {
                        kind,
                        offset: ev.offset,
                        rule: owner,
                        depth: ev.depth,
                    });
                    cuts_dirty = true;
                }
                out.push(snapshot(
                    &goals,
                    &cuts,
                    &mut cached_goals,
                    &mut cached_cuts,
                    &mut goals_dirty,
                    &mut cuts_dirty,
                    &empty_goals,
                    &empty_cuts,
                ));
            }
            _ => {
                out.push(snapshot(
                    &goals,
                    &cuts,
                    &mut cached_goals,
                    &mut cached_cuts,
                    &mut goals_dirty,
                    &mut cuts_dirty,
                    &empty_goals,
                    &empty_cuts,
                ));
            }
        }
    }
    out
}

/// Initial interactive debugger settings (populated from CLI flags).
#[derive(Debug, Clone, Default)]
pub struct DebuggerConfig {
    pub breakpoints: Vec<Breakpoint>,
    pub watchpoints: Vec<Watchpoint>,
    pub ignored: BTreeSet<String>,
    pub break_on_fail: bool,
    pub break_on_backtrack: bool,
    pub break_on_goal: bool,
    pub profile_sort: ProfileSort,
}

fn unquote_bp_arg(raw: &str) -> &str {
    let t = raw.trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')))
    {
        &t[1..t.len() - 1]
    } else {
        t
    }
}

/// Lightweight, allocation-free error kind returned while probing breakpoint
/// suffix boundaries; formatted into a `String` at most once after all
/// candidate boundaries fail.
enum BpSuffixErr<'a> {
    InvalidSpec,
    UnknownCond(&'a str),
    MissingCmpOp(&'a str),
    InvalidInt(&'a str, &'a str),
    EmptyPrefix,
    CaptureMissingEq,
    CaptureMissingName,
    InvalidOffset(&'a str, &'static str),
}

impl BpSuffixErr<'_> {
    fn format(self, trimmed: &str) -> String {
        match self {
            Self::InvalidSpec => format!(
                "Invalid breakpoint spec `{}` (use `<rule>`, `<rule> @ <off>`, or `<rule> if <cond>`)",
                trimmed
            ),
            Self::UnknownCond(cond_str) => format!(
                "Unknown breakpoint condition `{}` (expected `fail`, `match`, `offset`, `depth`, `line`, `prefix`, or `capture`)",
                cond_str
            ),
            Self::MissingCmpOp(field) => format!(
                "Expected comparison operator (`==`, `>=`, `<=`, `>`, `<`) after `{}`",
                field
            ),
            Self::InvalidInt(raw, field) => {
                format!("Invalid integer `{}` in `{}` condition", raw, field)
            }
            Self::EmptyPrefix => "`prefix` condition requires a non-empty string".to_string(),
            Self::CaptureMissingEq => "`capture` condition expects `name=value`".to_string(),
            Self::CaptureMissingName => {
                "`capture` condition requires a capture name before `=`".to_string()
            }
            Self::InvalidOffset(raw, op) => format!("Invalid byte offset `{}` after `{}`", raw, op),
        }
    }
}

fn parse_cmp_usize_inner<'a>(
    rest: &'a str,
    field: &'a str,
) -> Result<(BreakCmp, usize), BpSuffixErr<'a>> {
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
        return Err(BpSuffixErr::MissingCmpOp(field));
    };
    let num_trim = num_str.trim();
    let val = num_trim
        .parse::<usize>()
        .map_err(|_| BpSuffixErr::InvalidInt(num_trim, field))?;
    Ok((cmp, val))
}

fn parse_cmp_usize(rest: &str, field: &str) -> Result<(BreakCmp, usize), String> {
    parse_cmp_usize_inner(rest, field).map_err(|e| e.format(""))
}

/// Parses the optional condition/offset suffix following a breakpoint rule name
/// without allocating on the error path.
fn parse_bp_suffix_inner(rest: &str) -> Result<BreakCond, BpSuffixErr<'_>> {
    if rest.is_empty() {
        return Ok(BreakCond::Always);
    }
    let rest_trim = rest.trim_start();
    if rest.starts_with(char::is_whitespace) {
        if let Some(rhs) = rest_trim.strip_prefix("if ") {
            let cond_str = rhs.trim();
            let cond = if cond_str == "fail" {
                BreakCond::OnFail
            } else if cond_str == "match" {
                BreakCond::OnMatch
            } else if let Some(after) = cond_str.strip_prefix("offset") {
                let (cmp, n) = parse_cmp_usize_inner(after, "offset")?;
                BreakCond::Offset(cmp, n)
            } else if let Some(after) = cond_str.strip_prefix("depth") {
                let (cmp, n) = parse_cmp_usize_inner(after, "depth")?;
                BreakCond::Depth(cmp, n)
            } else if let Some(after) = cond_str.strip_prefix("line") {
                let (cmp, n) = parse_cmp_usize_inner(after, "line")?;
                BreakCond::Line(cmp, n)
            } else if let Some(after) = cond_str.strip_prefix("prefix ") {
                let pfx = unquote_bp_arg(after);
                if pfx.is_empty() {
                    return Err(BpSuffixErr::EmptyPrefix);
                }
                BreakCond::Prefix(pfx.to_string())
            } else if let Some(after) = cond_str.strip_prefix("capture ") {
                let Some((k, v)) = after.split_once('=') else {
                    return Err(BpSuffixErr::CaptureMissingEq);
                };
                let name = k.trim();
                if name.is_empty() {
                    return Err(BpSuffixErr::CaptureMissingName);
                }
                BreakCond::Capture {
                    name: name.to_string(),
                    value: unquote_bp_arg(v).to_string(),
                }
            } else {
                return Err(BpSuffixErr::UnknownCond(cond_str));
            };
            return Ok(cond);
        }
    }
    if let Some(rhs) = rest_trim.strip_prefix("@=") {
        let raw = rhs.trim();
        let off = raw
            .parse::<usize>()
            .map_err(|_| BpSuffixErr::InvalidOffset(raw, "@="))?;
        return Ok(BreakCond::Offset(BreakCmp::Eq, off));
    }
    if let Some(rhs) = rest_trim.strip_prefix('@') {
        let raw = rhs.trim();
        let off = raw
            .parse::<usize>()
            .map_err(|_| BpSuffixErr::InvalidOffset(raw, "@"))?;
        return Ok(BreakCond::Offset(BreakCmp::Ge, off));
    }
    Err(BpSuffixErr::InvalidSpec)
}

/// Upper bound on candidate closing `>` positions tested inside a single
/// `:sym<...>` breakpoint rule name to guarantee linear-time rejection on
/// adversarial inputs with many `>` delimiters.
const MAX_SYM_GT_CANDIDATES: usize = 64;

/// Scans a leading grammar rule name (supporting Raku `rule:sym<...>` multi-rule
/// names whose `<...>` payload may contain `@`, `@=`, spaces, `>`, or ` if `) and
/// returns `(rule_name, parsed_cond)`.
fn scan_breakpoint_rule_name(trimmed: &str) -> Result<(&str, BreakCond), String> {
    let bytes = trimmed.as_bytes();
    let mut pos = 0usize;
    while pos < bytes.len() {
        if trimmed[pos..].starts_with(":sym<") {
            if pos == 0 {
                return Err(format!(
                    "Invalid breakpoint spec `{}` (expected rule name before `:sym<...>`)",
                    trimmed
                ));
            }
            let payload_start = pos + ":sym<".len();
            let mut search = payload_start;
            let mut seen_non_empty_gt = false;
            let mut seen_empty_sym = false;
            let mut checked_candidates = 0usize;
            let mut last_err: Option<BpSuffixErr<'_>> = None;
            while let Some(rel) = trimmed[search..].find('>') {
                let candidate_end = search + rel + 1;
                search = candidate_end;
                if candidate_end == payload_start + 1 {
                    seen_empty_sym = true;
                    continue;
                }
                seen_non_empty_gt = true;
                let tail = &trimmed[candidate_end..];
                if !(tail.is_empty()
                    || tail.starts_with(char::is_whitespace)
                    || tail.starts_with('@'))
                {
                    continue;
                }
                if checked_candidates >= MAX_SYM_GT_CANDIDATES {
                    break;
                }
                checked_candidates += 1;
                match parse_bp_suffix_inner(tail) {
                    Ok(cond) => return Ok((&trimmed[..candidate_end], cond)),
                    Err(e) => last_err = Some(e),
                }
            }
            if seen_non_empty_gt {
                return Err(last_err
                    .unwrap_or(BpSuffixErr::InvalidSpec)
                    .format(trimmed));
            }
            if seen_empty_sym {
                return Err(format!(
                    "Empty `:sym<>` in breakpoint rule name `{}`",
                    trimmed
                ));
            }
            return Err(format!(
                "Unclosed `:sym<...>` in breakpoint rule name `{}`",
                trimmed
            ));
        }
        let ch = trimmed[pos..].chars().next().unwrap();
        if ch.is_whitespace() || ch == '@' {
            break;
        }
        pos += ch.len_utf8();
    }
    let rule = &trimmed[..pos];
    let rest = &trimmed[pos..];
    if rule.is_empty() {
        return Err(format!(
            "Invalid breakpoint spec `{}` (expected rule name before condition)",
            trimmed
        ));
    }
    let cond = parse_bp_suffix_inner(rest).map_err(|e| e.format(trimmed))?;
    Ok((rule, cond))
}

/// Parses a breakpoint specification such as:
/// - `expr`
/// - `tok:sym<@>` / `tok:sym<@=>` / `tok:sym< if >` / `tok:sym<a b>`
/// - `expr @ 12` / `expr @= 12` / `tok:sym<@> @ 10`
/// - `expr if fail` / `expr if match`
/// - `expr if offset >= 12` / `depth == 2` / `line >= 3`
/// - `expr if prefix "("` / `expr if capture k=port`
pub fn parse_breakpoint_spec(spec: &str) -> Result<Breakpoint, String> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return Err("Breakpoint specification cannot be empty".to_string());
    }
    let (rule, cond) = scan_breakpoint_rule_name(trimmed)?;
    Ok(Breakpoint {
        rule: rule.to_string(),
        cond,
    })
}

/// Returns `true` for C0/C1 control characters, Unicode BiDi overrides/isolates,
/// and invisible line-breaking format characters that must be escaped before
/// rendering untrusted text to a terminal.
#[inline]
fn is_unsafe_terminal_char(c: char) -> bool {
    c.is_control()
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
        )
}

#[inline]
fn push_escaped_terminal_char(out: &mut String, c: char) {
    let code = c as u32;
    if code <= 0xFF {
        let _ = write!(out, "\\x{:02X}", code);
    } else {
        let _ = write!(out, "\\u{{{:X}}}", code);
    }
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
            c if is_unsafe_terminal_char(c) => push_escaped_terminal_char(&mut out, c),
            c => out.push(c),
        }
    }
    out
}

/// Escapes C0/C1 terminal control characters (including ANSI CSI/OSC `ESC`),
/// Unicode BiDi overrides/isolates, and invisible line-breaking format
/// characters while preserving `\n` line breaks for multi-line highlighted
/// previews.
fn sanitize_terminal_multiline(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' => out.push('\n'),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("    "),
            c if is_unsafe_terminal_char(c) => push_escaped_terminal_char(&mut out, c),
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

/// Sanitizes and truncates `s` to `max_chars` visible characters in `O(max_chars)`
/// time by bounding the byte prefix before terminal sanitization while preserving
/// exact `...` truncation indicators.
fn sanitize_truncated_prefix(s: &str, max_chars: usize) -> String {
    let cap_bytes = max_chars.max(1).saturating_mul(8);
    let slice = if s.len() > cap_bytes {
        let end = clamp_char_boundary(s, cap_bytes);
        &s[..end]
    } else {
        s
    };
    truncate_chars(&sanitize_terminal_text(slice), max_chars)
}

/// Slices an 80-char terminal viewport around `(safe_off, safe_end)` in O(1)
/// time so large multi-megabyte inputs remain fast and legible on every debugger
/// step while preserving exact `...` truncation indicators.
fn viewport_slices(
    input: &str,
    safe_off: usize,
    safe_end: usize,
    rest_start: usize,
) -> (String, String, String) {
    const MAX_PREFIX: usize = 30;
    const MAX_ACTIVE: usize = 24;
    const MAX_SUFFIX: usize = 26;

    let prefix_cap_bytes = MAX_PREFIX * 8;
    let raw_prefix_slice = if safe_off > prefix_cap_bytes {
        let win_start = clamp_char_boundary(input, safe_off - prefix_cap_bytes);
        &input[win_start..safe_off]
    } else {
        &input[..safe_off]
    };
    let raw_prefix = sanitize_terminal_text(raw_prefix_slice);
    let prefix_chars: Vec<char> = raw_prefix.chars().collect();
    let matched_prefix = if prefix_chars.len() > MAX_PREFIX {
        let start = prefix_chars.len() - MAX_PREFIX;
        let tail: String = prefix_chars[start..].iter().collect();
        format!("...{}", tail)
    } else {
        raw_prefix
    };

    let active_span = if safe_end > safe_off {
        sanitize_truncated_prefix(&input[safe_off..safe_end], MAX_ACTIVE)
    } else if let Some(ch) = input[safe_off..].chars().next() {
        sanitize_truncated_prefix(&input[safe_off..safe_off + ch.len_utf8()], MAX_ACTIVE)
    } else {
        String::from("<EOF>")
    };

    let remainder = sanitize_truncated_prefix(&input[rest_start..], MAX_SUFFIX);

    (matched_prefix, active_span, remainder)
}

fn format_active_goals_inline(goals: &[ActiveGoal]) -> String {
    goals
        .iter()
        .map(|g| {
            format!(
                "{} @{} ({})",
                sanitize_terminal_text(&g.label),
                g.open_offset,
                sanitize_terminal_text(&g.rule)
            )
        })
        .collect::<Vec<_>>()
        .join(" > ")
}

fn format_active_cuts_inline(cuts: &[ActiveCut]) -> String {
    cuts.iter()
        .map(|c| {
            format!(
                "{} @{} ({})",
                c.kind.as_str(),
                c.offset,
                sanitize_terminal_text(&c.rule)
            )
        })
        .collect::<Vec<_>>()
        .join(" > ")
}

/// Renders one `@jnthn`-style dual-color frame showing the rule call depth,
/// call-stack breadcrumb, event kind (`enter` / `match` / `fail` / `ltm` /
/// `backtrack`), rule pattern detail, active captures, optional live `Goal` /
/// `Cut` provenance stacks, and 80-char windowed colorized input cursor view.
pub fn render_debug_frame_with_provenance(
    input: &str,
    line_starts: &[usize],
    ev: &TraceEvent,
    step_idx: usize,
    total: usize,
    call_stack: &[String],
    provenance: Option<&EventProvenance>,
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

    let (line_no, col_no) = offset_to_line_col(input, line_starts, safe_off);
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
    if let Some(prov) = provenance {
        if !prov.goals().is_empty() {
            out.push_str(&format!(
                "  goals:    {}\n",
                status::magenta_bold(&format_active_goals_inline(prov.goals()))
            ));
        }
        if !prov.cuts().is_empty() {
            out.push_str(&format!(
                "  cuts:     {}\n",
                status::magenta_bold(&format_active_cuts_inline(prov.cuts()))
            ));
        }
    }
    out
}

/// Renders one `@jnthn`-style dual-color frame with call-stack breadcrumb.
#[cfg(test)]
pub fn render_debug_frame_with_stack(
    input: &str,
    ev: &TraceEvent,
    step_idx: usize,
    total: usize,
    call_stack: &[String],
) -> String {
    let line_starts = compute_line_starts(input);
    render_debug_frame_with_provenance(input, &line_starts, ev, step_idx, total, call_stack, None)
}

/// Renders one `@jnthn`-style dual-color frame without an explicit stack breadcrumb.
#[cfg(test)]
pub fn render_debug_frame(input: &str, ev: &TraceEvent, step_idx: usize, total: usize) -> String {
    render_debug_frame_with_stack(input, ev, step_idx, total, &[])
}

/// Precomputes the live rule call-stack snapshot at every trace event with
/// `Arc` structural sharing across unchanged snapshots so forward/backward
/// time-travel, `goto`, and `info` are always O(1) and memory-efficient.
pub fn compute_event_stacks(events: &[TraceEvent]) -> Vec<Arc<Vec<String>>> {
    let mut out = Vec::with_capacity(events.len());
    let mut stack: Vec<String> = Vec::new();
    let empty: Arc<Vec<String>> = Arc::new(Vec::new());
    let mut cached: Arc<Vec<String>> = Arc::clone(&empty);
    let mut dirty = false;

    let snapshot = |stack: &Vec<String>,
                    cached: &mut Arc<Vec<String>>,
                    dirty: &mut bool,
                    empty: &Arc<Vec<String>>|
     -> Arc<Vec<String>> {
        if *dirty {
            *cached = if stack.is_empty() {
                Arc::clone(empty)
            } else {
                Arc::new(stack.clone())
            };
            *dirty = false;
        }
        Arc::clone(cached)
    };

    for ev in events {
        if ev.kind == TraceEventKind::Enter {
            stack.truncate(ev.depth);
            stack.push(ev.rule.clone());
            dirty = true;
            out.push(snapshot(&stack, &mut cached, &mut dirty, &empty));
        } else if matches!(ev.kind, TraceEventKind::Match | TraceEventKind::Fail) {
            let before_len = stack.len();
            let target_len = ev.depth + 1;
            if stack.len() > target_len {
                stack.truncate(target_len);
                dirty = true;
            }
            if stack.last().map(String::as_str) != Some(ev.rule.as_str()) {
                stack.truncate(ev.depth);
                stack.push(ev.rule.clone());
                dirty = true;
            } else if stack.len() != before_len {
                dirty = true;
            }
            out.push(snapshot(&stack, &mut cached, &mut dirty, &empty));
            if stack.len() > ev.depth {
                stack.truncate(ev.depth);
                dirty = true;
            }
        } else {
            out.push(snapshot(&stack, &mut cached, &mut dirty, &empty));
        }
    }
    out
}

/// Computes deepest-offset failure information (`(byte_offset, line, col, failed_rules)`),
/// where `line` and `col` are 1-indexed.
fn analyze_failure(
    input: &str,
    line_starts: &[usize],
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
    let (line_no, col_no) = offset_to_line_col(input, line_starts, safe_pos);

    let mut failed_rules: Vec<String> = Vec::new();
    for ev in events {
        let is_fail = ev.kind == TraceEventKind::Fail
            || (ev.kind == TraceEventKind::Goal && ev.detail.starts_with("missing "));
        if is_fail && ev.end.max(ev.offset) == deepest {
            let entry = if ev.detail.is_empty() {
                format!("`{}`", ev.rule)
            } else {
                format!("`{}` ({})", ev.rule, ev.detail)
            };
            if !failed_rules.contains(&entry) {
                failed_rules.push(entry);
            }
        }
    }
    (safe_pos, line_no, col_no, failed_rules)
}

/// Computes and renders a `@jnthn`-style deepest-offset failure diagnosis
/// ("why did my parse fail?"), prioritizing committed `::` / `~` goal-matching
/// [`ParseError`] diagnostics when available.
pub fn render_failure_diagnosis_with_error(
    input: &str,
    events: &[TraceEvent],
    parse_err: Option<&ParseError>,
) -> String {
    let line_starts = compute_line_starts(input);
    render_failure_diagnosis_with_line_starts(input, &line_starts, events, parse_err)
}

const MAX_DIAG_LINE_LEFT: usize = 60;
const MAX_DIAG_LINE_RIGHT: usize = 60;
const MAX_CONTEXT_LINE_CHARS: usize = 120;

/// Slices and sanitizes a single source line around `cursor_rel_bytes` in O(1)
/// time/memory so multi-megabyte minified single-line files remain responsive
/// with accurate `...` truncation indicators and adjusted caret column.
fn windowed_line_with_caret(raw_line: &str, cursor_rel_bytes: usize) -> (String, usize) {
    let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
    let cursor = clamp_char_boundary(line, cursor_rel_bytes);

    let left_cap_bytes = (MAX_DIAG_LINE_LEFT + 1) * 4;
    let (left_slice, clipped_left) = if cursor > left_cap_bytes {
        let win_start = clamp_char_boundary(line, cursor - left_cap_bytes);
        (&line[win_start..cursor], true)
    } else {
        (&line[..cursor], false)
    };
    let raw_left = sanitize_terminal_text(left_slice);
    let left_chars: Vec<char> = raw_left.chars().collect();
    let (left_part, caret_col) = if clipped_left || left_chars.len() > MAX_DIAG_LINE_LEFT {
        let keep_start = left_chars.len().saturating_sub(MAX_DIAG_LINE_LEFT);
        let tail: String = left_chars[keep_start..].iter().collect();
        let caret = 3 + (left_chars.len() - keep_start);
        (format!("...{}", tail), caret)
    } else {
        let caret = left_chars.len();
        (raw_left, caret)
    };

    let right_part = sanitize_truncated_prefix(&line[cursor..], MAX_DIAG_LINE_RIGHT);
    (format!("{}{}", left_part, right_part), caret_col)
}

fn render_failure_diagnosis_with_line_starts(
    input: &str,
    line_starts: &[usize],
    events: &[TraceEvent],
    parse_err: Option<&ParseError>,
) -> String {
    let (safe_pos, line_no, col_no, failed_rules) =
        analyze_failure(input, line_starts, events, parse_err);
    let line_start = clamp_char_boundary(
        input,
        line_starts
            .get(line_no - 1)
            .copied()
            .unwrap_or(0)
            .min(safe_pos),
    );
    let line_end = clamp_char_boundary(
        input,
        line_starts
            .get(line_no)
            .map(|&next| next.saturating_sub(1))
            .unwrap_or(input.len())
            .max(safe_pos)
            .min(input.len()),
    )
    .max(line_start);
    let (line_text, caret_col) =
        windowed_line_with_caret(&input[line_start..line_end], safe_pos - line_start);

    let committed_tag = if parse_err.is_some_and(|e| e.committed) {
        " [committed]"
    } else {
        ""
    };
    let mut out = String::new();
    out.push_str(&format!(
        "Deepest parse failure at byte {} (line {}, col {}){}:\n",
        safe_pos, line_no, col_no, committed_tag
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
        let safe_rules: Vec<String> = failed_rules
            .iter()
            .map(|r| sanitize_terminal_text(r))
            .collect();
        out.push_str(&format!("  rules: {}\n", safe_rules.join(", ")));
    }
    out
}

/// Renders multi-line numbered input context (2 lines before/after) around the
/// active event cursor (`l` / `list` / `context`).
#[cfg(test)]
pub fn render_multiline_context(input: &str, ev: &TraceEvent) -> String {
    let line_starts = compute_line_starts(input);
    render_multiline_context_with_line_starts(input, &line_starts, ev)
}

fn render_multiline_context_with_line_starts(
    input: &str,
    line_starts: &[usize],
    ev: &TraceEvent,
) -> String {
    let cursor_off = if ev.kind == TraceEventKind::Fail && ev.end > ev.offset {
        ev.end
    } else {
        ev.offset
    };
    let safe_off = clamp_char_boundary(input, cursor_off);
    let (line_no, col_no) = offset_to_line_col(input, line_starts, safe_off);
    let cur_line_idx = line_no - 1;

    let total_lines = line_starts.len().max(1);
    let first_line = cur_line_idx.saturating_sub(2);
    let last_line = (cur_line_idx + 2).min(total_lines - 1);
    let num_width = (last_line + 1).to_string().len();

    let mut out = format!(
        "Input Context around byte {} (L{}:C{}):\n",
        safe_off, line_no, col_no
    );
    for idx in first_line..=last_line {
        let marker = if idx == cur_line_idx { ">" } else { " " };
        let raw_start = line_starts.get(idx).copied().unwrap_or(0).min(input.len());
        let raw_end = line_starts
            .get(idx + 1)
            .map(|&next| next.saturating_sub(1))
            .unwrap_or(input.len())
            .min(input.len())
            .max(raw_start);
        let s = clamp_char_boundary(input, raw_start);
        let e = clamp_char_boundary(input, raw_end).max(s);
        let raw_line = &input[s..e];
        if idx == cur_line_idx {
            let (clean, caret_col) =
                windowed_line_with_caret(raw_line, safe_off.saturating_sub(s));
            out.push_str(&format!(
                "  {} {:>width$} | {}\n",
                marker,
                idx + 1,
                clean,
                width = num_width
            ));
            let pad = " ".repeat(num_width + 3 + caret_col);
            out.push_str(&format!("    {}^\n", pad));
        } else {
            let trimmed_cr = raw_line.strip_suffix('\r').unwrap_or(raw_line);
            let clean = sanitize_truncated_prefix(trimmed_cr, MAX_CONTEXT_LINE_CHARS);
            out.push_str(&format!(
                "  {} {:>width$} | {}\n",
                marker,
                idx + 1,
                clean,
                width = num_width
            ));
        }
    }
    out
}

/// Renders live active `Goal` (`~`) and `Cut` (`::`/`:::`) provenance stacks
/// plus all recorded Raku S05 `~` goal-matching events through `upto_idx`
/// (`g` / `goals`).
pub fn render_goal_events_with_provenance(
    events: &[TraceEvent],
    upto_idx: usize,
    provenance: Option<&EventProvenance>,
) -> String {
    let mut out = String::new();
    if let Some(prov) = provenance {
        out.push_str("Active Open Goals:\n");
        if prov.goals().is_empty() {
            out.push_str("  (none)\n");
        } else {
            for (gi, g) in prov.goals().iter().enumerate() {
                let _ = writeln!(
                    out,
                    "  #{} {} opened @{} in <{}> (depth {})",
                    gi + 1,
                    sanitize_terminal_text(&g.label),
                    g.open_offset,
                    sanitize_terminal_text(&g.rule),
                    g.depth
                );
            }
        }
        out.push_str("Active Cuts:\n");
        if prov.cuts().is_empty() {
            out.push_str("  (none)\n");
        } else {
            for (ci, c) in prov.cuts().iter().enumerate() {
                let _ = writeln!(
                    out,
                    "  #{} {} @{} in <{}> (depth {})",
                    ci + 1,
                    c.kind.as_str(),
                    c.offset,
                    sanitize_terminal_text(&c.rule),
                    c.depth
                );
            }
        }
    }
    out.push_str("Goal-Matching Events (`~`):\n");
    let mut shown = 0usize;
    for (i, ev) in events
        .iter()
        .enumerate()
        .take(upto_idx.saturating_add(1))
    {
        if ev.kind == TraceEventKind::Goal {
            shown += 1;
            let _ = writeln!(
                out,
                "  step {:<4} [{}..{}] <{}> {}",
                i + 1,
                ev.offset,
                ev.end,
                sanitize_terminal_text(&ev.rule),
                sanitize_terminal_text(&ev.detail)
            );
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
            let _ = writeln!(
                out,
                "  (no goal events yet; {} later in trace — use `rg` to jump to next goal)",
                total_goals
            );
        }
    }
    out
}

fn render_debugger_help() -> &'static str {
    concat!(
        "KikkoScript Grammar Debugger Commands (`@jnthn` Grammar::Debugger style):\n",
        "  Stepping:\n",
        "    Enter / s / step            Step forward 1 event\n",
        "    n / next                    Step over nested subrules at current depth\n",
        "    u / up                      Step out of current rule\n",
        "    p / prev / back             Step backward 1 event (time-travel)\n",
        "    goto <N>                    Jump to 1-based step number N\n",
        "    f <off> / find <off>        Run forward to byte offset >= off\n",
        "  Run-Until:\n",
        "    c / continue                Continue until next breakpoint, watchpoint, or end\n",
        "    rf / run-fail               Run until next rule or goal failure\n",
        "    rb / run-backtrack          Run until next backtrack event\n",
        "    rg / run-goal               Run until next `~` goal-matching event\n",
        "    until <rule>                Run until entering <rule>\n",
        "  Breakpoints, Watchpoints & Filters:\n",
        "    b / bp <spec>               Add breakpoint: <rule>, <rule> @ <off>, <rule> @= <off>,\n",
        "                                <rule> if fail|match|offset|depth|line|prefix|capture\n",
        "    bp / bp list                List active breakpoints, ignores, and event toggles\n",
        "    d / bp rm [<rule|#N>]       Remove breakpoint by rule name, #index, or all (`bp rm`)\n",
        "    watch <metric> [>= <N>]     Add watchpoint on furthest_pos, alloc_used, steps_used,\n",
        "                                or backtracks [<rule>]\n",
        "    watch / watch list          List active watchpoints with current values\n",
        "    watch rm [<id|#id>]         Remove watchpoint by id, or clear all (`watch rm`)\n",
        "    ignore / unignore <r>       Suppress or restore stepping stops on rule <r>\n",
        "    bf / break-fail             Toggle automatic break on failures\n",
        "    bb / break-backtrack        Toggle automatic break on backtracks\n",
        "    bg / break-goal             Toggle automatic break on `~` goal events\n",
        "  Inspection & Profiling:\n",
        "    i / info                    Show current frame, steps/alloc, live goals/cuts, state\n",
        "    l / list / context          Show multi-line input context around cursor\n",
        "    g / goals                   Show live active goals/cuts and goal-matching events\n",
        "    t / tree / trace            Show matched rules tree and live goal/cut stacks\n",
        "    w / why                     Show deepest / committed / FAILGOAL diagnosis\n",
        "    r / profile [--sort KEY]    Show per-rule steps/alloc/backtrack profile\n",
        "                                (KEY: steps, alloc, backtracks, calls)\n",
        "    heatmap                     Show per-byte backtrack and step intensity heatmap\n",
        "  LTM-DFA & Bytecode Tools:\n",
        "    dfa [rule]                  Inspect compiled LTM-DFA tables, FirstSets, and rejects\n",
        "    why-fallback                Run with DFA telemetry and explain VM fallbacks\n",
        "    diff-dfa                    Verify DFA vs VM parity and report step reduction\n",
        "    bench [N]                   Benchmark DFA vs VM (default 100, capped at 100000)\n",
        "    disasm [rule]               Disassemble compiled VM bytecode for <rule>\n",
        "    h / help / ?                Show this help message\n",
        "    q / quit                    Exit debugger\n",
    )
}

/// Computes per-rule enter/match/fail/backtrack/steps/alloc/ltm/conj/goal/cut
/// statistics attributing `<ltm>`, `<quant>`, `<conj>`, and `<cut>` events to
/// the enclosing grammar rule on the call stack, sorted by `sort`.
pub fn compute_rule_profile_sorted(
    events: &[TraceEvent],
    sort: ProfileSort,
) -> Vec<(String, RuleStats)> {
    struct ProfileFrame {
        rule: String,
        enter_steps: usize,
        is_outermost: bool,
    }

    let mut stats: BTreeMap<String, RuleStats> = BTreeMap::new();
    let mut stack: Vec<ProfileFrame> = Vec::new();
    let mut active_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut prev_steps: Option<usize> = None;
    let mut prev_alloc: Option<usize> = None;

    let pop_frame = |stack: &mut Vec<ProfileFrame>,
                     active_counts: &mut BTreeMap<String, usize>,
                     stats: &mut BTreeMap<String, RuleStats>,
                     cur_steps: usize| {
        if let Some(frame) = stack.pop() {
            if let Some(cnt) = active_counts.get_mut(&frame.rule) {
                *cnt = cnt.saturating_sub(1);
            }
            if frame.is_outermost {
                let incl = cur_steps.saturating_sub(frame.enter_steps);
                let entry = stats.entry(frame.rule).or_default();
                entry.steps_incl = entry.steps_incl.saturating_add(incl);
            }
        }
    };

    for ev in events {
        let step_delta = prev_steps.map_or(0, |p| ev.steps_used.saturating_sub(p));
        let alloc_delta = prev_alloc.map_or(0, |p| ev.alloc_bytes.saturating_sub(p));

        let charge_active = |rule_name: &str,
                             stats: &mut BTreeMap<String, RuleStats>,
                             s_delta: usize,
                             a_delta: usize,
                             cur_alloc: usize| {
            let entry = stats.entry(rule_name.to_string()).or_default();
            entry.steps_excl = entry.steps_excl.saturating_add(s_delta);
            entry.alloc_delta = entry.alloc_delta.saturating_add(a_delta);
            if cur_alloc > entry.alloc_peak {
                entry.alloc_peak = cur_alloc;
            }
        };

        match ev.kind {
            TraceEventKind::Enter => {
                if let Some(top) = stack.last() {
                    let top_rule = top.rule.clone();
                    charge_active(&top_rule, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                }
                while stack.len() > ev.depth {
                    pop_frame(&mut stack, &mut active_counts, &mut stats, ev.steps_used);
                }
                let cnt = active_counts.entry(ev.rule.clone()).or_insert(0);
                let is_outermost = *cnt == 0;
                *cnt = cnt.saturating_add(1);
                stack.push(ProfileFrame {
                    rule: ev.rule.clone(),
                    enter_steps: ev.steps_used,
                    is_outermost,
                });
                let entry = stats.entry(ev.rule.clone()).or_default();
                entry.enters = entry.enters.saturating_add(1);
                if ev.alloc_bytes > entry.alloc_peak {
                    entry.alloc_peak = ev.alloc_bytes;
                }
            }
            TraceEventKind::Match => {
                let owner = stack
                    .last()
                    .map(|f| f.rule.clone())
                    .unwrap_or_else(|| ev.rule.clone());
                charge_active(&owner, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                let entry = stats.entry(ev.rule.clone()).or_default();
                entry.matches = entry.matches.saturating_add(1);
                if ev.alloc_bytes > entry.alloc_peak {
                    entry.alloc_peak = ev.alloc_bytes;
                }
                while stack.len() > ev.depth {
                    pop_frame(&mut stack, &mut active_counts, &mut stats, ev.steps_used);
                }
            }
            TraceEventKind::Fail => {
                let owner = stack
                    .last()
                    .map(|f| f.rule.clone())
                    .unwrap_or_else(|| ev.rule.clone());
                charge_active(&owner, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                let entry = stats.entry(ev.rule.clone()).or_default();
                entry.fails = entry.fails.saturating_add(1);
                if ev.alloc_bytes > entry.alloc_peak {
                    entry.alloc_peak = ev.alloc_bytes;
                }
                while stack.len() > ev.depth {
                    pop_frame(&mut stack, &mut active_counts, &mut stats, ev.steps_used);
                }
            }
            TraceEventKind::Backtrack => {
                let owner = stack
                    .last()
                    .map(|f| f.rule.clone())
                    .unwrap_or_else(|| ev.rule.clone());
                charge_active(&owner, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                stats.entry(owner).or_default().backtracks += 1;
            }
            TraceEventKind::Ltm => {
                let owner = stack
                    .last()
                    .map(|f| f.rule.clone())
                    .unwrap_or_else(|| ev.rule.clone());
                charge_active(&owner, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                stats.entry(owner).or_default().ltm += 1;
            }
            TraceEventKind::Conj => {
                let owner = stack
                    .last()
                    .map(|f| f.rule.clone())
                    .unwrap_or_else(|| ev.rule.clone());
                charge_active(&owner, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                stats.entry(owner).or_default().conj += 1;
            }
            TraceEventKind::Goal => {
                let owner = stack
                    .last()
                    .map(|f| f.rule.clone())
                    .unwrap_or_else(|| ev.rule.clone());
                charge_active(&owner, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                stats.entry(owner).or_default().goals += 1;
            }
            TraceEventKind::Cut => {
                let owner = stack
                    .last()
                    .map(|f| f.rule.clone())
                    .unwrap_or_else(|| ev.rule.clone());
                charge_active(&owner, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                stats.entry(owner).or_default().cuts += 1;
            }
            _ => {
                if let Some(top) = stack.last() {
                    let top_rule = top.rule.clone();
                    charge_active(&top_rule, &mut stats, step_delta, alloc_delta, ev.alloc_bytes);
                }
            }
        }
        prev_steps = Some(ev.steps_used);
        prev_alloc = Some(ev.alloc_bytes);
    }

    if let Some(last_steps) = prev_steps {
        while !stack.is_empty() {
            pop_frame(&mut stack, &mut active_counts, &mut stats, last_steps);
        }
    }

    let mut rows: Vec<(String, RuleStats)> = stats.into_iter().collect();
    rows.sort_by(|a, b| match sort {
        ProfileSort::Backtracks => b
            .1
            .backtracks
            .cmp(&a.1.backtracks)
            .then_with(|| b.1.fails.cmp(&a.1.fails))
            .then_with(|| b.1.enters.cmp(&a.1.enters))
            .then_with(|| a.0.cmp(&b.0)),
        ProfileSort::Steps => b
            .1
            .steps_excl
            .cmp(&a.1.steps_excl)
            .then_with(|| b.1.steps_incl.cmp(&a.1.steps_incl))
            .then_with(|| b.1.backtracks.cmp(&a.1.backtracks))
            .then_with(|| b.1.enters.cmp(&a.1.enters))
            .then_with(|| a.0.cmp(&b.0)),
        ProfileSort::Alloc => b
            .1
            .alloc_delta
            .cmp(&a.1.alloc_delta)
            .then_with(|| b.1.alloc_peak.cmp(&a.1.alloc_peak))
            .then_with(|| b.1.steps_excl.cmp(&a.1.steps_excl))
            .then_with(|| b.1.enters.cmp(&a.1.enters))
            .then_with(|| a.0.cmp(&b.0)),
        ProfileSort::Calls => b
            .1
            .enters
            .cmp(&a.1.enters)
            .then_with(|| b.1.backtracks.cmp(&a.1.backtracks))
            .then_with(|| b.1.fails.cmp(&a.1.fails))
            .then_with(|| a.0.cmp(&b.0)),
    });
    rows
}

/// Computes per-rule statistics sorted by backtracks descending (default).
#[cfg(test)]
pub fn compute_rule_profile(events: &[TraceEvent]) -> Vec<(String, RuleStats)> {
    compute_rule_profile_sorted(events, ProfileSort::Backtracks)
}

/// Aggregates per-rule statistics sorted by `sort` to surface grammar
/// performance, allocation, and backtrack hotspots.
pub fn render_rule_profile_sorted(events: &[TraceEvent], sort: ProfileSort) -> String {
    let rows = compute_rule_profile_sorted(events, sort);
    let mut out = format!("Rule & Backtrack Profile: [sort: {}]\n", sort.as_str());
    out.push_str(
        "  rule                 enter  match  fail   backtrack  steps(excl/incl)     alloc(delta/peak)    ltm   goal  cut   conj\n",
    );
    for (rule, s) in rows {
        let steps_col = format!("{}/{}", s.steps_excl, s.steps_incl);
        let alloc_col = format!("{}/{}", s.alloc_delta, s.alloc_peak);
        let _ = writeln!(
            out,
            "  {:<20} {:<6} {:<6} {:<6} {:<10} {:<20} {:<20} {:<5} {:<5} {:<5} {}",
            truncate_chars(&sanitize_terminal_text(&rule), 20),
            s.enters,
            s.matches,
            s.fails,
            s.backtracks,
            steps_col,
            alloc_col,
            s.ltm,
            s.goals,
            s.cuts,
            s.conj
        );
    }
    out
}

const MAX_FLAMEGRAPH_STACKS: usize = 65_536;

fn sanitize_flamegraph_frame(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for ch in name.chars() {
        if ch == ';' || ch.is_whitespace() || is_unsafe_terminal_char(ch) {
            out.push('_');
        } else {
            out.push(ch);
        }
    }
    if out.is_empty() {
        "<anon>".to_string()
    } else {
        out
    }
}

/// Computes folded stack step counts (`ruleA;ruleB;ruleC -> steps`) in O(N)
/// time from `TraceEvent::steps_used` deltas, suitable for `flamegraph.pl`,
/// `inferno`, and `speedscope`.
pub fn compute_flamegraph_stacks(events: &[TraceEvent]) -> Vec<(String, usize)> {
    let mut folded: BTreeMap<String, usize> = BTreeMap::new();
    let mut joined = String::new();
    let mut checkpoints: Vec<usize> = Vec::new();
    let mut prev_steps: Option<usize> = None;

    let push_frame = |joined: &mut String, checkpoints: &mut Vec<usize>, rule: &str| {
        checkpoints.push(joined.len());
        if !joined.is_empty() {
            joined.push(';');
        }
        joined.push_str(&sanitize_flamegraph_frame(rule));
    };

    let pop_to = |joined: &mut String, checkpoints: &mut Vec<usize>, target_len: usize| {
        while checkpoints.len() > target_len {
            if let Some(saved) = checkpoints.pop() {
                joined.truncate(saved);
            }
        }
    };

    let add_weight = |folded: &mut BTreeMap<String, usize>, key: &str, delta: usize| {
        if delta == 0 || key.is_empty() {
            return;
        }
        if let Some(slot) = folded.get_mut(key) {
            *slot = slot.saturating_add(delta);
        } else if folded.len() < MAX_FLAMEGRAPH_STACKS {
            folded.insert(key.to_string(), delta);
        } else {
            let slot = folded.entry("<truncated>".to_string()).or_insert(0);
            *slot = slot.saturating_add(delta);
        }
    };

    for ev in events {
        let step_delta = prev_steps.map_or(0, |p| ev.steps_used.saturating_sub(p));
        if step_delta > 0 {
            if !joined.is_empty() {
                add_weight(&mut folded, &joined, step_delta);
            } else {
                let single = sanitize_flamegraph_frame(&ev.rule);
                add_weight(&mut folded, &single, step_delta);
            }
        }

        match ev.kind {
            TraceEventKind::Enter => {
                pop_to(&mut joined, &mut checkpoints, ev.depth);
                push_frame(&mut joined, &mut checkpoints, &ev.rule);
            }
            TraceEventKind::Match | TraceEventKind::Fail => {
                pop_to(&mut joined, &mut checkpoints, ev.depth);
            }
            _ => {}
        }
        prev_steps = Some(ev.steps_used);
    }

    folded.into_iter().collect()
}

/// Renders standard folded stack lines (`ruleA;ruleB;ruleC <steps>\n`) for
/// `flamegraph.pl`, `inferno`, and `speedscope`.
pub fn render_flamegraph(events: &[TraceEvent]) -> String {
    let stacks = compute_flamegraph_stacks(events);
    let mut out = String::new();
    for (stack, steps) in stacks {
        let _ = writeln!(out, "{} {}", stack, steps);
    }
    out
}

const MAX_HEATMAP_BUCKETS: usize = 4096;
const MAX_HEATMAP_PREVIEW_CELLS: usize = 512;
const HEATMAP_ROW_WIDTH: usize = 64;
const MAX_HEATMAP_HOTSPOTS: usize = 10;

/// Renders a compact, bounded per-byte backtrack and step intensity heatmap
/// across `input` in O(events + min(input.len(), 4096)) time.
pub fn render_heatmap(input: &str, events: &[TraceEvent]) -> String {
    if input.is_empty() {
        return "Input Backtrack & Step Heatmap: (empty input)\n".to_string();
    }
    if events.is_empty() {
        return format!(
            "Input Backtrack & Step Heatmap ({} bytes): (no trace events)\n",
            input.len()
        );
    }

    #[derive(Clone, Copy, Default)]
    struct HeatBucket {
        backtracks: usize,
        fails: usize,
        steps: usize,
        events: usize,
    }

    let bucket_width = input.len().div_ceil(MAX_HEATMAP_BUCKETS).max(1);
    let bucket_count = input.len().div_ceil(bucket_width).max(1);
    let mut buckets = vec![HeatBucket::default(); bucket_count];

    let mut total_backtracks = 0usize;
    let mut total_steps = 0usize;
    let mut prev_steps: Option<usize> = None;

    for ev in events {
        let step_delta = prev_steps.map_or(0, |p| ev.steps_used.saturating_sub(p));
        prev_steps = Some(ev.steps_used);
        total_steps = total_steps.saturating_add(step_delta);

        let pos = ev.offset.min(input.len() - 1);
        let b_idx = (pos / bucket_width).min(bucket_count - 1);
        let b = &mut buckets[b_idx];
        b.steps = b.steps.saturating_add(step_delta);
        b.events = b.events.saturating_add(1);
        if ev.kind == TraceEventKind::Backtrack {
            b.backtracks = b.backtracks.saturating_add(1);
            total_backtracks = total_backtracks.saturating_add(1);
        } else if is_fail_event(ev) {
            b.fails = b.fails.saturating_add(1);
        }
    }

    let score_of = |b: &HeatBucket| -> u128 {
        (b.backtracks as u128)
            .saturating_mul(100)
            .saturating_add((b.fails as u128).saturating_mul(10))
            .saturating_add(b.steps as u128)
            .saturating_add(u128::from(b.events > 0))
    };

    let max_score = buckets.iter().map(score_of).max().unwrap_or(0);
    let mut out = format!(
        "Input Backtrack & Step Heatmap ({} bytes, {} events, {} backtracks, {} steps, {} byte(s)/bucket):\n",
        input.len(),
        events.len(),
        total_backtracks,
        total_steps,
        bucket_width
    );

    // Downsample visual strip cleanly to at most MAX_HEATMAP_PREVIEW_CELLS cells.
    let cells_per_strip = bucket_count.min(MAX_HEATMAP_PREVIEW_CELLS);
    let buckets_per_cell = bucket_count.div_ceil(cells_per_strip).max(1);
    let cell_count = bucket_count.div_ceil(buckets_per_cell);
    let mut cell_scores = Vec::with_capacity(cell_count);
    let mut max_cell_score = 0u128;
    for c in 0..cell_count {
        let start_b = c * buckets_per_cell;
        let end_b = (start_b + buckets_per_cell).min(bucket_count);
        let mut s = 0u128;
        for b in &buckets[start_b..end_b] {
            s = s.saturating_add(score_of(b));
        }
        if s > max_cell_score {
            max_cell_score = s;
        }
        cell_scores.push(s);
    }

    let byte_per_cell = bucket_width.saturating_mul(buckets_per_cell);
    for row_start in (0..cell_count).step_by(HEATMAP_ROW_WIDTH) {
        let row_end = (row_start + HEATMAP_ROW_WIDTH).min(cell_count);
        let byte_start = (row_start.saturating_mul(byte_per_cell)).min(input.len());
        let mut strip = String::with_capacity(row_end - row_start);
        for &sc in &cell_scores[row_start..row_end] {
            let level = if sc == 0 || max_cell_score == 0 {
                0
            } else {
                let pct = sc.saturating_mul(100) / max_cell_score;
                if pct >= 80 {
                    4
                } else if pct >= 50 {
                    3
                } else if pct >= 20 {
                    2
                } else {
                    1
                }
            };
            let cell = match level {
                0 => status::dimmed("."),
                1 => status::green(":"),
                2 => status::cyan("-"),
                3 => status::yellow_bold("+"),
                _ => status::red_bold("#"),
            };
            strip.push_str(&cell);
        }
        let _ = writeln!(out, "  @{:<6} |{}|", byte_start, strip);
    }
    out.push_str("  legend: .=cold  :=low  -=warm  +=hot  #=peak\n");

    // Extract top hot spans sorted by (backtracks, steps, fails, events).
    let mut ranked: Vec<(usize, HeatBucket)> = buckets
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, b)| score_of(b) > 0 && (max_score == 0 || b.backtracks > 0 || b.steps > 0 || b.fails > 0))
        .collect();
    ranked.sort_by(|a, b| {
        b.1.backtracks
            .cmp(&a.1.backtracks)
            .then_with(|| b.1.steps.cmp(&a.1.steps))
            .then_with(|| b.1.fails.cmp(&a.1.fails))
            .then_with(|| b.1.events.cmp(&a.1.events))
            .then_with(|| a.0.cmp(&b.0))
    });

    out.push_str("  Top Hotspots:\n");
    if ranked.is_empty() {
        out.push_str("    (no step or backtrack activity recorded)\n");
    } else {
        let line_starts = compute_line_starts(input);
        for (rank, (b_idx, b)) in ranked.into_iter().take(MAX_HEATMAP_HOTSPOTS).enumerate() {
            let raw_start = (b_idx.saturating_mul(bucket_width)).min(input.len());
            let raw_end = ((b_idx + 1).saturating_mul(bucket_width)).min(input.len());
            let s = clamp_char_boundary(input, raw_start);
            let e = clamp_char_boundary(input, raw_end.max(s).min(input.len()));
            let (line_no, col_no) = offset_to_line_col(input, &line_starts, s);
            let snip_end = if e > s {
                e
            } else if let Some(ch) = input[s..].chars().next() {
                s + ch.len_utf8()
            } else {
                s
            };
            let snippet = sanitize_truncated_prefix(&input[s..snip_end], 24);
            let _ = writeln!(
                out,
                "    #{:<2} [{}..{}] (L{}:C{}) backtracks={:<4} fails={:<4} steps={:<6} \"{}\"",
                rank + 1,
                raw_start,
                raw_end,
                line_no,
                col_no,
                b.backtracks,
                b.fails,
                b.steps,
                snippet
            );
        }
    }
    out
}

fn format_ascii_byte_label(b: u8) -> String {
    match b {
        b'\n' => "'\\n'".to_string(),
        b'\r' => "'\\r'".to_string(),
        b'\t' => "'\\t'".to_string(),
        b' ' => "' '".to_string(),
        b'\'' => "'\\''".to_string(),
        b'\\' => "'\\\\'".to_string(),
        0x21..=0x7E => format!("'{}'", b as char),
        _ => format!("0x{:02X}", b),
    }
}

/// Formats a 128-bit ASCII [`FirstSet`] into compact human-readable range notation.
pub fn format_first_set(fs: FirstSet) -> String {
    let mut parts: Vec<String> = Vec::new();
    if fs.ascii_mask == u128::MAX {
        parts.push("ASCII(all)".to_string());
    } else if fs.ascii_mask != 0 {
        let mut ranges = Vec::new();
        let mut b = 0u32;
        while b < 128 {
            if ((fs.ascii_mask >> b) & 1) != 0 {
                let start = b as u8;
                let mut end = start;
                while (end as u32) + 1 < 128 && ((fs.ascii_mask >> (end as u32 + 1)) & 1) != 0 {
                    end += 1;
                }
                if start == end {
                    ranges.push(format_ascii_byte_label(start));
                } else if end == start + 1 {
                    ranges.push(format_ascii_byte_label(start));
                    ranges.push(format_ascii_byte_label(end));
                } else {
                    ranges.push(format!(
                        "{}..{}",
                        format_ascii_byte_label(start),
                        format_ascii_byte_label(end)
                    ));
                }
                b = (end as u32) + 1;
            } else {
                b += 1;
            }
        }
        parts.push(format!("[{}]", ranges.join(", ")));
    }
    if fs.matches_non_ascii {
        parts.push("non-ascii".to_string());
    }
    if fs.nullable {
        parts.push("nullable".to_string());
    }
    if parts.is_empty() {
        "empty".to_string()
    } else {
        parts.join(" + ")
    }
}

/// Decodes an LTM-DFA `DfaAccept::guard` bitmask into hex plus human-readable
/// boundary/anchor guard names.
pub fn format_guard_mask(mask: u16) -> String {
    if mask == 0 {
        return "none (0x0000)".to_string();
    }
    const BITS: &[(u16, &str)] = &[
        (1 << 0, "right-wb"),
        (1 << 1, "wb"),
        (1 << 2, "non-wb"),
        (1 << 3, "eol"),
        (1 << 4, "eos"),
        (1 << 5, "left-wb"),
        (1 << 6, "not-before-lf"),
        (1 << 7, "not-word-internal"),
        (1 << 8, "word-ascii"),
    ];
    let mut names = Vec::new();
    let mut known = 0u16;
    for &(bit, label) in BITS {
        if (mask & bit) != 0 {
            names.push(label.to_string());
            known |= bit;
        }
    }
    let unknown = mask & !known;
    if unknown != 0 {
        names.push(format!("extra=0x{:04X}", unknown));
    }
    format!("0x{:04X} [{}]", mask, names.join(", "))
}

fn format_branch_flags(b: &DfaBranchInspection) -> String {
    let mut labels = Vec::new();
    if b.pure_flat {
        labels.push("pure-flat");
    }
    if b.pure_cst {
        labels.push("pure-cst");
    }
    if b.infallible {
        labels.push("infallible");
    }
    if b.single_rule_span {
        labels.push("single-rule-span");
    }
    if labels.is_empty() {
        format!("0x{:02X} [none]", b.flags)
    } else {
        format!("0x{:02X} [{}]", b.flags, labels.join(", "))
    }
}

/// Renders a full compiled LTM-DFA and `FirstSet` inspection report for
/// `compiled`, optionally filtered to a single `rule_filter`.
pub fn render_dfa_report(compiled: &CompiledGrammar, rule_filter: Option<&str>) -> String {
    let info = compiled.inspect();
    let compiled_count = info.dfa_sites.iter().filter(|s| s.table.is_some()).count();
    let rejected_count = info
        .dfa_sites
        .iter()
        .filter(|s| s.table.is_none() && s.reject_reason.is_some())
        .count();

    let mut out = String::from("Compiled Grammar LTM-DFA Report:\n");
    let _ = writeln!(
        out,
        "  rules: {}, bytecode_ops: {}, dfa_sites: {} ({} compiled, {} rejected), dfa_heap_bytes: {}",
        info.rules.len(),
        info.bytecode_ops,
        info.dfa_sites.len(),
        compiled_count,
        rejected_count,
        info.dfa_heap_bytes
    );

    let matching_rules: Vec<_> = info
        .rules
        .iter()
        .filter(|r| rule_filter.is_none_or(|f| r.name == f))
        .collect();
    if let Some(f) = rule_filter {
        if matching_rules.is_empty() {
            let _ = writeln!(
                out,
                "  (no compiled rule named `{}`)",
                sanitize_terminal_text(f)
            );
            return out;
        }
    }

    out.push_str("\nRules & FirstSets:\n");
    for r in &matching_rules {
        let adv = r.flags.format_adverbs();
        let adv_disp = if adv.is_empty() { "default" } else { adv.as_str() };
        let _ = write!(
            out,
            "  <{}> id={} pc=@{} ops={} flags={}",
            sanitize_terminal_text(&r.name),
            r.id.0,
            r.entry_pc,
            r.op_count,
            adv_disp
        );
        if let Some(ref sym) = r.sym_literal {
            let _ = write!(out, " sym=\"{}\"", sanitize_terminal_text(sym));
        }
        if !r.params.is_empty() {
            let ps: Vec<String> = r.params.iter().map(|p| sanitize_terminal_text(p)).collect();
            let _ = write!(out, " params=({})", ps.join(", "));
        }
        out.push('\n');
        let _ = writeln!(out, "    first_set: {}", format_first_set(r.first_set));
        if !r.proto_candidates.is_empty() {
            let cands: Vec<String> = r
                .proto_candidates
                .iter()
                .map(|(cid, cname)| format!("{}#{}", sanitize_terminal_text(cname), cid.0))
                .collect();
            let _ = writeln!(out, "    proto_candidates: [{}]", cands.join(", "));
        }
    }

    let matching_sites: Vec<&DfaSiteInspection> = info
        .dfa_sites
        .iter()
        .filter(|s| rule_filter.is_none_or(|f| s.owner_rule == f))
        .collect();
    out.push_str("\nLTM-DFA Dispatch Sites:\n");
    if matching_sites.is_empty() {
        out.push_str("  (no ProtoDispatch or AltLongest sites)\n");
    } else {
        for site in matching_sites {
            let _ = writeln!(
                out,
                "  site <{}> kind={} pc=@{} branches={}",
                sanitize_terminal_text(&site.owner_rule),
                site.site_kind,
                site.site_pc,
                site.branch_count
            );
            if let Some(ref tbl) = site.table {
                let _ = writeln!(
                    out,
                    "    status: {} (dfa_id={}, states={}, classes={}, heap_bytes={}, all_ascii={}, max_call_depth={}, uses_sub_vm={})",
                    status::green_bold("COMPILED"),
                    tbl.dfa_id,
                    tbl.state_count,
                    tbl.num_classes,
                    tbl.heap_bytes,
                    tbl.all_ascii_mode,
                    tbl.max_call_depth,
                    tbl.uses_sub_vm
                );
                for b in &tbl.branches {
                    let emit = b
                        .emit_rule
                        .as_deref()
                        .map(sanitize_terminal_text)
                        .unwrap_or_else(|| "none".to_string());
                    let _ = writeln!(
                        out,
                        "      branch[{}]: flags={} emit={} guard={}",
                        b.branch_idx,
                        format_branch_flags(b),
                        emit,
                        format_guard_mask(b.guard_mask)
                    );
                }
            } else if let Some(ref reason) = site.reject_reason {
                let _ = writeln!(
                    out,
                    "    status: {} ({})",
                    status::yellow_bold("REJECTED"),
                    sanitize_terminal_text(&reason.to_string())
                );
            } else {
                out.push_str("    status: NONE\n");
            }
        }
    }
    out
}

/// Renders the compiled LTM-DFA inspection snapshot as a JSON object value
/// (without outer trailing newline) suitable for embedding or standalone `--json`.
pub fn render_dfa_report_json_value(compiled: &CompiledGrammar) -> String {
    let info = compiled.inspect();
    let mut out = String::from("{\n");
    let _ = writeln!(out, "    \"bytecodeOps\": {},", info.bytecode_ops);
    let _ = writeln!(out, "    \"dfaHeapBytes\": {},", info.dfa_heap_bytes);
    out.push_str("    \"rules\": [\n");
    for (ri, r) in info.rules.iter().enumerate() {
        let adv = r.flags.format_adverbs();
        let sym_json = r
            .sym_literal
            .as_deref()
            .map(json_escape)
            .unwrap_or_else(|| "null".to_string());
        let params_json: Vec<String> = r.params.iter().map(|p| json_escape(p)).collect();
        let cands_json: Vec<String> = r
            .proto_candidates
            .iter()
            .map(|(cid, cname)| {
                format!("{{\"id\": {}, \"name\": {}}}", cid.0, json_escape(cname))
            })
            .collect();
        let _ = writeln!(
            out,
            "      {{\"id\": {}, \"name\": {}, \"entryPc\": {}, \"opCount\": {}, \"flags\": {}, \"symLiteral\": {}, \"params\": [{}], \"firstSet\": {{\"asciiMaskHex\": {}, \"summary\": {}, \"matchesNonAscii\": {}, \"nullable\": {}}}, \"protoCandidates\": [{}]}}{}",
            r.id.0,
            json_escape(&r.name),
            r.entry_pc,
            r.op_count,
            json_escape(&adv),
            sym_json,
            params_json.join(", "),
            json_escape(&format!("0x{:032X}", r.first_set.ascii_mask)),
            json_escape(&format_first_set(r.first_set)),
            r.first_set.matches_non_ascii,
            r.first_set.nullable,
            cands_json.join(", "),
            if ri + 1 < info.rules.len() { "," } else { "" }
        );
    }
    out.push_str("    ],\n    \"dfaSites\": [\n");
    for (si, site) in info.dfa_sites.iter().enumerate() {
        let status_str = if site.table.is_some() {
            "compiled"
        } else if site.reject_reason.is_some() {
            "rejected"
        } else {
            "none"
        };
        let reject_json = site
            .reject_reason
            .as_ref()
            .map(|r| json_escape(&r.to_string()))
            .unwrap_or_else(|| "null".to_string());
        let table_json = if let Some(ref tbl) = site.table {
            let mut branches_json = Vec::with_capacity(tbl.branches.len());
            for b in &tbl.branches {
                let emit_json = b
                    .emit_rule
                    .as_deref()
                    .map(json_escape)
                    .unwrap_or_else(|| "null".to_string());
                branches_json.push(format!(
                    "{{\"branchIdx\": {}, \"flags\": {}, \"pureFlat\": {}, \"pureCst\": {}, \"infallible\": {}, \"singleRuleSpan\": {}, \"emitRule\": {}, \"guardMask\": {}, \"guardSummary\": {}}}",
                    b.branch_idx,
                    b.flags,
                    b.pure_flat,
                    b.pure_cst,
                    b.infallible,
                    b.single_rule_span,
                    emit_json,
                    b.guard_mask,
                    json_escape(&format_guard_mask(b.guard_mask))
                ));
            }
            format!(
                "{{\"dfaId\": {}, \"stateCount\": {}, \"numClasses\": {}, \"heapBytes\": {}, \"allAsciiMode\": {}, \"maxCallDepth\": {}, \"usesSubVm\": {}, \"branches\": [{}]}}",
                tbl.dfa_id,
                tbl.state_count,
                tbl.num_classes,
                tbl.heap_bytes,
                tbl.all_ascii_mode,
                tbl.max_call_depth,
                tbl.uses_sub_vm,
                branches_json.join(", ")
            )
        } else {
            "null".to_string()
        };
        let _ = writeln!(
            out,
            "      {{\"ownerRule\": {}, \"siteKind\": {}, \"sitePc\": {}, \"branchCount\": {}, \"status\": {}, \"table\": {}, \"rejectReason\": {}}}{}",
            json_escape(&site.owner_rule),
            json_escape(site.site_kind.as_str()),
            site.site_pc,
            site.branch_count,
            json_escape(status_str),
            table_json,
            reject_json,
            if si + 1 < info.dfa_sites.len() { "," } else { "" }
        );
    }
    out.push_str("    ]\n  }");
    out
}

/// Result of running `--explain-dfa` / interactive `why-fallback`.
#[derive(Debug, Clone)]
pub struct ExplainDfaReport {
    pub matched: bool,
    pub steps_used: usize,
    pub error_message: Option<String>,
    pub telemetry: DfaTelemetry,
}

/// Runs `compiled.parse_spans_with_telemetry` on `(start_rule, input)`.
pub fn run_explain_dfa(
    compiled: &CompiledGrammar,
    start_rule: &str,
    input: &str,
    max_steps: usize,
    max_depth: usize,
) -> Result<ExplainDfaReport, String> {
    let mut step_budget = max_steps;
    let opts = GrammarOptions {
        max_depth,
        max_steps,
        ..GrammarOptions::default()
    };
    let (parse_res, telemetry) = compiled
        .parse_spans_with_telemetry(start_rule, input, opts, &mut step_budget)
        .map_err(|e| {
            format!(
                "DFA telemetry run failed: {}",
                sanitize_terminal_text(&e.to_string())
            )
        })?;
    let steps_used = max_steps.saturating_sub(step_budget);
    match parse_res {
        Ok(_) => Ok(ExplainDfaReport {
            matched: true,
            steps_used,
            error_message: None,
            telemetry,
        }),
        Err(err) => Ok(ExplainDfaReport {
            matched: false,
            steps_used,
            error_message: Some(err.message),
            telemetry,
        }),
    }
}

/// Derives exact `(dfa_handled, total_sites, handled_pct)` from [`DfaTelemetry`].
///
/// Runtime counters obey exact conservation:
/// - `dfa_fast_single + dfa_fast_pure + dfa_ranked_multi + dfa_no_match + in_attempt_fallbacks == dfa_attempts`
/// - `total_sites == dfa_attempts + pre_dfa_fallbacks`
/// - `handled == dfa_fast_single + dfa_fast_pure + dfa_ranked_multi + dfa_no_match`
/// - `handled + vm_fallbacks == total_sites`
///
/// Dispatch sites that never enter the DFA (`no-dfa-for-site`, `dfa-disabled`,
/// `trace-mode`) increment `vm_fallbacks` without incrementing `dfa_attempts`,
/// whereas in-attempt fallbacks increment both `dfa_attempts` and
/// `vm_fallbacks`. Counting `total_sites = dfa_attempts + pre_dfa_fallbacks`
/// avoids double-counting and guarantees `0 <= handled <= total_sites` and
/// `0.0 <= handled_pct <= 100.0`.
fn dfa_telemetry_dispatch_summary(t: &DfaTelemetry) -> (usize, usize, f64) {
    let pre_dfa_fallbacks = [
        DfaFallbackReason::NoDfaForSite,
        DfaFallbackReason::DfaDisabled,
        DfaFallbackReason::TraceMode,
    ]
    .iter()
    .map(|r| t.fallback_by_reason.get(r.as_str()).copied().unwrap_or(0))
    .fold(0usize, usize::saturating_add)
    .min(t.vm_fallbacks);
    let total_sites = t.dfa_attempts.saturating_add(pre_dfa_fallbacks);
    let handled = total_sites.saturating_sub(t.vm_fallbacks);
    let rate = if total_sites > 0 {
        (handled as f64 / total_sites as f64) * 100.0
    } else {
        0.0
    };
    (handled, total_sites, rate)
}

/// Renders human-readable `--explain-dfa` / `why-fallback` telemetry output.
pub fn render_explain_dfa(report: &ExplainDfaReport, input: &str) -> String {
    let t = &report.telemetry;
    let mut out = String::from("LTM-DFA Runtime Telemetry & Fallback Explanation:\n");
    let _ = writeln!(
        out,
        "  parse:            {} (steps_used={})",
        if report.matched {
            status::green_bold("MATCHED")
        } else {
            status::red_bold("NO MATCH")
        },
        report.steps_used
    );
    if let Some(ref msg) = report.error_message {
        let _ = writeln!(out, "  error:            {}", sanitize_terminal_text(msg));
    }
    let _ = writeln!(out, "  dfa_attempts:     {}", t.dfa_attempts);
    let _ = writeln!(out, "  dfa_fast_single:  {}", t.dfa_fast_single);
    let _ = writeln!(out, "  dfa_fast_pure:    {}", t.dfa_fast_pure);
    let _ = writeln!(out, "  dfa_ranked_multi: {}", t.dfa_ranked_multi);
    let _ = writeln!(out, "  dfa_no_match:     {}", t.dfa_no_match);
    let _ = writeln!(out, "  vm_fallbacks:     {}", t.vm_fallbacks);
    let (handled, total_sites, rate) = dfa_telemetry_dispatch_summary(t);
    if total_sites > 0 {
        let _ = writeln!(
            out,
            "  dfa_handled_pct:  {:.1}% ({}/{} dispatch sites)",
            rate, handled, total_sites
        );
    }

    out.push_str("\nFallback Attribution by Reason:\n");
    if t.fallback_by_reason.is_empty() {
        out.push_str("  (no VM fallbacks recorded)\n");
    } else {
        for (reason, count) in &t.fallback_by_reason {
            let _ = writeln!(out, "  {:<28} {}", reason, count);
        }
    }

    out.push_str("\nFallback Samples:\n");
    if t.fallback_samples.is_empty() {
        out.push_str("  (none)\n");
    } else {
        let line_starts = compute_line_starts(input);
        for (si, sample) in t.fallback_samples.iter().enumerate() {
            let (line_no, col_no) = offset_to_line_col(input, &line_starts, sample.offset);
            let _ = writeln!(
                out,
                "  #{:<3} <{}> [{}] @{} (L{}:C{}) reason={}",
                si + 1,
                sanitize_terminal_text(&sample.rule),
                sample.site_kind,
                sample.offset,
                line_no,
                col_no,
                sample.reason
            );
        }
    }
    out
}

pub fn render_explain_dfa_json_value(report: &ExplainDfaReport) -> String {
    let t = &report.telemetry;
    let err_json = report
        .error_message
        .as_deref()
        .map(json_escape)
        .unwrap_or_else(|| "null".to_string());
    let mut reasons = Vec::with_capacity(t.fallback_by_reason.len());
    for (k, v) in &t.fallback_by_reason {
        reasons.push(format!("{}: {}", json_escape(k), v));
    }
    let mut samples = Vec::with_capacity(t.fallback_samples.len());
    for s in &t.fallback_samples {
        samples.push(format!(
            "{{\"rule\": {}, \"siteKind\": {}, \"offset\": {}, \"reason\": {}}}",
            json_escape(&s.rule),
            json_escape(s.site_kind.as_str()),
            s.offset,
            json_escape(s.reason.as_str())
        ));
    }
    format!(
        "{{\n    \"matched\": {},\n    \"stepsUsed\": {},\n    \"error\": {},\n    \"dfaAttempts\": {},\n    \"dfaFastSingle\": {},\n    \"dfaFastPure\": {},\n    \"dfaRankedMulti\": {},\n    \"dfaNoMatch\": {},\n    \"vmFallbacks\": {},\n    \"fallbackByReason\": {{{}}},\n    \"fallbackSamples\": [{}]\n  }}",
        report.matched,
        report.steps_used,
        err_json,
        t.dfa_attempts,
        t.dfa_fast_single,
        t.dfa_fast_pure,
        t.dfa_ranked_multi,
        t.dfa_no_match,
        t.vm_fallbacks,
        reasons.join(", "),
        samples.join(", ")
    )
}

/// Result of comparing `CompiledGrammar` against `CompiledGrammar::without_ltm_dfa()`.
#[derive(Debug, Clone)]
pub struct VerifyDfaReport {
    pub parity: bool,
    pub max_depth: usize,
    pub dfa_matched: bool,
    pub vm_matched: bool,
    pub dfa_steps: usize,
    pub vm_steps: usize,
    pub step_delta: i128,
    pub step_reduction_pct: f64,
    pub speedup: f64,
    pub mismatch: Option<String>,
}

fn describe_span_node_diff(dfa: &SpanNode, vm: &SpanNode) -> String {
    let mut stack: Vec<(String, &SpanNode, &SpanNode)> = vec![(String::from("root"), dfa, vm)];
    while let Some((path, a, b)) = stack.pop() {
        if a.rule != b.rule || a.alias != b.alias || a.start != b.start || a.end != b.end {
            return format!(
                "AST node mismatch at {}: DFA=({} alias={:?} {}..{}) vs VM=({} alias={:?} {}..{})",
                path, a.rule, a.alias, a.start, a.end, b.rule, b.alias, b.start, b.end
            );
        }
        if a.captures != b.captures || a.captures_all != b.captures_all {
            return format!(
                "AST captures mismatch at {} (<{}>): DFA={:?} vs VM={:?}",
                path, a.rule, a.captures, b.captures
            );
        }
        if a.children.len() != b.children.len() {
            return format!(
                "AST child count mismatch at {} (<{}>): DFA={} vs VM={}",
                path,
                a.rule,
                a.children.len(),
                b.children.len()
            );
        }
        for i in (0..a.children.len()).rev() {
            stack.push((format!("{}.children[{}]", path, i), &a.children[i], &b.children[i]));
        }
    }
    "AST mismatch".to_string()
}

/// Runs `compiled.parse_spans` vs `compiled.without_ltm_dfa().parse_spans` to
/// verify exact AST/error parity and measure step-budget reduction.
pub fn verify_dfa_parity(
    compiled: &CompiledGrammar,
    start_rule: &str,
    input: &str,
    max_steps: usize,
    max_depth: usize,
) -> VerifyDfaReport {
    let no_dfa = compiled.without_ltm_dfa();
    let opts = GrammarOptions {
        max_depth,
        max_steps,
        ..GrammarOptions::default()
    };

    let mut dfa_budget = max_steps;
    let dfa_res = compiled.parse_spans(start_rule, input, opts, &mut dfa_budget);
    let dfa_steps = max_steps.saturating_sub(dfa_budget);

    let mut vm_budget = max_steps;
    let vm_res = no_dfa.parse_spans(start_rule, input, opts, &mut vm_budget);
    let vm_steps = max_steps.saturating_sub(vm_budget);

    let (parity, mismatch) = match (&dfa_res, &vm_res) {
        (Ok(a), Ok(b)) => {
            if a == b {
                (true, None)
            } else {
                (false, Some(describe_span_node_diff(a, b)))
            }
        }
        (Err(a), Err(b)) => {
            if a == b {
                (true, None)
            } else {
                (
                    false,
                    Some(format!(
                        "ParseError mismatch: DFA=({:?} @{} \"{}\") vs VM=({:?} @{} \"{}\")",
                        a.kind, a.offset, a.message, b.kind, b.offset, b.message
                    )),
                )
            }
        }
        (Ok(a), Err(b)) => (
            false,
            Some(format!(
                "Outcome mismatch: DFA matched <{}> [{}..{}] while VM failed at byte {} ({})",
                a.rule, a.start, a.end, b.offset, b.message
            )),
        ),
        (Err(a), Ok(b)) => (
            false,
            Some(format!(
                "Outcome mismatch: DFA failed at byte {} ({}) while VM matched <{}> [{}..{}]",
                a.offset, a.message, b.rule, b.start, b.end
            )),
        ),
    };

    let step_delta = (vm_steps as i128) - (dfa_steps as i128);
    let step_reduction_pct = if vm_steps > 0 {
        ((vm_steps as f64 - dfa_steps as f64) / vm_steps as f64) * 100.0
    } else {
        0.0
    };
    let speedup = if dfa_steps > 0 {
        vm_steps as f64 / dfa_steps as f64
    } else {
        1.0
    };

    VerifyDfaReport {
        parity,
        max_depth,
        dfa_matched: dfa_res.is_ok(),
        vm_matched: vm_res.is_ok(),
        dfa_steps,
        vm_steps,
        step_delta,
        step_reduction_pct: if step_reduction_pct.is_finite() {
            step_reduction_pct
        } else {
            0.0
        },
        speedup: if speedup.is_finite() { speedup } else { 1.0 },
        mismatch,
    }
}

/// Renders human-readable `--verify-dfa` / `diff-dfa` output.
pub fn render_verify_dfa(report: &VerifyDfaReport) -> String {
    let mut out = String::from("LTM-DFA vs VM Parity Verification:\n");
    let _ = writeln!(
        out,
        "  parity:         {}",
        if report.parity {
            status::green_bold("OK")
        } else {
            status::red_bold("MISMATCH")
        }
    );
    let _ = writeln!(out, "  max_depth:      {}", report.max_depth);
    let _ = writeln!(
        out,
        "  dfa_matched:    {}, vm_matched: {}",
        report.dfa_matched, report.vm_matched
    );
    let _ = writeln!(
        out,
        "  dfa_steps:      {}, vm_steps: {}, delta: {:+} ({:+.2}%, {:.2}x step speedup)",
        report.dfa_steps,
        report.vm_steps,
        report.step_delta,
        report.step_reduction_pct,
        report.speedup
    );
    if let Some(ref diff) = report.mismatch {
        let _ = writeln!(out, "  mismatch:       {}", sanitize_terminal_text(diff));
    }
    out
}

pub fn render_verify_dfa_json_value(report: &VerifyDfaReport) -> String {
    let mismatch_json = report
        .mismatch
        .as_deref()
        .map(json_escape)
        .unwrap_or_else(|| "null".to_string());
    format!(
        "{{\n    \"parity\": {},\n    \"maxDepth\": {},\n    \"dfaMatched\": {},\n    \"vmMatched\": {},\n    \"dfaSteps\": {},\n    \"vmSteps\": {},\n    \"stepDelta\": {},\n    \"stepReductionPct\": {:.2},\n    \"speedup\": {:.4},\n    \"mismatch\": {}\n  }}",
        report.parity,
        report.max_depth,
        report.dfa_matched,
        report.vm_matched,
        report.dfa_steps,
        report.vm_steps,
        report.step_delta,
        report.step_reduction_pct,
        report.speedup,
        mismatch_json
    )
}

pub const DEFAULT_BENCH_ITERS: usize = 100;
pub const MAX_BENCH_ITERS: usize = 100_000;
const MAX_BENCH_PHASE_SECS: u64 = 5;

/// Timing summary from interactive `bench [N]` comparing DFA vs VM execution.
#[derive(Debug, Clone)]
pub struct BenchReport {
    pub requested_iters: usize,
    pub dfa_iters: usize,
    pub vm_iters: usize,
    pub capped_notice: bool,
    pub time_limited: bool,
    pub dfa_min_us: f64,
    pub dfa_median_us: f64,
    pub dfa_p95_us: f64,
    pub vm_min_us: f64,
    pub vm_median_us: f64,
    pub vm_p95_us: f64,
    pub speedup: f64,
    pub dfa_steps: usize,
    pub vm_steps: usize,
}

fn summarize_ns(samples: &mut [u64]) -> (f64, f64, f64) {
    if samples.is_empty() {
        return (0.0, 0.0, 0.0);
    }
    samples.sort_unstable();
    let n = samples.len();
    let min_us = samples[0] as f64 / 1_000.0;
    let median_us = samples[n / 2] as f64 / 1_000.0;
    let p95_idx = ((n - 1).saturating_mul(95)) / 100;
    let p95_us = samples[p95_idx] as f64 / 1_000.0;
    (min_us, median_us, p95_us)
}

/// Runs a bounded microbenchmark of `compiled.parse_spans` vs
/// `compiled.without_ltm_dfa().parse_spans`, capping iterations at
/// [`MAX_BENCH_ITERS`] and each phase wall-clock at 5 seconds.
pub fn run_dfa_benchmark(
    compiled: &CompiledGrammar,
    start_rule: &str,
    input: &str,
    max_steps: usize,
    max_depth: usize,
    requested_iters: usize,
) -> BenchReport {
    let capped_notice = requested_iters > MAX_BENCH_ITERS;
    let iters = requested_iters.clamp(1, MAX_BENCH_ITERS);
    let no_dfa = compiled.without_ltm_dfa();
    let opts = GrammarOptions {
        max_depth,
        max_steps,
        ..GrammarOptions::default()
    };

    // Single warmup pass on each backend to stabilize allocator caches.
    let mut wb = max_steps;
    let _ = compiled.parse_spans(start_rule, input, opts, &mut wb);
    let dfa_steps = max_steps.saturating_sub(wb);
    let mut wb2 = max_steps;
    let _ = no_dfa.parse_spans(start_rule, input, opts, &mut wb2);
    let vm_steps = max_steps.saturating_sub(wb2);

    let phase_cap = Duration::from_secs(MAX_BENCH_PHASE_SECS);
    let mut time_limited = false;

    let mut dfa_ns = Vec::with_capacity(iters.min(1024));
    let dfa_phase_start = Instant::now();
    for i in 0..iters {
        if i > 0 && dfa_phase_start.elapsed() >= phase_cap {
            time_limited = true;
            break;
        }
        let mut budget = max_steps;
        let t0 = Instant::now();
        let _ = compiled.parse_spans(start_rule, input, opts, &mut budget);
        let elapsed = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
        dfa_ns.push(elapsed);
    }

    let vm_target = dfa_ns.len().max(1);
    let mut vm_ns = Vec::with_capacity(vm_target.min(1024));
    let vm_phase_start = Instant::now();
    for i in 0..vm_target {
        if i > 0 && vm_phase_start.elapsed() >= phase_cap {
            time_limited = true;
            break;
        }
        let mut budget = max_steps;
        let t0 = Instant::now();
        let _ = no_dfa.parse_spans(start_rule, input, opts, &mut budget);
        let elapsed = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
        vm_ns.push(elapsed);
    }

    let (dfa_min_us, dfa_median_us, dfa_p95_us) = summarize_ns(&mut dfa_ns);
    let (vm_min_us, vm_median_us, vm_p95_us) = summarize_ns(&mut vm_ns);
    let speedup = if dfa_median_us > 0.0 {
        vm_median_us / dfa_median_us
    } else {
        1.0
    };

    BenchReport {
        requested_iters,
        dfa_iters: dfa_ns.len(),
        vm_iters: vm_ns.len(),
        capped_notice,
        time_limited,
        dfa_min_us,
        dfa_median_us,
        dfa_p95_us,
        vm_min_us,
        vm_median_us,
        vm_p95_us,
        speedup: if speedup.is_finite() { speedup } else { 1.0 },
        dfa_steps,
        vm_steps,
    }
}

pub fn render_bench_report(report: &BenchReport) -> String {
    let mut out = String::from("LTM-DFA vs VM Benchmark:\n");
    if report.capped_notice {
        let _ = writeln!(
            out,
            "  note: requested {} iterations, capped at {}",
            report.requested_iters, MAX_BENCH_ITERS
        );
    }
    if report.time_limited {
        let _ = writeln!(
            out,
            "  note: phase wall-clock cap reached (completed dfa={}, vm={})",
            report.dfa_iters, report.vm_iters
        );
    }
    let _ = writeln!(
        out,
        "  LTM-DFA ({} iters, {} steps/iter): min={:.2} us  median={:.2} us  p95={:.2} us",
        report.dfa_iters,
        report.dfa_steps,
        report.dfa_min_us,
        report.dfa_median_us,
        report.dfa_p95_us
    );
    let _ = writeln!(
        out,
        "  VM-only ({} iters, {} steps/iter): min={:.2} us  median={:.2} us  p95={:.2} us",
        report.vm_iters,
        report.vm_steps,
        report.vm_min_us,
        report.vm_median_us,
        report.vm_p95_us
    );
    let _ = writeln!(out, "  speedup (median): {:.2}x", report.speedup);
    out
}

/// Result of running `--highlight <token-rule>` via `scan_highlights` +
/// `flatten_non_overlapping`.
#[derive(Debug, Clone)]
pub struct HighlightReport {
    pub token_rule: String,
    pub flat_spans: Vec<(RuleId, String, usize, usize)>,
    pub skipped: Vec<(usize, usize)>,
    pub end_offset: usize,
    pub truncated_by: Option<String>,
    pub legend: Vec<(RuleId, String, usize, usize)>,
}

const HIGHLIGHT_PALETTE: &[&str] = &[
    "36",   // cyan
    "32",   // green
    "33",   // yellow
    "35",   // magenta
    "34",   // blue
    "1;36", // bold cyan
    "1;32", // bold green
    "1;33", // bold yellow
    "1;35", // bold magenta
    "1;34", // bold blue
];
const MAX_HIGHLIGHT_PREVIEW_BYTES: usize = 64 * 1024;
const MAX_HIGHLIGHT_TABLE_ROWS: usize = 512;

/// Scans `input` using `compiled.scan_highlights` and flattens overlapping
/// token spans via `flatten_non_overlapping`.
pub fn run_highlight_scan(
    compiled: &CompiledGrammar,
    token_rule: &str,
    input: &str,
    max_steps: usize,
    max_depth: usize,
) -> Result<HighlightReport, String> {
    let Some(tok_id) = compiled.rule_id(token_rule) else {
        return Err(format!(
            "Unknown highlight token rule `{}` in grammar",
            sanitize_terminal_text(token_rule)
        ));
    };
    let mut step_budget = max_steps;
    let opts = GrammarOptions {
        max_depth,
        max_steps,
        ..GrammarOptions::default()
    };
    let scan: FlatScanResult = compiled
        .scan_highlights(
            tok_id,
            input,
            0,
            input.len(),
            SliceContext::full_document(),
            opts,
            &mut step_budget,
        )
        .map_err(|e| {
            format!(
                "Highlight scan failed: {}",
                sanitize_terminal_text(&e.to_string())
            )
        })?;

    let flattened = flatten_non_overlapping(&scan.spans, |rid| Some(rid.0));
    let mut flat_spans = Vec::with_capacity(flattened.len());
    let mut legend_map: BTreeMap<u32, (String, usize, usize)> = BTreeMap::new();
    for (scope_id, range) in flattened {
        let rid = RuleId(scope_id);
        let name = compiled
            .rule_name(rid)
            .map(String::from)
            .unwrap_or_else(|| format!("rule#{}", scope_id));
        let len = range.end.saturating_sub(range.start);
        let entry = legend_map.entry(scope_id).or_insert_with(|| (name.clone(), 0, 0));
        entry.1 = entry.1.saturating_add(1);
        entry.2 = entry.2.saturating_add(len);
        flat_spans.push((rid, name, range.start, range.end));
    }

    let legend: Vec<(RuleId, String, usize, usize)> = legend_map
        .into_iter()
        .map(|(id, (name, count, bytes))| (RuleId(id), name, count, bytes))
        .collect();

    Ok(HighlightReport {
        token_rule: token_rule.to_string(),
        flat_spans,
        skipped: scan.skipped,
        end_offset: scan.end_offset,
        truncated_by: scan.truncated_by.map(|e| e.to_string()),
        legend,
    })
}

/// Renders ANSI-colored token spans (respecting `NO_COLOR` / TTY via `status`),
/// a deterministic rule legend, and skipped gap ranges.
pub fn render_highlight_report(report: &HighlightReport, input: &str) -> String {
    let mut color_by_rule: BTreeMap<u32, &'static str> = BTreeMap::new();
    for (idx, (rid, _, _, _)) in report.legend.iter().enumerate() {
        color_by_rule.insert(rid.0, HIGHLIGHT_PALETTE[idx % HIGHLIGHT_PALETTE.len()]);
    }

    let mut out = format!(
        "Highlight Scan (<{}>, {} span(s), {} skipped gap(s), end_offset={}/{}):\n",
        sanitize_terminal_text(&report.token_rule),
        report.flat_spans.len(),
        report.skipped.len(),
        report.end_offset,
        input.len()
    );
    if let Some(ref trunc) = report.truncated_by {
        let _ = writeln!(out, "  truncated_by: {}", sanitize_terminal_text(trunc));
    }

    // Build ANSI-styled preview in a single O(input + spans) pass (bounded to 64 KiB).
    let preview_limit = clamp_char_boundary(input, input.len().min(MAX_HIGHLIGHT_PREVIEW_BYTES));
    out.push_str("\nHighlighted Input:\n");
    let mut cursor = 0usize;
    let mut skip_cursor = 0usize;
    let emit_gap = |out: &mut String,
                    gap_start: usize,
                    gap_end: usize,
                    skip_cursor: &mut usize| {
        let mut pos = gap_start;
        while pos < gap_end {
            while *skip_cursor < report.skipped.len()
                && (report.skipped[*skip_cursor].1 <= report.skipped[*skip_cursor].0
                    || report.skipped[*skip_cursor].1 <= pos)
            {
                *skip_cursor += 1;
            }
            if let Some(&(ss, se)) = report.skipped.get(*skip_cursor) {
                if ss < gap_end && se > pos {
                    if ss > pos {
                        let a = clamp_char_boundary(input, pos);
                        let b = clamp_char_boundary(input, ss.min(gap_end)).max(a);
                        out.push_str(&status::dimmed(&sanitize_terminal_multiline(&input[a..b])));
                        pos = ss;
                    }
                    let a = clamp_char_boundary(input, pos);
                    let b = clamp_char_boundary(input, se.min(gap_end)).max(a);
                    out.push_str(&status::red_underline_bold(&sanitize_terminal_multiline(
                        &input[a..b],
                    )));
                    pos = se.min(gap_end);
                    continue;
                }
            }
            let a = clamp_char_boundary(input, pos);
            let b = clamp_char_boundary(input, gap_end).max(a);
            out.push_str(&status::dimmed(&sanitize_terminal_multiline(&input[a..b])));
            pos = gap_end;
        }
    };

    for &(rid, _, start, end) in &report.flat_spans {
        if start >= preview_limit {
            break;
        }
        let clamped_end = end.min(preview_limit);
        if start > cursor {
            emit_gap(&mut out, cursor, start, &mut skip_cursor);
        }
        let a = clamp_char_boundary(input, start.max(cursor));
        let b = clamp_char_boundary(input, clamped_end.max(a));
        let text = sanitize_terminal_multiline(&input[a..b]);
        let code = color_by_rule.get(&rid.0).copied().unwrap_or("36");
        out.push_str(&status::style(code, &text));
        cursor = clamped_end.max(cursor);
    }
    if cursor < preview_limit {
        emit_gap(&mut out, cursor, preview_limit, &mut skip_cursor);
    }
    if preview_limit < input.len() {
        let _ = write!(
            out,
            "\n... ({} more byte(s) omitted from preview)",
            input.len() - preview_limit
        );
    }
    out.push('\n');

    out.push_str("\nLegend:\n");
    if report.legend.is_empty() {
        out.push_str("  (no highlighted token spans)\n");
    } else {
        for (rid, name, count, bytes) in &report.legend {
            let code = color_by_rule.get(&rid.0).copied().unwrap_or("36");
            let safe_name = sanitize_terminal_text(name);
            let _ = writeln!(
                out,
                "  {} (id={}, spans={}, bytes={})",
                status::style(code, &format!("<{}>", safe_name)),
                rid.0,
                count,
                bytes
            );
        }
    }

    out.push_str("\nSpans:\n");
    if report.flat_spans.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for (rid, name, start, end) in report.flat_spans.iter().take(MAX_HIGHLIGHT_TABLE_ROWS) {
            let a = clamp_char_boundary(input, *start);
            let b = clamp_char_boundary(input, (*end).max(a));
            let snippet = sanitize_truncated_prefix(&input[a..b], 40);
            let code = color_by_rule.get(&rid.0).copied().unwrap_or("36");
            let _ = writeln!(
                out,
                "  [{}..{}] {} \"{}\"",
                start,
                end,
                status::style(code, &sanitize_terminal_text(name)),
                snippet
            );
        }
        if report.flat_spans.len() > MAX_HIGHLIGHT_TABLE_ROWS {
            let _ = writeln!(
                out,
                "  ... ({} more span(s) omitted)",
                report.flat_spans.len() - MAX_HIGHLIGHT_TABLE_ROWS
            );
        }
    }

    out.push_str("\nSkipped Gaps:\n");
    if report.skipped.is_empty() {
        out.push_str("  (none)\n");
    } else {
        let line_starts = compute_line_starts(input);
        for &(s, e) in report.skipped.iter().take(MAX_HIGHLIGHT_TABLE_ROWS) {
            let a = clamp_char_boundary(input, s);
            let b = clamp_char_boundary(input, e.max(a));
            let (line_no, col_no) = offset_to_line_col(input, &line_starts, a);
            let snippet = sanitize_truncated_prefix(&input[a..b], 40);
            let _ = writeln!(
                out,
                "  [{}..{}] (L{}:C{}) {}",
                s,
                e,
                line_no,
                col_no,
                status::red_underline_bold(&format!("\"{}\"", snippet))
            );
        }
        if report.skipped.len() > MAX_HIGHLIGHT_TABLE_ROWS {
            let _ = writeln!(
                out,
                "  ... ({} more gap(s) omitted)",
                report.skipped.len() - MAX_HIGHLIGHT_TABLE_ROWS
            );
        }
    }
    out
}

pub fn render_highlight_report_json_value(report: &HighlightReport, input: &str) -> String {
    let trunc_json = report
        .truncated_by
        .as_deref()
        .map(json_escape)
        .unwrap_or_else(|| "null".to_string());
    let mut spans_json = Vec::with_capacity(report.flat_spans.len());
    for (rid, name, start, end) in &report.flat_spans {
        let a = clamp_char_boundary(input, *start);
        let b = clamp_char_boundary(input, (*end).max(a));
        spans_json.push(format!(
            "{{\"rule\": {}, \"ruleId\": {}, \"start\": {}, \"end\": {}, \"text\": {}}}",
            json_escape(name),
            rid.0,
            start,
            end,
            json_escape(&input[a..b])
        ));
    }
    let mut skipped_json = Vec::with_capacity(report.skipped.len());
    for &(s, e) in &report.skipped {
        let a = clamp_char_boundary(input, s);
        let b = clamp_char_boundary(input, e.max(a));
        skipped_json.push(format!(
            "{{\"start\": {}, \"end\": {}, \"text\": {}}}",
            s,
            e,
            json_escape(&input[a..b])
        ));
    }
    let mut legend_json = Vec::with_capacity(report.legend.len());
    for (rid, name, count, bytes) in &report.legend {
        legend_json.push(format!(
            "{{\"rule\": {}, \"ruleId\": {}, \"count\": {}, \"bytes\": {}}}",
            json_escape(name),
            rid.0,
            count,
            bytes
        ));
    }
    format!(
        "{{\n    \"tokenRule\": {},\n    \"endOffset\": {},\n    \"truncatedBy\": {},\n    \"spans\": [{}],\n    \"skipped\": [{}],\n    \"legend\": [{}]\n  }}",
        json_escape(&report.token_rule),
        report.end_offset,
        trunc_json,
        spans_json.join(", "),
        skipped_json.join(", "),
        legend_json.join(", ")
    )
}

/// Renders sanitized bytecode disassembly for `rule_name` from `compiled`.
pub fn render_disasm_rule(compiled: &CompiledGrammar, rule_name: &str) -> String {
    match compiled.disassemble_rule(rule_name) {
        Some(raw) => {
            let mut out = String::with_capacity(raw.len());
            for line in raw.lines() {
                out.push_str(&sanitize_terminal_text(line));
                out.push('\n');
            }
            out
        }
        None => format!(
            "  unknown rule `{}` (run `dfa` to list compiled rules)\n",
            sanitize_terminal_text(rule_name)
        ),
    }
}

/// Renders an indented trace tree of matched rules up through `upto_idx`
/// (inclusive), plus live active `Goal` and `Cut` provenance stacks when available.
pub fn render_match_tree_with_provenance(
    input: &str,
    events: &[TraceEvent],
    upto_idx: usize,
    provenance: Option<&EventProvenance>,
) -> String {
    let mut out = String::from("Matched Rules Tree:\n");
    let mut any = false;
    for ev in events.iter().take(upto_idx.saturating_add(1)) {
        if ev.kind == TraceEventKind::Match {
            any = true;
            let indent = "  ".repeat(ev.depth.min(64) + 1);
            let s = clamp_char_boundary(input, ev.offset);
            let e = clamp_char_boundary(input, ev.end.max(s));
            let text = sanitize_truncated_prefix(&input[s..e], 40);
            let _ = writeln!(
                out,
                "{}{} [{}..{}] \"{}\"",
                indent,
                sanitize_terminal_text(&ev.rule),
                ev.offset,
                ev.end,
                text
            );
        }
    }
    if !any {
        out.push_str("  (no rules matched yet)\n");
    }
    if let Some(prov) = provenance {
        if !prov.goals().is_empty() {
            let _ = writeln!(
                out,
                "Active Goals: {}",
                format_active_goals_inline(prov.goals())
            );
        }
        if !prov.cuts().is_empty() {
            let _ = writeln!(
                out,
                "Active Cuts:  {}",
                format_active_cuts_inline(prov.cuts())
            );
        }
    }
    out
}

fn push_trace_json_fields(
    out: &mut String,
    input: &str,
    events: &[TraceEvent],
    matched: bool,
    parse_err: Option<&ParseError>,
    sort: ProfileSort,
) {
    let profile = compute_rule_profile_sorted(events, sort);
    let line_starts = compute_line_starts(input);
    let (fail_off, fail_line, fail_col, fail_rules) =
        analyze_failure(input, &line_starts, events, parse_err);
    let _ = writeln!(out, "  \"matched\": {},", matched);
    let _ = writeln!(out, "  \"eventCount\": {},", events.len());
    let committed = parse_err.is_some_and(|e| e.committed);
    let err_msg_json = match parse_err {
        Some(err) => json_escape(&err.message),
        None => "null".to_string(),
    };
    let _ = write!(
        out,
        "  \"diagnosis\": {{\"offset\": {}, \"line\": {}, \"col\": {}, \"committed\": {}, \"message\": {}, \"rules\": [",
        fail_off,
        fail_line,
        fail_col,
        committed,
        err_msg_json
    );
    for (i, r) in fail_rules.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&json_escape(r));
    }
    out.push_str("]},\n  \"profile\": [\n");
    for (i, (rule, st)) in profile.iter().enumerate() {
        let _ = writeln!(
            out,
            "    {{\"rule\": {}, \"enters\": {}, \"matches\": {}, \"fails\": {}, \"backtracks\": {}, \"stepsExcl\": {}, \"stepsIncl\": {}, \"allocDelta\": {}, \"allocPeak\": {}, \"ltm\": {}, \"conj\": {}, \"goals\": {}, \"cuts\": {}}}{}",
            json_escape(rule),
            st.enters,
            st.matches,
            st.fails,
            st.backtracks,
            st.steps_excl,
            st.steps_incl,
            st.alloc_delta,
            st.alloc_peak,
            st.ltm,
            st.conj,
            st.goals,
            st.cuts,
            if i + 1 < profile.len() { "," } else { "" }
        );
    }
    out.push_str("  ],\n  \"events\": [\n");
    for (i, ev) in events.iter().enumerate() {
        let _ = write!(
            out,
            "    {{\"step\": {}, \"kind\": {}, \"rule\": {}, \"depth\": {}, \"offset\": {}, \"end\": {}, \"stepsUsed\": {}, \"allocBytes\": {}, \"detail\": {}, \"captures\": {{",
            i + 1,
            json_escape(ev.kind.as_str()),
            json_escape(&ev.rule),
            ev.depth,
            ev.offset,
            ev.end,
            ev.steps_used,
            ev.alloc_bytes,
            json_escape(&ev.detail)
        );
        for (ci, (k, v)) in ev.captures.iter().enumerate() {
            if ci > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{}: {}", json_escape(k), json_escape(v));
        }
        let _ = writeln!(
            out,
            "}}}}{}",
            if i + 1 < events.len() { "," } else { "" }
        );
    }
    out.push_str("  ]");
}

/// Renders a zero-dependency machine-readable JSON report for `--json` mode,
/// including structured `ParseError` goal/committed metadata when available.
#[cfg(test)]
pub fn render_json_report_with_error(
    input: &str,
    events: &[TraceEvent],
    matched: bool,
    parse_err: Option<&ParseError>,
) -> String {
    let mut out = String::from("{\n");
    push_trace_json_fields(
        &mut out,
        input,
        events,
        matched,
        parse_err,
        ProfileSort::Backtracks,
    );
    out.push_str("\n}\n");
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

fn parse_profile_sort_cmd(cmd: &str, default_sort: ProfileSort) -> Result<ProfileSort, String> {
    let rest = if cmd == "r" || cmd == "summary" || cmd == "profile" {
        ""
    } else if let Some(s) = cmd.strip_prefix("profile ") {
        s.trim()
    } else if let Some(s) = cmd.strip_prefix("r ") {
        s.trim()
    } else {
        return Err(format!("Invalid profile command `{}`", cmd));
    };
    if rest.is_empty() {
        return Ok(default_sort);
    }
    if let Some(val) = rest.strip_prefix("--sort=") {
        return ProfileSort::parse(val.trim());
    }
    if let Some(val) = rest.strip_prefix("--sort ") {
        return ProfileSort::parse(val.trim());
    }
    if rest == "--sort" {
        return Err(
            "`profile --sort` requires a key (`steps`, `alloc`, `backtracks`, or `calls`)"
                .to_string(),
        );
    }
    ProfileSort::parse(rest)
}

/// Runs the interactive TUI step loop over `events` with optional [`ParseError`]
/// and pre-configured [`DebuggerConfig`] (CLI `--break`, `--break-fail`,
/// `--ignore`), without a compiled grammar handle.
#[cfg(test)]
pub fn run_debugger_loop_with_options<R: BufRead, W: Write>(
    input: &str,
    events: &[TraceEvent],
    matched: bool,
    parse_err: Option<&ParseError>,
    config: DebuggerConfig,
    reader: &mut R,
    writer: &mut W,
) -> io::Result<()> {
    run_debugger_loop_with_grammar(
        None,
        "",
        10_000_000,
        DEFAULT_MAX_RULE_DEPTH,
        input,
        events,
        matched,
        parse_err,
        config,
        reader,
        writer,
    )
}

/// Runs the interactive TUI step loop over `events` backed by a pre-compiled
/// [`CompiledGrammar`] (enabling `dfa`, `why-fallback`, `diff-dfa`, `bench`,
/// and `disasm` without recompiling).
#[allow(clippy::too_many_arguments)]
pub fn run_debugger_loop_with_grammar<R: BufRead, W: Write>(
    compiled: Option<&CompiledGrammar>,
    start_rule: &str,
    max_steps: usize,
    max_depth: usize,
    input: &str,
    events: &[TraceEvent],
    matched: bool,
    parse_err: Option<&ParseError>,
    config: DebuggerConfig,
    reader: &mut R,
    writer: &mut W,
) -> io::Result<()> {
    let stacks = compute_event_stacks(events);
    let provenances = compute_event_provenance(events, &stacks);
    let metrics = TraceMetrics::build(events, &stacks);
    let line_starts = compute_line_starts(input);
    let mut breakpoints: Vec<Breakpoint> = config.breakpoints;
    let mut watchpoints: Vec<Watchpoint> = config.watchpoints;
    let mut next_watch_id: usize = watchpoints.iter().map(|w| w.id).max().unwrap_or(0) + 1;
    let mut ignored: BTreeSet<String> = config.ignored;
    let mut break_on_fail = config.break_on_fail;
    let mut break_on_backtrack = config.break_on_backtrack;
    let mut break_on_goal = config.break_on_goal;
    let default_sort = config.profile_sort;
    let mut mode = StepMode::Stop;
    let mut line = String::new();

    writeln!(
        writer,
        "KikkoScript Grammar Debugger ({} trace events; type `h` for help — [Enter/s] step, [n] next, [u] up, [p] prev, [rf/rb/rg] run-until, [b/bp] break, [watch] watch, [l] context, [g] goals, [w] why, [r] profile, [heatmap] heat, [dfa] dfa, [c] continue, [q] quit)",
        events.len()
    )?;

    let mut idx = 0usize;
    while idx < events.len() {
        let ev = &events[idx];
        let owner = stacks[idx].last().map(String::as_str);
        let hit_bp = breakpoints
            .iter()
            .any(|bp| bp.matches(input, &line_starts, ev, owner));
        let triggered_watches = if !matches!(mode, StepMode::ForceStop) && !watchpoints.is_empty() {
            check_watchpoints(&watchpoints, &metrics, events, idx)
        } else {
            Vec::new()
        };
        let hit_watch = !triggered_watches.is_empty();
        let hit_fail = break_on_fail && is_fail_event(ev);
        let hit_bt = break_on_backtrack && ev.kind == TraceEventKind::Backtrack;
        let hit_goal = break_on_goal && ev.kind == TraceEventKind::Goal;
        let is_ignored = ignored.contains(&ev.rule);

        let should_stop = if matches!(mode, StepMode::ForceStop)
            || hit_bp
            || hit_watch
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

        for (wp_id, wp_desc, prev_val, cur_val) in &triggered_watches {
            writeln!(
                writer,
                "  {}",
                status::cyan_bold(&format!(
                    "[watchpoint #{}] {} transitioned {} -> {} (step {})",
                    wp_id,
                    wp_desc,
                    prev_val,
                    cur_val,
                    idx + 1
                ))
            )?;
        }

        write!(
            writer,
            "{}",
            render_debug_frame_with_provenance(
                input,
                &line_starts,
                ev,
                idx,
                events.len(),
                stacks[idx].as_slice(),
                Some(&provenances[idx]),
            )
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
                    render_failure_diagnosis_with_line_starts(input, &line_starts, events, parse_err)
                )?;
            } else if cmd == "r"
                || cmd == "summary"
                || cmd == "profile"
                || cmd.starts_with("profile ")
                || cmd.starts_with("r ")
            {
                match parse_profile_sort_cmd(cmd, default_sort) {
                    Ok(sort) => {
                        write!(writer, "{}", render_rule_profile_sorted(events, sort))?;
                    }
                    Err(msg) => {
                        writeln!(writer, "  {}", sanitize_terminal_text(&msg))?;
                    }
                }
            } else if cmd == "heatmap" {
                write!(writer, "{}", render_heatmap(input, events))?;
            } else if cmd == "dfa" || cmd.starts_with("dfa ") {
                if let Some(g) = compiled {
                    let filter = cmd.strip_prefix("dfa").map(str::trim).filter(|s| !s.is_empty());
                    write!(writer, "{}", render_dfa_report(g, filter))?;
                } else {
                    writeln!(writer, "  compiled grammar unavailable in trace-only mode")?;
                }
            } else if cmd == "why-fallback" {
                if let Some(g) = compiled {
                    match run_explain_dfa(g, start_rule, input, max_steps, max_depth) {
                        Ok(rep) => write!(writer, "{}", render_explain_dfa(&rep, input))?,
                        Err(msg) => writeln!(writer, "  {}", sanitize_terminal_text(&msg))?,
                    }
                } else {
                    writeln!(writer, "  compiled grammar unavailable in trace-only mode")?;
                }
            } else if cmd == "diff-dfa" {
                if let Some(g) = compiled {
                    let rep = verify_dfa_parity(g, start_rule, input, max_steps, max_depth);
                    write!(writer, "{}", render_verify_dfa(&rep))?;
                } else {
                    writeln!(writer, "  compiled grammar unavailable in trace-only mode")?;
                }
            } else if cmd == "bench" || cmd.starts_with("bench ") {
                if let Some(g) = compiled {
                    let arg = cmd.strip_prefix("bench").map(str::trim).unwrap_or("");
                    let iters_res = if arg.is_empty() {
                        Ok(DEFAULT_BENCH_ITERS)
                    } else {
                        match arg.parse::<usize>() {
                            Ok(n) if n >= 1 => Ok(n),
                            _ => Err(format!(
                                "invalid bench iteration count `{}` (expected integer >= 1)",
                                arg
                            )),
                        }
                    };
                    match iters_res {
                        Ok(n) => {
                            let rep =
                                run_dfa_benchmark(g, start_rule, input, max_steps, max_depth, n);
                            write!(writer, "{}", render_bench_report(&rep))?;
                        }
                        Err(msg) => writeln!(writer, "  {}", sanitize_terminal_text(&msg))?,
                    }
                } else {
                    writeln!(writer, "  compiled grammar unavailable in trace-only mode")?;
                }
            } else if cmd == "disasm" || cmd.starts_with("disasm ") {
                if let Some(g) = compiled {
                    let arg = cmd.strip_prefix("disasm").map(str::trim).unwrap_or("");
                    let target = if arg.is_empty() {
                        stacks[idx]
                            .last()
                            .map(String::as_str)
                            .unwrap_or(start_rule)
                    } else {
                        arg
                    };
                    if target.is_empty() {
                        writeln!(writer, "  expected rule name after `disasm`")?;
                    } else {
                        write!(writer, "{}", render_disasm_rule(g, target))?;
                    }
                } else {
                    writeln!(writer, "  compiled grammar unavailable in trace-only mode")?;
                }
            } else if cmd == "t" || cmd == "tree" || cmd == "trace" {
                write!(
                    writer,
                    "{}",
                    render_match_tree_with_provenance(input, events, idx, Some(&provenances[idx]))
                )?;
            } else if cmd == "l" || cmd == "list" || cmd == "context" {
                write!(
                    writer,
                    "{}",
                    render_multiline_context_with_line_starts(input, &line_starts, ev)
                )?;
            } else if cmd == "g" || cmd == "goals" {
                write!(
                    writer,
                    "{}",
                    render_goal_events_with_provenance(events, idx, Some(&provenances[idx]))
                )?;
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
                writeln!(
                    writer,
                    "  metrics:         steps_used={}, alloc_bytes={}, furthest_pos={}",
                    ev.steps_used,
                    ev.alloc_bytes,
                    metrics.furthest_pos_at(idx)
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
                    "  active goals:    {}",
                    if provenances[idx].goals().is_empty() {
                        "(none)".to_string()
                    } else {
                        format_active_goals_inline(provenances[idx].goals())
                    }
                )?;
                writeln!(
                    writer,
                    "  active cuts:     {}",
                    if provenances[idx].cuts().is_empty() {
                        "(none)".to_string()
                    } else {
                        format_active_cuts_inline(provenances[idx].cuts())
                    }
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
                if !watchpoints.is_empty() {
                    let wps: Vec<String> = watchpoints
                        .iter()
                        .map(|wp| format!("#{} {}", wp.id, wp.describe()))
                        .collect();
                    writeln!(writer, "  watchpoints:     {}", wps.join(", "))?;
                }
                if !ignored.is_empty() {
                    let ign: Vec<String> = ignored
                        .iter()
                        .map(|r| sanitize_terminal_text(r))
                        .collect();
                    writeln!(writer, "  ignored:         {}", ign.join(", "))?;
                }
            } else if cmd == "watch" || cmd == "watch list" || cmd == "watchpoints" {
                if watchpoints.is_empty() {
                    writeln!(writer, "  no watchpoints set")?;
                } else {
                    for wp in &watchpoints {
                        let cur = metrics.value_at(&wp.metric, events, idx);
                        writeln!(writer, "  #{} {} (current={})", wp.id, wp.describe(), cur)?;
                    }
                }
            } else if cmd == "watch rm" || cmd == "watch clear" {
                let cleared = watchpoints.len();
                watchpoints.clear();
                writeln!(writer, "  cleared {} watchpoint(s)", cleared)?;
            } else if let Some(target) = cmd.strip_prefix("watch rm ") {
                let t = target.trim();
                let num_str = t.strip_prefix('#').unwrap_or(t);
                match num_str.parse::<usize>() {
                    Ok(id) => {
                        if let Some(pos) = watchpoints.iter().position(|w| w.id == id) {
                            let removed = watchpoints.remove(pos);
                            writeln!(
                                writer,
                                "  watchpoint #{} removed: `{}`",
                                removed.id,
                                removed.describe()
                            )?;
                        } else {
                            writeln!(writer, "  no watchpoint with id #{}", id)?;
                        }
                    }
                    Err(_) => {
                        writeln!(
                            writer,
                            "  invalid watchpoint id `{}`",
                            sanitize_terminal_text(t)
                        )?;
                    }
                }
            } else if let Some(spec) = cmd.strip_prefix("watch ") {
                match parse_watchpoint_spec(next_watch_id, spec) {
                    Ok(wp) => {
                        let desc = wp.describe();
                        let wid = wp.id;
                        next_watch_id = next_watch_id.saturating_add(1);
                        watchpoints.push(wp);
                        writeln!(writer, "  watchpoint #{} set: `{}`", wid, desc)?;
                    }
                    Err(msg) => {
                        writeln!(writer, "  {}", sanitize_terminal_text(&msg))?;
                    }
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
            render_failure_diagnosis_with_line_starts(input, &line_starts, events, parse_err)
        )?;
    }
    write!(writer, "{}", render_rule_profile_sorted(events, default_sort))?;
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
                        cache_dir: None,
                        key_base_policy: crate::deps::KeyBasePolicy::Strict,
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
            sanitize_terminal_text(&val.format_preview(128))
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
                    sanitize_terminal_text(name),
                    sanitize_terminal_text(&other.format_preview(128))
                ));
            }
        }
    }
    Ok(rules)
}

const MAX_DEBUG_GRAMMAR_COMPILE_BYTES: usize = 64 * 1024 * 1024;

fn compile_grammar_data(
    grammar_val: &Data,
    compile_budget: usize,
) -> Result<CompiledGrammar, String> {
    compile_grammar_data_bounded(grammar_val, compile_budget, MAX_DEBUG_GRAMMAR_COMPILE_BYTES)
}

fn compile_grammar_data_bounded(
    grammar_val: &Data,
    compile_budget: usize,
    max_alloc_bytes: usize,
) -> Result<CompiledGrammar, String> {
    let rules = extract_grammar_rules(grammar_val)?;
    let mut budget = compile_budget.max(5_000_000);
    CompiledGrammar::compile_budgeted_bounded(rules, &mut budget, max_alloc_bytes).map_err(|e| {
        format!(
            "Failed to compile grammar: {}",
            sanitize_terminal_text(&e.to_string())
        )
    })
}

fn trace_compiled_grammar(
    compiled: &CompiledGrammar,
    start_rule: &str,
    input: &str,
    max_steps: usize,
    max_depth: usize,
) -> (bool, Option<ParseError>, Vec<TraceEvent>) {
    let mut step_budget = max_steps;
    let opts = GrammarOptions {
        max_depth,
        max_steps,
        ..GrammarOptions::default()
    };
    let (res, events) =
        compiled.parse_spans_traced(start_rule, input, opts, &mut step_budget, true);
    match res {
        Ok(_) => (true, None, events),
        Err(err) => (false, Some(*err), events),
    }
}

/// Evaluates `file` inside a resource-bounded `Host` (no ambient OS/shell/IO)
/// to obtain the grammar record, compiles it ONCE via
/// [`CompiledGrammar::compile_budgeted_bounded`], and dispatches either non-interactive
/// report modes (`--dfa-report`, `--explain-dfa`, `--verify-dfa`, `--flamegraph`,
/// `--highlight`, `--why`, `--profile`, `--trace`, `--json`) or the interactive
/// `@jnthn`-style TUI step debugger.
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
        watchpoints: Vec::new(),
        ignored: opts.ignores.iter().cloned().collect(),
        break_on_fail: opts.break_fail,
        break_on_backtrack: false,
        break_on_goal: false,
        profile_sort: opts.sort,
    };

    let has_v2_report = opts.dfa_report
        || opts.explain_dfa
        || opts.verify_dfa
        || opts.flamegraph
        || opts.highlight.is_some();
    let has_any_report = has_v2_report || opts.why || opts.profile || opts.trace || opts.json;
    let static_only = opts.dfa_report
        && !opts.why
        && !opts.profile
        && !opts.trace
        && !opts.explain_dfa
        && !opts.verify_dfa
        && !opts.flamegraph
        && opts.highlight.is_none();

    let module = load_debug_grammar_module(&opts.path, &opts.grammar_expr)
        .map_err(|e| sanitize_terminal_text(&e))?;
    let input = if opts.input.is_some() || opts.input_file.is_some() {
        load_input_text(&opts).map_err(|e| sanitize_terminal_text(&e))?
    } else if static_only {
        String::new()
    } else {
        load_input_text(&opts).map_err(|e| sanitize_terminal_text(&e))?
    };

    let max_steps = opts.max_steps.unwrap_or(10_000_000);
    let max_depth = opts.max_depth.unwrap_or(DEFAULT_MAX_RULE_DEPTH);
    let mut host = Host::sandbox(max_steps.max(10_000_000))
        .with_macros(false)
        .with_memory_budget(64 * 1024 * 1024)
        .with_max_frames(1024);
    let bytecode = host
        .compile_module_bytecode(&module)
        .map_err(|e| sanitize_terminal_text(&e.to_string()))?;
    let grammar_val = host
        .run_bytecode(bytecode)
        .map_err(|e| sanitize_terminal_text(&e.to_string()))?;
    let compiled = compile_grammar_data(&grammar_val, max_steps)?;

    if opts.json {
        let include_trace_fields = !has_v2_report || opts.why || opts.profile || opts.trace;
        let need_trace = include_trace_fields || opts.flamegraph;
        let trace_res = if need_trace {
            Some(trace_compiled_grammar(
                &compiled,
                &opts.start_rule,
                &input,
                max_steps,
                max_depth,
            ))
        } else {
            None
        };

        let mut sections: Vec<String> = Vec::new();
        if include_trace_fields {
            if let Some((matched, ref parse_err, ref events)) = trace_res {
                let mut trace_block = String::new();
                push_trace_json_fields(
                    &mut trace_block,
                    &input,
                    events,
                    matched,
                    parse_err.as_ref(),
                    opts.sort,
                );
                sections.push(trace_block);
            }
        }
        if opts.dfa_report {
            sections.push(format!(
                "  \"dfaReport\": {}",
                render_dfa_report_json_value(&compiled)
            ));
        }
        if opts.explain_dfa {
            let explain =
                run_explain_dfa(&compiled, &opts.start_rule, &input, max_steps, max_depth)?;
            sections.push(format!(
                "  \"explainDfa\": {}",
                render_explain_dfa_json_value(&explain)
            ));
        }
        let mut verify_err: Option<String> = None;
        if opts.verify_dfa {
            let verify =
                verify_dfa_parity(&compiled, &opts.start_rule, &input, max_steps, max_depth);
            if !verify.parity {
                verify_err = Some(format!(
                    "LTM-DFA parity verification failed: {}",
                    sanitize_terminal_text(
                        verify
                            .mismatch
                            .as_deref()
                            .unwrap_or("DFA and VM results differ")
                    )
                ));
            }
            sections.push(format!(
                "  \"verifyDfa\": {}",
                render_verify_dfa_json_value(&verify)
            ));
        }
        if opts.flamegraph {
            if let Some((_, _, ref events)) = trace_res {
                let stacks = compute_flamegraph_stacks(events);
                let mut fg = String::from("  \"flamegraph\": [");
                for (i, (stack, steps)) in stacks.iter().enumerate() {
                    if i > 0 {
                        fg.push_str(", ");
                    }
                    let _ = write!(
                        fg,
                        "{{\"stack\": {}, \"steps\": {}}}",
                        json_escape(stack),
                        steps
                    );
                }
                fg.push(']');
                sections.push(fg);
            }
        }
        if let Some(ref tok_rule) = opts.highlight {
            let hl = run_highlight_scan(&compiled, tok_rule, &input, max_steps, max_depth)?;
            sections.push(format!(
                "  \"highlight\": {}",
                render_highlight_report_json_value(&hl, &input)
            ));
        }
        println!("{{\n{}\n}}", sections.join(",\n"));
        if let Some(err) = verify_err {
            return Err(err);
        }
        return Ok(());
    }

    if has_any_report {
        let need_trace = opts.why || opts.profile || opts.trace || opts.flamegraph;
        let trace_res = if need_trace {
            Some(trace_compiled_grammar(
                &compiled,
                &opts.start_rule,
                &input,
                max_steps,
                max_depth,
            ))
        } else {
            None
        };
        let mut verify_err: Option<String> = None;

        if opts.dfa_report {
            print!("{}", render_dfa_report(&compiled, None));
        }
        if opts.explain_dfa {
            let explain =
                run_explain_dfa(&compiled, &opts.start_rule, &input, max_steps, max_depth)?;
            print!("{}", render_explain_dfa(&explain, &input));
        }
        if opts.verify_dfa {
            let verify =
                verify_dfa_parity(&compiled, &opts.start_rule, &input, max_steps, max_depth);
            print!("{}", render_verify_dfa(&verify));
            if !verify.parity {
                verify_err = Some(format!(
                    "LTM-DFA parity verification failed: {}",
                    sanitize_terminal_text(
                        verify
                            .mismatch
                            .as_deref()
                            .unwrap_or("DFA and VM results differ")
                    )
                ));
            }
        }
        if let Some(ref tok_rule) = opts.highlight {
            let hl = run_highlight_scan(&compiled, tok_rule, &input, max_steps, max_depth)?;
            print!("{}", render_highlight_report(&hl, &input));
        }
        if let Some((_, ref parse_err, ref events)) = trace_res {
            if opts.trace {
                let stacks = compute_event_stacks(events);
                let provenances = compute_event_provenance(events, &stacks);
                let line_starts = compute_line_starts(&input);
                for (idx, ev) in events.iter().enumerate() {
                    print!(
                        "{}",
                        render_debug_frame_with_provenance(
                            &input,
                            &line_starts,
                            ev,
                            idx,
                            events.len(),
                            stacks[idx].as_slice(),
                            Some(&provenances[idx]),
                        )
                    );
                }
            }
            if opts.why {
                print!(
                    "{}",
                    render_failure_diagnosis_with_error(&input, events, parse_err.as_ref())
                );
            }
            if opts.profile {
                print!("{}", render_rule_profile_sorted(events, opts.sort));
            }
            if opts.flamegraph {
                print!("{}", render_flamegraph(events));
            }
        }
        if let Some(err) = verify_err {
            return Err(err);
        }
        return Ok(());
    }

    let (matched, parse_err, events) =
        trace_compiled_grammar(&compiled, &opts.start_rule, &input, max_steps, max_depth);
    let stdin = io::stdin();
    let mut reader = stdin.lock();
    let mut stdout = io::stdout();
    run_debugger_loop_with_grammar(
        Some(&compiled),
        &opts.start_rule,
        max_steps,
        max_depth,
        &input,
        &events,
        matched,
        parse_err.as_ref(),
        config,
        &mut reader,
        &mut stdout,
    )
    .map_err(|e| {
        format!(
            "Debugger I/O error: {}",
            sanitize_terminal_text(&e.to_string())
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn compile_test_grammar(grammar_src: &str) -> CompiledGrammar {
        let grammar_val = Host::sandbox(5_000_000).eval_str(grammar_src).unwrap();
        compile_grammar_data(&grammar_val, 10_000_000).unwrap()
    }

    fn run_trace(grammar_src: &str, start_rule: &str, input: &str) -> (bool, Vec<TraceEvent>) {
        let (matched, _, events) = run_trace_full(grammar_src, start_rule, input);
        (matched, events)
    }

    fn run_trace_full(
        grammar_src: &str,
        start_rule: &str,
        input: &str,
    ) -> (bool, Option<ParseError>, Vec<TraceEvent>) {
        let compiled = compile_test_grammar(grammar_src);
        trace_compiled_grammar(&compiled, start_rule, input, 10_000_000, DEFAULT_MAX_RULE_DEPTH)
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
                steps_used: 0,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "child".into(),
                depth: 1,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 5,
                alloc_bytes: 64,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "child".into(),
                depth: 1,
                offset: 0,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 15,
                alloc_bytes: 128,
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "sibling".into(),
                depth: 0,
                offset: 1,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 20,
                alloc_bytes: 160,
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
            steps_used: 42,
            alloc_bytes: 256,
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
                steps_used: 0,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "ws".into(),
                depth: 1,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 2,
                alloc_bytes: 32,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "ws".into(),
                depth: 1,
                offset: 0,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 5,
                alloc_bytes: 64,
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "item".into(),
                depth: 1,
                offset: 1,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 8,
                alloc_bytes: 96,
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
            steps_used: 1,
            alloc_bytes: 16,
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
                steps_used: 10,
                alloc_bytes: 64,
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

    #[test]
    fn wave12c_dfa_report_compiled_and_rejected_sites_and_json() {
        let src = r#"
grammar DfaDemo do
    flags #{:a}
    rule top { <tok>+ }
    proto token tok { <*> }
    multi token tok:sym<let> { <sym> >> }
    multi token tok:sym<loop> { <sym> >> }
    multi token tok:sym<num> { <digit>+ }
    multi token tok:sym<ident> { <alpha + [_]> <alnum + [_]>* }
    rule rejected_cut { 'a' :: 'b' | 'c' 'd' }
end
DfaDemo
"#;
        let compiled = compile_test_grammar(src);
        let full = render_dfa_report(&compiled, None);
        assert!(
            full.contains("Compiled Grammar LTM-DFA Report:"),
            "got:\n{}",
            full
        );
        assert!(full.contains("COMPILED"), "expected compiled DFA site, got:\n{}", full);
        assert!(full.contains("dfa_id="), "got:\n{}", full);
        assert!(full.contains("states="), "got:\n{}", full);
        assert!(full.contains("classes="), "got:\n{}", full);
        assert!(full.contains("heap_bytes="), "got:\n{}", full);
        assert!(full.contains("right-wb"), "expected decoded guard mask, got:\n{}", full);
        assert!(full.contains("REJECTED"), "expected rejected DFA site, got:\n{}", full);
        assert!(
            full.contains("cut barrier"),
            "expected HasCut reject reason, got:\n{}",
            full
        );
        assert!(full.contains("first_set:"), "got:\n{}", full);

        let filtered = render_dfa_report(&compiled, Some("rejected_cut"));
        assert!(filtered.contains("rejected_cut"), "got:\n{}", filtered);
        assert!(!filtered.contains("proto_candidates:"), "got:\n{}", filtered);

        let missing = render_dfa_report(&compiled, Some("nonexistent_rule"));
        assert!(missing.contains("no compiled rule named"), "got:\n{}", missing);

        let json_str = format!("{{\"dfaReport\": {}}}", render_dfa_report_json_value(&compiled));
        kikkoscript::json::parse_strict(&json_str)
            .expect("dfaReport JSON must be valid strict RFC 8259 JSON");
        assert!(json_str.contains("\"status\": \"compiled\""));
        assert!(json_str.contains("\"status\": \"rejected\""));
    }

    #[test]
    fn wave12c_explain_dfa_verify_dfa_bench_and_disasm() {
        let src = r#"
grammar Lang do
    flags #{:a}
    rule top { ^ <item>+ $ }
    rule item { <tok> | <cut_alt> }
    proto token tok { <*> }
    multi token tok:sym<let> { <sym> >> }
    multi token tok:sym<ident> { <alpha + [_]> <alnum + [_]>* }
    multi token tok:sym<num> { <digit>+ }
    rule cut_alt { '#' :: <digit>+ | '@' <digit>+ }
end
Lang
"#;
        let compiled = compile_test_grammar(src);
        let input = "let foo 123 #99 let bar 456";

        // 1. Telemetry (`why-fallback` / `--explain-dfa`).
        let explain =
            run_explain_dfa(&compiled, "top", input, 10_000_000, DEFAULT_MAX_RULE_DEPTH).unwrap();
        assert!(explain.matched);
        assert!(explain.telemetry.dfa_attempts >= 1);
        let explain_text = render_explain_dfa(&explain, input);
        assert!(explain_text.contains("LTM-DFA Runtime Telemetry"), "got:\n{}", explain_text);
        assert!(explain_text.contains("dfa_attempts:"), "got:\n{}", explain_text);
        assert!(explain_text.contains("Fallback Attribution by Reason:"), "got:\n{}", explain_text);
        // `cut_alt` has no DFA, so we expect `no-dfa-for-site` fallback attribution.
        assert!(
            explain_text.contains("no-dfa-for-site") || explain.telemetry.vm_fallbacks >= 1,
            "expected VM fallback attribution on rejected site, got:\n{}",
            explain_text
        );
        let explain_json = format!(
            "{{\"explainDfa\": {}}}",
            render_explain_dfa_json_value(&explain)
        );
        kikkoscript::json::parse_strict(&explain_json)
            .expect("explainDfa JSON must be valid strict JSON");

        // 2. Parity verification (`diff-dfa` / `--verify-dfa`).
        let verify = verify_dfa_parity(&compiled, "top", input, 10_000_000, DEFAULT_MAX_RULE_DEPTH);
        assert!(verify.parity, "DFA vs VM mismatch: {:?}", verify.mismatch);
        assert!(verify.dfa_matched && verify.vm_matched);
        let verify_text = render_verify_dfa(&verify);
        assert!(verify_text.contains("PARITY") || verify_text.contains("OK"), "got:\n{}", verify_text);
        assert!(verify_text.contains("dfa_steps:"), "got:\n{}", verify_text);
        let verify_json = format!(
            "{{\"verifyDfa\": {}}}",
            render_verify_dfa_json_value(&verify)
        );
        kikkoscript::json::parse_strict(&verify_json)
            .expect("verifyDfa JSON must be valid strict JSON");

        // 3. Benchmark (`bench [N]`) with iteration cap check.
        let bench =
            run_dfa_benchmark(&compiled, "top", input, 10_000_000, DEFAULT_MAX_RULE_DEPTH, 10);
        assert_eq!(bench.dfa_iters, 10);
        assert_eq!(bench.vm_iters, 10);
        assert!(!bench.capped_notice);
        let bench_text = render_bench_report(&bench);
        assert!(bench_text.contains("LTM-DFA vs VM Benchmark:"), "got:\n{}", bench_text);
        assert!(bench_text.contains("median="), "got:\n{}", bench_text);
        assert!(bench_text.contains("p95="), "got:\n{}", bench_text);

        // 4. Disassembly (`disasm <rule>`).
        let dis = render_disasm_rule(&compiled, "tok");
        assert!(dis.contains("rule <tok>"), "got:\n{}", dis);
        assert!(dis.contains('@'), "expected bytecode PC markers, got:\n{}", dis);
        let dis_missing = render_disasm_rule(&compiled, "no_such_rule");
        assert!(dis_missing.contains("unknown rule"), "got:\n{}", dis_missing);
    }

    #[test]
    fn wave12c_profile_sorting_flamegraph_and_heatmap() {
        let events = vec![
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "top".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 0,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "heavy_steps".into(),
                depth: 1,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 10,
                alloc_bytes: 100,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "heavy_steps".into(),
                depth: 1,
                offset: 0,
                end: 3,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 210,
                alloc_bytes: 200,
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "heavy_alloc".into(),
                depth: 1,
                offset: 3,
                end: 3,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 220,
                alloc_bytes: 250,
            },
            TraceEvent {
                kind: TraceEventKind::Backtrack,
                rule: "<quant>".into(),
                depth: 1,
                offset: 4,
                end: 4,
                detail: "retry".into(),
                captures: BTreeMap::new(),
                steps_used: 245,
                alloc_bytes: 1250,
            },
            TraceEvent {
                kind: TraceEventKind::Backtrack,
                rule: "<quant>".into(),
                depth: 1,
                offset: 4,
                end: 4,
                detail: "retry".into(),
                captures: BTreeMap::new(),
                steps_used: 260,
                alloc_bytes: 2250,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "heavy_alloc".into(),
                depth: 1,
                offset: 3,
                end: 6,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 270,
                alloc_bytes: 2350,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "top".into(),
                depth: 0,
                offset: 0,
                end: 6,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 280,
                alloc_bytes: 2400,
            },
        ];

        // Sort by steps: `heavy_steps` has 200 exclusive steps (top has 30 excl, 280 incl).
        let by_steps = compute_rule_profile_sorted(&events, ProfileSort::Steps);
        assert_eq!(by_steps[0].0, "heavy_steps");
        assert_eq!(by_steps[0].1.steps_excl, 200);
        assert_eq!(by_steps[0].1.steps_incl, 200);
        let top_stats = by_steps.iter().find(|(r, _)| r == "top").unwrap().1.clone();
        assert_eq!(top_stats.steps_excl, 30);
        assert_eq!(top_stats.steps_incl, 280);

        // Sort by alloc: `heavy_alloc` allocated 2100 delta bytes (peak 2350).
        let by_alloc = compute_rule_profile_sorted(&events, ProfileSort::Alloc);
        assert_eq!(by_alloc[0].0, "heavy_alloc");
        assert_eq!(by_alloc[0].1.alloc_delta, 2100);
        assert_eq!(by_alloc[0].1.alloc_peak, 2350);

        // Sort by backtracks: `heavy_alloc` has 2 backtracks.
        let by_bt = compute_rule_profile_sorted(&events, ProfileSort::Backtracks);
        assert_eq!(by_bt[0].0, "heavy_alloc");
        assert_eq!(by_bt[0].1.backtracks, 2);

        // Folded stack flamegraph matches exact exclusive step deltas.
        let fg = render_flamegraph(&events);
        assert!(fg.contains("top 30\n"), "got:\n{}", fg);
        assert!(fg.contains("top;heavy_steps 200\n"), "got:\n{}", fg);
        assert!(fg.contains("top;heavy_alloc 50\n"), "got:\n{}", fg);

        // Heatmap highlights byte 4 backtrack hotspot cleanly.
        let heat = render_heatmap("abcdef", &events);
        assert!(heat.contains("Input Backtrack & Step Heatmap"), "got:\n{}", heat);
        assert!(heat.contains("backtracks=2"), "got:\n{}", heat);
        assert!(heat.contains("(L1:C5)"), "expected line 1 col 5 for byte 4, got:\n{}", heat);

        // Heatmap output remains strictly bounded on a large 64 KiB input.
        let huge = "a".repeat(65_536);
        let heat_huge = render_heatmap(&huge, &events);
        assert!(heat_huge.len() < 16_384, "heatmap must stay bounded, len={}", heat_huge.len());
    }

    #[test]
    fn wave12c_live_goal_and_cut_provenance_stacks_and_watchpoints() {
        let src = r#"
grammar Lang do
    rule top { ^ <stmt>+ $ }
    rule stmt { <kw-let> | <paren> }
    rule kw-let { [ <ident> & 'let' ] :: <ident> '=' <digit>+ }
    rule paren { '(' ~ ')' <ident>+ }
end
Lang
"#;
        let compiled = compile_test_grammar(src);
        let input = "let x = 1\n( foo bar";
        let (matched, parse_err, events) =
            trace_compiled_grammar(&compiled, "top", input, 10_000_000, DEFAULT_MAX_RULE_DEPTH);
        assert!(!matched);

        let stacks = compute_event_stacks(&events);
        let provs = compute_event_provenance(&events, &stacks);
        assert_eq!(provs.len(), events.len());

        // Cut provenance must record CutAlt (::) inside `kw-let`.
        let cut_idx = events
            .iter()
            .position(|e| e.kind == TraceEventKind::Cut)
            .expect("expected cut event");
        assert!(
            provs[cut_idx]
                .cuts()
                .iter()
                .any(|c| c.kind == CutKind::CutAlt && c.rule == "kw-let"),
            "expected active CutAlt on kw-let, got {:?}",
            provs[cut_idx].cuts()
        );

        // Goal provenance must record open '(' ~ ')' inside `paren` while parsing inside parens.
        let goal_open_idx = events
            .iter()
            .position(|e| e.kind == TraceEventKind::Goal && e.detail.starts_with("open "))
            .expect("expected goal open event");
        assert!(
            provs[goal_open_idx]
                .goals()
                .iter()
                .any(|g| g.rule == "paren" && g.label.contains("')'")),
            "expected active open goal on paren, got {:?}",
            provs[goal_open_idx].goals()
        );

        // Watchpoint parsing covers all metrics and operators.
        let wp_pos = parse_watchpoint_spec(1, "furthest_pos >= 10").unwrap();
        assert_eq!(wp_pos.metric, WatchMetric::FurthestPos);
        assert_eq!(wp_pos.threshold, Some((BreakCmp::Ge, 10)));
        let wp_alloc = parse_watchpoint_spec(2, "alloc_used >= 256").unwrap();
        assert_eq!(wp_alloc.metric, WatchMetric::AllocUsed);
        let wp_steps = parse_watchpoint_spec(3, "steps_used >= 5").unwrap();
        assert_eq!(wp_steps.metric, WatchMetric::StepsUsed);
        let wp_bt = parse_watchpoint_spec(4, "backtracks item >= 2").unwrap();
        assert_eq!(
            wp_bt.metric,
            WatchMetric::Backtracks {
                rule: Some("item".into())
            }
        );
        assert!(parse_watchpoint_spec(5, "unknown_metric").is_err());

        // End-to-end interactive REPL testing watchpoints, live goals/cuts in i/g/t,
        // dfa, why-fallback, diff-dfa, bench, profile --sort, heatmap, disasm, and help.
        let script = concat!(
            "watch furthest_pos >= 10\n",
            "watch steps_used >= 5\n",
            "watch list\n",
            "c\n",
            "i\n",
            "watch rm 2\n",
            "rg\n",
            "i\n",
            "g\n",
            "t\n",
            "dfa\n",
            "why-fallback\n",
            "diff-dfa\n",
            "bench 3\n",
            "profile --sort steps\n",
            "profile --sort alloc\n",
            "heatmap\n",
            "disasm paren\n",
            "h\n",
            "q\n"
        );
        let mut reader = io::Cursor::new(script.as_bytes());
        let mut out = Vec::new();
        run_debugger_loop_with_grammar(
            Some(&compiled),
            "top",
            10_000_000,
            DEFAULT_MAX_RULE_DEPTH,
            input,
            &events,
            matched,
            parse_err.as_ref(),
            DebuggerConfig::default(),
            &mut reader,
            &mut out,
        )
        .unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(rendered.contains("watchpoint #1 set: `furthest_pos >= 10`"), "got:\n{}", rendered);
        assert!(rendered.contains("[watchpoint #2] steps_used >= 5 transitioned"), "got:\n{}", rendered);
        assert!(rendered.contains("watchpoint #2 removed"), "got:\n{}", rendered);
        assert!(rendered.contains("active goals:"), "got:\n{}", rendered);
        assert!(rendered.contains("active cuts:"), "got:\n{}", rendered);
        assert!(rendered.contains("Active Open Goals:"), "got:\n{}", rendered);
        assert!(rendered.contains("Compiled Grammar LTM-DFA Report:"), "got:\n{}", rendered);
        assert!(rendered.contains("LTM-DFA Runtime Telemetry"), "got:\n{}", rendered);
        assert!(rendered.contains("LTM-DFA vs VM Parity Verification:"), "got:\n{}", rendered);
        assert!(rendered.contains("LTM-DFA vs VM Benchmark:"), "got:\n{}", rendered);
        assert!(rendered.contains("[sort: steps]"), "got:\n{}", rendered);
        assert!(rendered.contains("[sort: alloc]"), "got:\n{}", rendered);
        assert!(rendered.contains("Input Backtrack & Step Heatmap"), "got:\n{}", rendered);
        assert!(rendered.contains("rule <paren>"), "got:\n{}", rendered);
    }

    #[test]
    fn wave12c_watchpoint_triggers_on_rule_backtracks_and_alloc() {
        let events = vec![
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "top".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 0,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "expr".into(),
                depth: 1,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 10,
                alloc_bytes: 128,
            },
            TraceEvent {
                kind: TraceEventKind::Backtrack,
                rule: "<quant>".into(),
                depth: 1,
                offset: 1,
                end: 1,
                detail: "retry".into(),
                captures: BTreeMap::new(),
                steps_used: 25,
                alloc_bytes: 512,
            },
            TraceEvent {
                kind: TraceEventKind::Backtrack,
                rule: "<quant>".into(),
                depth: 1,
                offset: 1,
                end: 1,
                detail: "retry".into(),
                captures: BTreeMap::new(),
                steps_used: 40,
                alloc_bytes: 1024,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "expr".into(),
                depth: 1,
                offset: 0,
                end: 2,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 55,
                alloc_bytes: 1100,
            },
        ];

        let mut reader =
            io::Cursor::new(b"watch backtracks expr >= 2\nwatch alloc_used >= 500\nrf\nrg\nq\n");
        let mut out = Vec::new();
        run_debugger_loop("ab", &events, true, &mut reader, &mut out).unwrap();
        let rendered = String::from_utf8(out).unwrap();
        assert!(
            rendered.contains("[watchpoint #2] alloc_used >= 500 transitioned 128 -> 512 (step 3)"),
            "expected alloc watchpoint during `rf` at step 3, got:\n{}",
            rendered
        );
        assert!(
            rendered.contains(
                "[watchpoint #1] backtracks expr >= 2 transitioned 1 -> 2 (step 4)"
            ),
            "expected rule backtracks watchpoint during `rg` at step 4, got:\n{}",
            rendered
        );

        // Verify recursive rule inclusive steps are never double-counted.
        let rec_events = vec![
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "expr".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 0,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "expr".into(),
                depth: 1,
                offset: 1,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 10,
                alloc_bytes: 50,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "expr".into(),
                depth: 1,
                offset: 1,
                end: 2,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 35,
                alloc_bytes: 120,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "expr".into(),
                depth: 0,
                offset: 0,
                end: 3,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 50,
                alloc_bytes: 150,
            },
        ];
        let rec_prof = compute_rule_profile_sorted(&rec_events, ProfileSort::Steps);
        assert_eq!(rec_prof.len(), 1);
        assert_eq!(rec_prof[0].1.enters, 2);
        assert_eq!(rec_prof[0].1.steps_excl, 50);
        assert_eq!(rec_prof[0].1.steps_incl, 50);
    }

    #[test]
    fn wave12c_highlight_scan_flattens_tokens_with_legend_gaps_and_json() {
        let src = r#"
grammar Lexer do
    flags #{:a}
    proto token tok { <*> }
    multi token tok:sym<let> { <sym> >> }
    multi token tok:sym<end> { <sym> >> }
    multi token tok:sym<num> { <digit>+ }
    multi token tok:sym<ident> { <alpha + [_]> <alnum + [_]>* }
    multi token tok:sym<ws> { <space>+ }
end
Lexer
"#;
        let compiled = compile_test_grammar(src);
        let input = "let x 42 @@@ end";
        let hl =
            run_highlight_scan(&compiled, "tok", input, 10_000_000, DEFAULT_MAX_RULE_DEPTH)
                .unwrap();
        assert!(!hl.flat_spans.is_empty());
        assert!(
            !hl.skipped.is_empty(),
            "expected `@@@` to produce a skipped gap range"
        );
        let rendered = render_highlight_report(&hl, input);
        assert!(rendered.contains("Highlight Scan (<tok>"), "got:\n{}", rendered);
        assert!(rendered.contains("Legend:"), "got:\n{}", rendered);
        assert!(rendered.contains("Skipped Gaps:"), "got:\n{}", rendered);
        assert!(rendered.contains("@@@"), "got:\n{}", rendered);

        let json_str = format!(
            "{{\"highlight\": {}}}",
            render_highlight_report_json_value(&hl, input)
        );
        kikkoscript::json::parse_strict(&json_str)
            .expect("highlight JSON must be valid strict RFC 8259 JSON");
        assert!(json_str.contains("\"tokenRule\": \"tok\""));
        assert!(json_str.contains("\"skipped\": [{\"start\":"));
    }

    #[test]
    fn wave12c_s2a_provenance_dedup_caps_and_linear_cut_loop() {
        // 5,000 Cut events at depth 0 must replace in-place in linear time/RAM.
        let mut cut_events = Vec::with_capacity(5_003);
        cut_events.push(TraceEvent {
            kind: TraceEventKind::Enter,
            rule: "loop_rule".into(),
            depth: 0,
            offset: 0,
            end: 0,
            detail: String::new(),
            captures: BTreeMap::new(),
            steps_used: 0,
            alloc_bytes: 0,
        });
        for i in 0..5_000usize {
            cut_events.push(TraceEvent {
                kind: TraceEventKind::Cut,
                rule: "<cut>".into(),
                depth: 0,
                offset: i,
                end: i,
                detail: "::".into(),
                captures: BTreeMap::new(),
                steps_used: i,
                alloc_bytes: 0,
            });
        }
        // Identical duplicate Cut event and non-mutating Ltm event must reuse Arcs.
        cut_events.push(TraceEvent {
            kind: TraceEventKind::Cut,
            rule: "<cut>".into(),
            depth: 0,
            offset: 4_999,
            end: 4_999,
            detail: "::".into(),
            captures: BTreeMap::new(),
            steps_used: 5_000,
            alloc_bytes: 0,
        });
        cut_events.push(TraceEvent {
            kind: TraceEventKind::Ltm,
            rule: "<ltm>".into(),
            depth: 0,
            offset: 4_999,
            end: 4_999,
            detail: "branch 0".into(),
            captures: BTreeMap::new(),
            steps_used: 5_001,
            alloc_bytes: 0,
        });

        let stacks = compute_event_stacks(&cut_events);
        let t0 = Instant::now();
        let provs = compute_event_provenance(&cut_events, &stacks);
        let elapsed = t0.elapsed();
        assert_eq!(provs.len(), cut_events.len());
        for p in &provs {
            assert!(
                p.cuts().len() <= MAX_ACTIVE_CUTS,
                "active cuts must stay bounded by MAX_ACTIVE_CUTS, got {}",
                p.cuts().len()
            );
            assert!(
                p.cuts().len() <= 1,
                "same (depth, kind) cut must replace in-place, got {}",
                p.cuts().len()
            );
        }
        let last_cut = provs.last().unwrap().cuts();
        assert_eq!(last_cut.len(), 1);
        assert_eq!(last_cut[0].offset, 4_999);
        assert_eq!(last_cut[0].rule, "loop_rule");
        assert_eq!(last_cut[0].kind, CutKind::CutAlt);
        assert!(
            Arc::ptr_eq(&provs[5_000].cuts, &provs[5_001].cuts),
            "unchanged Cut must reuse cached Arc"
        );
        assert!(
            Arc::ptr_eq(&provs[5_001].cuts, &provs[5_002].cuts),
            "non-mutating event must reuse cached cuts Arc"
        );
        assert!(
            Arc::ptr_eq(&provs[5_001].goals, &provs[5_002].goals),
            "non-mutating event must reuse cached goals Arc"
        );
        assert!(
            elapsed < Duration::from_secs(5),
            "5,000 Cut provenance computation must run in linear time, took {:?}",
            elapsed
        );

        // Hard caps MAX_ACTIVE_GOALS and MAX_ACTIVE_CUTS keep newest/innermost entries.
        let mut deep_events = Vec::with_capacity(400);
        for d in 0..200usize {
            deep_events.push(TraceEvent {
                kind: TraceEventKind::Goal,
                rule: format!("g{}", d),
                depth: d,
                offset: d,
                end: d,
                detail: format!("open '(' expecting ')' #{}", d),
                captures: BTreeMap::new(),
                steps_used: d,
                alloc_bytes: 0,
            });
            deep_events.push(TraceEvent {
                kind: TraceEventKind::Cut,
                rule: "<cut>".into(),
                depth: d,
                offset: d * 10,
                end: d * 10,
                detail: if d % 2 == 0 { "::" } else { ":::" }.into(),
                captures: BTreeMap::new(),
                steps_used: d,
                alloc_bytes: 0,
            });
        }
        let deep_stacks = compute_event_stacks(&deep_events);
        let deep_provs = compute_event_provenance(&deep_events, &deep_stacks);
        for p in &deep_provs {
            assert!(p.goals().len() <= MAX_ACTIVE_GOALS);
            assert!(p.cuts().len() <= MAX_ACTIVE_CUTS);
        }
        let final_prov = deep_provs.last().unwrap();
        assert_eq!(final_prov.goals().len(), MAX_ACTIVE_GOALS);
        assert_eq!(final_prov.goals().first().unwrap().depth, 200 - MAX_ACTIVE_GOALS);
        assert_eq!(final_prov.goals().last().unwrap().depth, 199);
        assert_eq!(final_prov.cuts().len(), MAX_ACTIVE_CUTS);
        assert_eq!(final_prov.cuts().first().unwrap().depth, 200 - MAX_ACTIVE_CUTS);
        assert_eq!(final_prov.cuts().last().unwrap().depth, 199);
    }

    #[test]
    fn wave12c_s2a_viewport_slices_bounded_utf8_and_line_starts_frame_rendering() {
        let naive_viewport = |input: &str, safe_off: usize, safe_end: usize, rest_start: usize| {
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
        };

        // Exact parity across ASCII, multi-byte UTF-8, BiDi, and ANSI control payloads.
        let samples = [
            String::new(),
            "short text".to_string(),
            format!(
                "{}TARGET{}",
                "🦀éλ\t".repeat(40),
                "\x1b[31m\u{202E}🦀z".repeat(40)
            ),
            "a".repeat(29) + "B" + &"c".repeat(26),
            "a".repeat(30) + "B" + &"c".repeat(27),
            "a".repeat(31) + &"M".repeat(30) + &"z".repeat(35),
        ];
        for sample in &samples {
            let mut offsets = vec![0, sample.len()];
            for (idx, _) in sample.char_indices().step_by(7) {
                offsets.push(idx);
            }
            for &off in &offsets {
                let safe_off = clamp_char_boundary(sample, off);
                let end_candidates = [
                    safe_off,
                    clamp_char_boundary(sample, safe_off.saturating_add(5)),
                    clamp_char_boundary(sample, safe_off.saturating_add(120)),
                    sample.len(),
                ];
                for &safe_end in &end_candidates {
                    let rest_start = if safe_end > safe_off {
                        safe_end
                    } else if let Some(ch) = sample[safe_off..].chars().next() {
                        safe_off + ch.len_utf8()
                    } else {
                        sample.len()
                    };
                    assert_eq!(
                        viewport_slices(sample, safe_off, safe_end, rest_start),
                        naive_viewport(sample, safe_off, safe_end, rest_start),
                        "bounded viewport_slices mismatch at off={} end={} len={}",
                        safe_off,
                        safe_end,
                        sample.len()
                    );
                }
            }
        }

        // Large multi-line input: 1,000 frame renders with precomputed line_starts stay fast.
        let line_unit = "alpha βeta 🦀 0123456789\n";
        let big_input = line_unit.repeat(8_000);
        let line_starts = compute_line_starts(&big_input);
        let t0 = Instant::now();
        for i in 0..1_000usize {
            let line_idx = (i * 7) % 8_000;
            let off = line_starts[line_idx] + 6;
            let ev = TraceEvent {
                kind: TraceEventKind::Match,
                rule: "tok".into(),
                depth: 1,
                offset: off,
                end: (off + 500).min(big_input.len()),
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: i,
                alloc_bytes: 0,
            };
            let frame = render_debug_frame_with_provenance(
                &big_input,
                &line_starts,
                &ev,
                i,
                1_000,
                &["top".to_string(), "tok".to_string()],
                None,
            );
            let (expected_line, expected_col) = offset_to_line_col(&big_input, &line_starts, off);
            assert!(
                frame.contains(&format!("(L{}:C{})", expected_line, expected_col)),
                "missing expected coordinates in frame:\n{}",
                frame
            );
            assert!(frame.len() < 512, "frame must stay bounded, len={}", frame.len());
        }
        assert!(
            t0.elapsed() < Duration::from_secs(5),
            "1,000 bounded frame renders over ~240 KiB input must stay fast, took {:?}",
            t0.elapsed()
        );

        // Verify shared offset_to_line_col matches linear scan across CRLF and UTF-8.
        let multi = "a\r\n🦀b\ncd";
        let ms = compute_line_starts(multi);
        for off in 0..=multi.len() + 2 {
            let safe = clamp_char_boundary(multi, off);
            let prefix = &multi[..safe];
            let exp_line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
            let ls = prefix.rfind('\n').map(|i| i + 1).unwrap_or(0);
            let exp_col = multi[ls..safe].chars().count() + 1;
            assert_eq!(offset_to_line_col(multi, &ms, off), (exp_line, exp_col));
        }
    }

    #[test]
    fn wave12c_s2a_failure_diagnosis_sanitizes_ansi_and_bidi_rule_names() {
        let hostile_rule = "evil\x1b[31m\u{202E}rule\x07";
        let hostile_detail = "expected \x1b]0;pwn\x07 \u{2066}tok";
        let events = vec![
            TraceEvent {
                kind: TraceEventKind::Fail,
                rule: hostile_rule.into(),
                depth: 1,
                offset: 3,
                end: 3,
                detail: hostile_detail.into(),
                captures: BTreeMap::new(),
                steps_used: 10,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Goal,
                rule: "goal\u{202E}\x1b[1m".into(),
                depth: 1,
                offset: 3,
                end: 3,
                detail: "missing closing \x1b[32m')'".into(),
                captures: BTreeMap::new(),
                steps_used: 12,
                alloc_bytes: 0,
            },
        ];
        let err = ParseError {
            kind: kikkoscript::common::regex::ParseErrorKind::ParseError,
            offset: 3,
            line: 1,
            col: 4,
            rule: hostile_rule.into(),
            expected: vec!["')'".into()],
            found: "'x'".into(),
            committed: true,
            message: "msg \x1b[31m\u{202E}end".into(),
        };

        let rendered = render_failure_diagnosis_with_error("abcxyz", &events, Some(&err));
        assert!(!rendered.contains('\x1b'), "raw ESC leaked in:\n{}", rendered);
        assert!(!rendered.contains('\x07'), "raw BEL leaked in:\n{}", rendered);
        assert!(!rendered.contains('\u{202E}'), "raw BiDi RLO leaked in:\n{}", rendered);
        assert!(!rendered.contains('\u{2066}'), "raw BiDi LRI leaked in:\n{}", rendered);
        assert!(rendered.contains("\\x1B[31m"), "expected escaped ESC in:\n{}", rendered);
        assert!(rendered.contains("\\u{202E}"), "expected escaped RLO in:\n{}", rendered);
        assert!(rendered.contains("\\u{2066}"), "expected escaped LRI in:\n{}", rendered);

        // Shared predicate keeps single-line and multi-line sanitization aligned on BiDi/control.
        let sample = "a\n\t\r\x1b\u{202E}\u{00A0}b";
        let single = sanitize_terminal_text(sample);
        let multi = sanitize_terminal_multiline(sample);
        assert_eq!(single, "a\\n\\t\\r\\x1B\\u{202E}\\xA0b");
        assert_eq!(multi, "a\n    \\r\\x1B\\u{202E}\\xA0b");
    }

    #[test]
    fn wave12c_s2a_telemetry_formula_shared_stacks_and_bounded_compile() {
        // 1. Pure DFA: 10/10 = 100.0%.
        let t_pure = DfaTelemetry {
            dfa_attempts: 10,
            dfa_fast_pure: 10,
            ..DfaTelemetry::default()
        };
        assert_eq!(dfa_telemetry_dispatch_summary(&t_pure), (10, 10, 100.0));

        // 2. Mixed no-dfa-for-site: 10 DFA attempts + 10 pre-DFA fallbacks = 20 total sites, 50.0%.
        let mut t_mixed = DfaTelemetry {
            dfa_attempts: 10,
            dfa_fast_pure: 10,
            vm_fallbacks: 10,
            ..DfaTelemetry::default()
        };
        t_mixed
            .fallback_by_reason
            .insert(DfaFallbackReason::NoDfaForSite.as_str(), 10);
        let (h_mix, tot_mix, pct_mix) = dfa_telemetry_dispatch_summary(&t_mixed);
        assert_eq!((h_mix, tot_mix), (10, 20));
        assert!((pct_mix - 50.0).abs() < 1e-9);
        let rendered_mix = render_explain_dfa(
            &ExplainDfaReport {
                matched: true,
                steps_used: 42,
                error_message: None,
                telemetry: t_mixed,
            },
            "abc",
        );
        assert!(
            rendered_mix.contains("50.0% (10/20 dispatch sites)"),
            "got:\n{}",
            rendered_mix
        );

        // 3. In-attempt fallback (no double counting): 10 attempts, 3 word-guard-non-ascii -> 7/10 = 70.0%.
        let mut t_in_attempt = DfaTelemetry {
            dfa_attempts: 10,
            dfa_fast_single: 7,
            vm_fallbacks: 3,
            ..DfaTelemetry::default()
        };
        t_in_attempt
            .fallback_by_reason
            .insert(DfaFallbackReason::WordGuardNonAscii.as_str(), 3);
        let (h_in, tot_in, pct_in) = dfa_telemetry_dispatch_summary(&t_in_attempt);
        assert_eq!((h_in, tot_in), (7, 10));
        assert!((pct_in - 70.0).abs() < 1e-9);

        // 4. Combined guard-mismatch + no-dfa-for-site: 10 attempts (8 pure, 1 no_match, 1 guard mismatch) + 4 no-dfa -> 9/14.
        let mut t_combo = DfaTelemetry {
            dfa_attempts: 10,
            dfa_fast_pure: 8,
            dfa_no_match: 1,
            vm_fallbacks: 5,
            ..DfaTelemetry::default()
        };
        t_combo
            .fallback_by_reason
            .insert(DfaFallbackReason::NoDfaForSite.as_str(), 4);
        t_combo
            .fallback_by_reason
            .insert(DfaFallbackReason::GuardMismatch.as_str(), 1);
        let (h_c, tot_c, pct_c) = dfa_telemetry_dispatch_summary(&t_combo);
        assert_eq!((h_c, tot_c), (9, 14));
        assert_eq!(
            h_c,
            t_combo.dfa_fast_single
                + t_combo.dfa_fast_pure
                + t_combo.dfa_ranked_multi
                + t_combo.dfa_no_match
        );
        assert_eq!(h_c + t_combo.vm_fallbacks, tot_c);
        assert!(pct_c > 64.0 && pct_c < 64.5);

        // 5. All disabled: 0 attempts + 5 dfa-disabled -> 0/5 = 0.0%.
        let mut t_dis = DfaTelemetry {
            dfa_attempts: 0,
            vm_fallbacks: 5,
            ..DfaTelemetry::default()
        };
        t_dis
            .fallback_by_reason
            .insert(DfaFallbackReason::DfaDisabled.as_str(), 5);
        assert_eq!(dfa_telemetry_dispatch_summary(&t_dis), (0, 5, 0.0));

        // 6. Degenerate synthetic telemetry: never negative, never > 100%, never NaN.
        let t_zero = DfaTelemetry::default();
        assert_eq!(dfa_telemetry_dispatch_summary(&t_zero), (0, 0, 0.0));
        let t_over = DfaTelemetry {
            dfa_attempts: 2,
            vm_fallbacks: 99,
            ..DfaTelemetry::default()
        };
        let (h_o, tot_o, pct_o) = dfa_telemetry_dispatch_summary(&t_over);
        assert_eq!((h_o, tot_o), (0, 2));
        assert!((0.0..=100.0).contains(&pct_o) && pct_o.is_finite());

        // Shared Arc snapshots in compute_event_stacks.
        let stack_events = vec![
            TraceEvent {
                kind: TraceEventKind::Enter,
                rule: "top".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 0,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Ltm,
                rule: "<ltm>".into(),
                depth: 0,
                offset: 0,
                end: 1,
                detail: "0".into(),
                captures: BTreeMap::new(),
                steps_used: 1,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Cut,
                rule: "<cut>".into(),
                depth: 0,
                offset: 1,
                end: 1,
                detail: "::".into(),
                captures: BTreeMap::new(),
                steps_used: 2,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Match,
                rule: "top".into(),
                depth: 0,
                offset: 0,
                end: 1,
                detail: String::new(),
                captures: BTreeMap::new(),
                steps_used: 3,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Backtrack,
                rule: "<quant>".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: "retry".into(),
                captures: BTreeMap::new(),
                steps_used: 4,
                alloc_bytes: 0,
            },
            TraceEvent {
                kind: TraceEventKind::Backtrack,
                rule: "<quant>".into(),
                depth: 0,
                offset: 0,
                end: 0,
                detail: "retry".into(),
                captures: BTreeMap::new(),
                steps_used: 5,
                alloc_bytes: 0,
            },
        ];
        let shared = compute_event_stacks(&stack_events);
        assert_eq!(shared[0].as_slice(), &["top".to_string()]);
        assert!(
            Arc::ptr_eq(&shared[0], &shared[1]),
            "Ltm event must share Enter stack Arc"
        );
        assert!(
            Arc::ptr_eq(&shared[0], &shared[2]),
            "Cut event must share Enter stack Arc"
        );
        assert!(
            Arc::ptr_eq(&shared[0], &shared[3]),
            "matching Match event must share Enter stack Arc"
        );
        assert!(shared[4].is_empty());
        assert!(
            Arc::ptr_eq(&shared[4], &shared[5]),
            "consecutive empty stack snapshots must share empty Arc"
        );

        // Bounded compilation cap enforcement.
        let src = r#"
grammar BoundedDemo do
    rule top { <ident>+ }
end
BoundedDemo
"#;
        let grammar_val = Host::sandbox(5_000_000).eval_str(src).unwrap();
        let err = compile_grammar_data_bounded(&grammar_val, 10_000_000, 32)
            .expect_err("tiny compile memory cap must fail closed");
        assert!(
            err.contains("Failed to compile grammar:"),
            "unexpected error: {}",
            err
        );
        assert!(compile_grammar_data(&grammar_val, 10_000_000).is_ok());
    }

    #[test]
    fn wave12c_stage2a_r1_sym_watchpoints_gap_clamping_error_sanitization_and_conservation() {
        // 1. [B-L1] Watchpoints with `:sym<...>` rule names parse cleanly both via
        //    `parse_watchpoint_spec` and through the interactive `watch ...` command.
        let wp_sym = parse_watchpoint_spec(1, "backtracks expr:sym<add> >= 3")
            .expect("watch backtracks expr:sym<add> >= 3 must parse cleanly");
        assert_eq!(
            wp_sym.metric,
            WatchMetric::Backtracks {
                rule: Some("expr:sym<add>".to_string())
            }
        );
        assert_eq!(wp_sym.threshold, Some((BreakCmp::Ge, 3)));

        let wp_tight = parse_watchpoint_spec(2, "backtracks expr:sym<add>>=3")
            .expect("adjacent comparator after :sym<add> must parse");
        assert_eq!(wp_tight.metric, wp_sym.metric);
        assert_eq!(wp_tight.threshold, Some((BreakCmp::Ge, 3)));

        let wp_arrow = parse_watchpoint_spec(3, "backtracks op:sym<->> >= 2")
            .expect("operator :sym<->> watchpoint must parse");
        assert_eq!(
            wp_arrow.metric,
            WatchMetric::Backtracks {
                rule: Some("op:sym<->>".to_string())
            }
        );
        assert_eq!(wp_arrow.threshold, Some((BreakCmp::Ge, 2)));

        let wp_eq = parse_watchpoint_spec(4, "backtracks op:sym<=> == 1")
            .expect("operator :sym<=> watchpoint must parse");
        assert_eq!(
            wp_eq.metric,
            WatchMetric::Backtracks {
                rule: Some("op:sym<=>".to_string())
            }
        );
        assert_eq!(wp_eq.threshold, Some((BreakCmp::Eq, 1)));

        let wp_bare = parse_watchpoint_spec(5, "backtracks expr:sym<add>")
            .expect("threshold-free :sym<add> watchpoint must parse");
        assert_eq!(wp_bare.metric, wp_sym.metric);
        assert_eq!(wp_bare.threshold, None);

        // Verify interactive REPL accepts `watch backtracks expr:sym<add> >= 3`.
        let repl_src = r#"
grammar ExprSym do
    proto token expr { <*> }
    multi token expr:sym<add> { 'a' }
end
ExprSym
"#;
        let repl_cg = compile_test_grammar(repl_src);
        let (matched, perr, events) =
            trace_compiled_grammar(&repl_cg, "expr", "a", 10_000_000, DEFAULT_MAX_RULE_DEPTH);
        let mut reader = io::Cursor::new("watch backtracks expr:sym<add> >= 3\nwatch list\nq\n");
        let mut out = Vec::new();
        run_debugger_loop_with_grammar(
            Some(&repl_cg),
            "expr",
            10_000_000,
            DEFAULT_MAX_RULE_DEPTH,
            "a",
            &events,
            matched,
            perr.as_ref(),
            DebuggerConfig::default(),
            &mut reader,
            &mut out,
        )
        .unwrap();
        let repl_text = String::from_utf8(out).unwrap();
        assert!(
            repl_text.contains("watchpoint #1 set: `backtracks expr:sym<add> >= 3`"),
            "expected interactive watchpoint confirmation, got:\n{}",
            repl_text
        );

        // 2. [A-L4] `render_highlight_report::emit_gap` skips `se <= ss` entries and
        //    clamps `b >= a` across multi-byte UTF-8 input without panicking.
        let utf8_input = "a\u{00E9}b\u{00E9}c";
        let malformed_report = HighlightReport {
            token_rule: "tok".to_string(),
            flat_spans: vec![(RuleId(0), "id".to_string(), 6, 7)],
            skipped: vec![(5, 2), (3, 3), (2, 1), (1, 4)],
            end_offset: utf8_input.len(),
            truncated_by: None,
            legend: vec![(RuleId(0), "id".to_string(), 1, 1)],
        };
        let rendered = render_highlight_report(&malformed_report, utf8_input);
        assert!(rendered.contains("Highlighted Input:"));

        // 3. [A-L1] Error return paths sanitize ANSI ESC and BiDi overrides.
        let dirty_str = Data::string("bad\x1b[31m\u{202E}payload");
        let err_non_rec = extract_grammar_rules(&dirty_str).unwrap_err();
        assert!(!err_non_rec.contains('\x1b') && !err_non_rec.contains('\u{202E}'));
        assert!(err_non_rec.contains("\\x1B") && err_non_rec.contains("\\u{202E}"));

        let mut dirty_fields = BTreeMap::new();
        dirty_fields.insert("r\x1b[31m\u{202E}name".to_string(), dirty_str.clone());
        let dirty_rec = Data::record(dirty_fields);
        let err_bad_rule = extract_grammar_rules(&dirty_rec).unwrap_err();
        assert!(!err_bad_rule.contains('\x1b') && !err_bad_rule.contains('\u{202E}'));
        assert!(err_bad_rule.contains("\\x1B") && err_bad_rule.contains("\\u{202E}"));

        let err_compile_dirty = compile_grammar_data_bounded(&dirty_rec, 10_000_000, 64 * 1024)
            .unwrap_err();
        assert!(!err_compile_dirty.contains('\x1b') && !err_compile_dirty.contains('\u{202E}'));

        let err_explain_dirty = run_explain_dfa(
            &repl_cg,
            "missing\x1b[31m\u{202E}rule",
            "a",
            10_000_000,
            DEFAULT_MAX_RULE_DEPTH,
        )
        .unwrap_err();
        assert!(!err_explain_dirty.contains('\x1b') && !err_explain_dirty.contains('\u{202E}'));
        assert!(err_explain_dirty.contains("\\x1B") && err_explain_dirty.contains("\\u{202E}"));

        let err_hl_dirty = run_highlight_scan(
            &repl_cg,
            "missing\x1b[31m\u{202E}tok",
            "a",
            10_000_000,
            DEFAULT_MAX_RULE_DEPTH,
        )
        .unwrap_err();
        assert!(!err_hl_dirty.contains('\x1b') && !err_hl_dirty.contains('\u{202E}'));
        assert!(err_hl_dirty.contains("\\x1B") && err_hl_dirty.contains("\\u{202E}"));

        // 4. [B-M2] End-to-end `run_explain_dfa` + `dfa_telemetry_dispatch_summary`
        //    conservation on a ratchet loop with non-pure capture branch and on GuardMismatch.
        let assert_summary_conserved = |t: &DfaTelemetry, label: &str| {
            let pre_dfa = [
                DfaFallbackReason::NoDfaForSite,
                DfaFallbackReason::DfaDisabled,
                DfaFallbackReason::TraceMode,
            ]
            .iter()
            .map(|r| t.fallback_by_reason.get(r.as_str()).copied().unwrap_or(0))
            .sum::<usize>();
            let expected_handled =
                t.dfa_fast_single + t.dfa_fast_pure + t.dfa_ranked_multi + t.dfa_no_match;
            let (handled, total_sites, _pct) = dfa_telemetry_dispatch_summary(t);
            assert_eq!(
                handled, expected_handled,
                "{label}: handled mismatch (summary={handled}, sum={expected_handled}, t={t:?})"
            );
            assert_eq!(
                total_sites,
                t.dfa_attempts + pre_dfa,
                "{label}: total_sites mismatch (t={t:?})"
            );
            assert_eq!(
                handled + t.vm_fallbacks,
                total_sites,
                "{label}: handled + vm_fallbacks != total_sites (t={t:?})"
            );
        };

        let ratchet_src = r#"
grammar RatchetNonPure do
    rule  top { 'S' 'Z' }
    token ws  { [ 'aa' | 'bb' | $<c>='cc' ]* }
end
RatchetNonPure
"#;
        let ratchet_cg = compile_test_grammar(ratchet_src);
        let ratchet_rep = run_explain_dfa(
            &ratchet_cg,
            "top",
            "SaaccbbccaabbZ",
            10_000_000,
            DEFAULT_MAX_RULE_DEPTH,
        )
        .unwrap();
        assert!(ratchet_rep.matched);
        assert!(ratchet_rep.telemetry.dfa_fast_pure > 0);
        assert!(ratchet_rep.telemetry.dfa_fast_single > 0);
        assert_summary_conserved(&ratchet_rep.telemetry, "cli ratchet non-pure");

        let guard_src = r#"
grammar GuardDemo do
    token top { 'if' >> | 'in' >> }
end
GuardDemo
"#;
        let guard_cg = compile_test_grammar(guard_src);
        let guard_rep = run_explain_dfa(
            &guard_cg,
            "top",
            "ifdef",
            10_000_000,
            DEFAULT_MAX_RULE_DEPTH,
        )
        .unwrap();
        assert!(!guard_rep.matched);
        assert_eq!(
            guard_rep
                .telemetry
                .fallback_by_reason
                .get(DfaFallbackReason::GuardMismatch.as_str())
                .copied()
                .unwrap_or(0),
            1
        );
        assert_eq!(guard_rep.telemetry.dfa_no_match, 0);
        assert_summary_conserved(&guard_rep.telemetry, "cli guard mismatch");
    }

    #[test]
    fn wave12d_p2_sym_breakpoints_bounded_1mb_line_window_and_max_depth_plumbing() {
        // 1. `:sym<...>`-aware breakpoint parsing handles `@`, `@=`, spaces, ` if `, and `>`.
        assert_eq!(
            parse_breakpoint_spec("tok:sym<@>").unwrap(),
            Breakpoint {
                rule: "tok:sym<@>".to_string(),
                cond: BreakCond::Always,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("tok:sym<@=>").unwrap(),
            Breakpoint {
                rule: "tok:sym<@=>".to_string(),
                cond: BreakCond::Always,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("tok:sym<@> @ 10").unwrap(),
            Breakpoint {
                rule: "tok:sym<@>".to_string(),
                cond: BreakCond::Offset(BreakCmp::Ge, 10),
            }
        );
        assert_eq!(
            parse_breakpoint_spec("tok:sym<@=> @= 12").unwrap(),
            Breakpoint {
                rule: "tok:sym<@=>".to_string(),
                cond: BreakCond::Offset(BreakCmp::Eq, 12),
            }
        );
        assert_eq!(
            parse_breakpoint_spec("tok:sym< if >").unwrap(),
            Breakpoint {
                rule: "tok:sym< if >".to_string(),
                cond: BreakCond::Always,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("tok:sym< if > if fail").unwrap(),
            Breakpoint {
                rule: "tok:sym< if >".to_string(),
                cond: BreakCond::OnFail,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("tok:sym<a b>").unwrap(),
            Breakpoint {
                rule: "tok:sym<a b>".to_string(),
                cond: BreakCond::Always,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("tok:sym<a b> if offset >= 4").unwrap(),
            Breakpoint {
                rule: "tok:sym<a b>".to_string(),
                cond: BreakCond::Offset(BreakCmp::Ge, 4),
            }
        );
        assert_eq!(
            parse_breakpoint_spec("op:sym<->> @ 7").unwrap(),
            Breakpoint {
                rule: "op:sym<->>".to_string(),
                cond: BreakCond::Offset(BreakCmp::Ge, 7),
            }
        );
        assert_eq!(
            parse_breakpoint_spec("op:sym<->@>").unwrap(),
            Breakpoint {
                rule: "op:sym<->@>".to_string(),
                cond: BreakCond::Always,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("op:sym<-> if x>").unwrap(),
            Breakpoint {
                rule: "op:sym<-> if x>".to_string(),
                cond: BreakCond::Always,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("op:sym<->@> @= 12").unwrap(),
            Breakpoint {
                rule: "op:sym<->@>".to_string(),
                cond: BreakCond::Offset(BreakCmp::Eq, 12),
            }
        );
        assert_eq!(
            parse_breakpoint_spec("op:sym<-> if x> if fail").unwrap(),
            Breakpoint {
                rule: "op:sym<-> if x>".to_string(),
                cond: BreakCond::OnFail,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("tok:sym<@> if prefix \">\"").unwrap(),
            Breakpoint {
                rule: "tok:sym<@>".to_string(),
                cond: BreakCond::Prefix(">".to_string()),
            }
        );
        assert_eq!(
            parse_breakpoint_spec("op:sym<>>").unwrap(),
            Breakpoint {
                rule: "op:sym<>>".to_string(),
                cond: BreakCond::Always,
            }
        );
        assert_eq!(
            parse_breakpoint_spec("op:sym<>> @ 7").unwrap(),
            Breakpoint {
                rule: "op:sym<>>".to_string(),
                cond: BreakCond::Offset(BreakCmp::Ge, 7),
            }
        );
        assert!(parse_breakpoint_spec("tok:sym<unclosed").is_err());
        assert!(parse_breakpoint_spec("tok:sym<a b> bogus").is_err());
        assert!(parse_breakpoint_spec("foo bar").is_err());
        // Nameless `:sym<...>` and empty `:sym<>` are rejected cleanly.
        let err_nameless_at = parse_breakpoint_spec(":sym<@>")
            .expect_err("nameless :sym<@> must be rejected");
        assert!(
            err_nameless_at.contains("rule name"),
            "unexpected error for :sym<@>: {err_nameless_at}"
        );
        let err_nameless_word = parse_breakpoint_spec(":sym<foo>")
            .expect_err("nameless :sym<foo> must be rejected");
        assert!(
            err_nameless_word.contains("rule name"),
            "unexpected error for :sym<foo>: {err_nameless_word}"
        );
        let err_empty_sym = parse_breakpoint_spec("tok:sym<>")
            .expect_err("empty tok:sym<> must be rejected");
        assert!(
            err_empty_sym.contains("Empty `:sym<>`"),
            "unexpected error for tok:sym<>: {err_empty_sym}"
        );
        let err_empty_sym_off = parse_breakpoint_spec("tok:sym<> @ 10")
            .expect_err("empty tok:sym<> @ 10 must be rejected");
        assert!(
            err_empty_sym_off.contains("Empty `:sym<>`"),
            "unexpected error for tok:sym<> @ 10: {err_empty_sym_off}"
        );
        // Adversarial inputs with tens of thousands of `>` or `> ` delimiters
        // reject cleanly in linear time without quadratic allocation.
        let many_gt = format!("tok:sym<{} bogus", ">".repeat(60_000));
        assert!(parse_breakpoint_spec(&many_gt).is_err());
        let many_gt_space = format!("tok:sym<{}bogus", "> ".repeat(30_000));
        assert!(parse_breakpoint_spec(&many_gt_space).is_err());

        // 2. Bounded O(1) line-windowing on a 1 MiB single-line minified file.
        let mut huge_line = "a".repeat(524_288);
        huge_line.push('X');
        huge_line.push_str(&"b".repeat(524_287));
        let fail_off = 524_288usize;
        let line_starts = compute_line_starts(&huge_line);
        let ev = TraceEvent {
            kind: TraceEventKind::Fail,
            rule: "tok".to_string(),
            depth: 1,
            offset: fail_off,
            end: fail_off,
            detail: "expected 'a'".to_string(),
            captures: BTreeMap::new(),
            steps_used: 100,
            alloc_bytes: 1024,
        };
        let diag = render_failure_diagnosis_with_line_starts(
            &huge_line,
            &line_starts,
            std::slice::from_ref(&ev),
            None,
        );
        assert!(
            diag.len() < 1024,
            "1 MiB failure diagnosis must stay bounded, got {} bytes",
            diag.len()
        );
        assert!(diag.contains("..."), "expected left/right ellipsis:\n{}", diag);
        // Verify the caret aligns directly underneath `'X'`.
        let diag_lines: Vec<&str> = diag.lines().collect();
        let src_line = diag_lines[1];
        let caret_line = diag_lines[2];
        let x_col = src_line.find('X').expect("window must include failing char X");
        let caret_col = caret_line.find('^').expect("caret line must contain ^");
        assert_eq!(
            x_col, caret_col,
            "caret column mismatch:\n{}\n{}",
            src_line, caret_line
        );

        let ctx = render_multiline_context_with_line_starts(&huge_line, &line_starts, &ev);
        assert!(
            ctx.len() < 1024,
            "1 MiB multiline context must stay bounded, got {} bytes",
            ctx.len()
        );
        let ctx_lines: Vec<&str> = ctx.lines().collect();
        let ctx_src = ctx_lines[1];
        let ctx_caret = ctx_lines[2];
        assert_eq!(
            ctx_src.find('X'),
            ctx_caret.find('^'),
            "multiline context caret mismatch:\n{}\n{}",
            ctx_src,
            ctx_caret
        );

        // 3. `--max-depth` plumbing across all 5 runners and interactive debugger.
        let deep_src = r#"
grammar Deep do
    rule top { '(' <top> ')' | 'x' }
end
Deep
"#;
        let deep_cg = compile_test_grammar(deep_src);
        let deep_in = format!("{}x{}", "(".repeat(200), ")".repeat(200));

        // Fails under default depth (96), succeeds under max_depth = 512.
        let (matched_def, err_def, _) =
            trace_compiled_grammar(&deep_cg, "top", &deep_in, 10_000_000, DEFAULT_MAX_RULE_DEPTH);
        assert!(!matched_def);
        assert!(err_def.is_some());

        let (matched_deep, err_deep, events_deep) =
            trace_compiled_grammar(&deep_cg, "top", &deep_in, 10_000_000, 512);
        assert!(matched_deep && err_deep.is_none());

        let explain_deep = run_explain_dfa(&deep_cg, "top", &deep_in, 10_000_000, 512).unwrap();
        assert!(explain_deep.matched);

        let verify_deep = verify_dfa_parity(&deep_cg, "top", &deep_in, 10_000_000, 512);
        assert!(verify_deep.parity && verify_deep.dfa_matched && verify_deep.vm_matched);
        assert_eq!(verify_deep.max_depth, 512);
        let vtext = render_verify_dfa(&verify_deep);
        assert!(
            vtext.contains("max_depth:      512"),
            "text verify-dfa must print max_depth, got:\n{}",
            vtext
        );
        let vjson = format!(
            "{{\"verifyDfa\": {}}}",
            render_verify_dfa_json_value(&verify_deep)
        );
        assert!(vjson.contains("\"maxDepth\": 512"), "got:\n{}", vjson);
        kikkoscript::json::parse_strict(&vjson).expect("verifyDfa JSON must parse cleanly");

        let bench_deep = run_dfa_benchmark(&deep_cg, "top", &deep_in, 10_000_000, 512, 2);
        assert_eq!(bench_deep.dfa_iters, 2);

        let hl_deep = run_highlight_scan(&deep_cg, "top", &deep_in, 10_000_000, 512).unwrap();
        assert!(hl_deep.truncated_by.is_none());
        assert!(!hl_deep.flat_spans.is_empty());

        let mut reader = io::Cursor::new("why-fallback\ndiff-dfa\nbench 1\nq\n");
        let mut out = Vec::new();
        run_debugger_loop_with_grammar(
            Some(&deep_cg),
            "top",
            10_000_000,
            512,
            &deep_in,
            &events_deep,
            matched_deep,
            None,
            DebuggerConfig::default(),
            &mut reader,
            &mut out,
        )
        .unwrap();
        let dbg_out = String::from_utf8(out).unwrap();
        assert!(dbg_out.contains("dfa_matched:    true, vm_matched: true"), "got:\n{}", dbg_out);
    }
}
