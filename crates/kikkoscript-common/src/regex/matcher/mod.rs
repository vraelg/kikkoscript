use alloc::{
    borrow::Cow,
    collections::BTreeMap,
    format,
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};
use super::{
    ast::{
        describe_expected_atom, sanitize_display_snippet, Anchor, BuiltinClass, RegexFlags,
        RegexProgram, RuleArg, RxNode,
    },
    compiled::CompiledGrammar,
    types::{
        format_found_at, line_col_at, HighlightSpan, ParseError, ParseErrorKind, RegexRuntimeError,
        RuleId, SliceContext, SpanNode, TraceEvent, TraceEventKind,
    },
    unicode::{eq_char, is_word_char, is_ws_char},
};
use crate::unicode::{
    grapheme::{
        is_guaranteed_grapheme_break, next_grapheme_end_budgeted,
        next_grapheme_end_up_to_budgeted, GraphemeStep,
    },
    norm::{
        canon_decomp_1, canon_eq_budgeted, canonical_casefold_budgeted, is_nfc_quick_budgeted,
        normalize_nfc_budgeted, NfcQuickCheck, NormError,
    },
};

mod engine;
mod ltm;
mod quant;

pub use super::types::DEFAULT_MAX_RULE_DEPTH;

#[inline]
pub(super) fn norm_err_to_regex(e: NormError, alloc_budget: usize) -> RegexRuntimeError {
    match e {
        NormError::StepBudgetExceeded => RegexRuntimeError::StepBudgetExceeded,
        NormError::MemoryBudgetExceeded => RegexRuntimeError::OutputLimitExceeded(alloc_budget),
    }
}

/// Advances one atomic matching unit from `pos` within `input[..match_end]`:
/// one UTF-8 scalar under `:a` (`ascii == true`), or one full UAX #29 extended
/// grapheme cluster in default Raku S05 Unicode mode (with O(1) isolated-ASCII
/// fast path and step-budget charging every 64 bytes inside multi-scalar clusters).
#[inline]
pub(super) fn next_unit_end_budgeted(
    input: &str,
    pos: usize,
    match_end: usize,
    ascii: bool,
    step_budget: &mut usize,
) -> Result<Option<usize>, RegexRuntimeError> {
    if pos >= match_end {
        return Ok(None);
    }
    let bytes = &input.as_bytes()[..match_end];
    let b0 = bytes[pos];
    if ascii {
        if b0 < 0x80 {
            return Ok(Some(pos + 1));
        }
        return Ok(input[pos..match_end]
            .chars()
            .next()
            .map(|c| pos + c.len_utf8()));
    }
    if b0 < 0x80 && b0 != b'\r' && (pos + 1 >= match_end || bytes[pos + 1] < 0x80) {
        return Ok(Some(pos + 1));
    }
    let mut fwd_bytes = 0usize;
    next_grapheme_end_budgeted(&input[..match_end], pos, &mut fwd_bytes, step_budget)
        .map_err(|_| RegexRuntimeError::StepBudgetExceeded)
}

/// Returns `true` if `end` is a UAX #29 extended grapheme cluster boundary
/// inside `s` (knowing `start` is a grapheme boundary and `start < end <= s.len()`),
/// charging `step_budget` every 64 bytes scanned during backward/forward resync.
#[inline]
fn is_grapheme_boundary_after(
    s: &str,
    start: usize,
    end: usize,
    step_budget: &mut usize,
) -> Result<bool, RegexRuntimeError> {
    if end >= s.len() {
        return Ok(true);
    }
    let bytes = s.as_bytes();
    let prev_b = bytes[end - 1];
    let next_b = bytes[end];
    if prev_b < 0x80 && prev_b != b'\r' && next_b < 0x80 {
        return Ok(true);
    }
    if let (Some(prev_ch), Some(next_ch)) = (s[start..end].chars().next_back(), s[end..].chars().next()) {
        if is_guaranteed_grapheme_break(prev_ch, next_ch) {
            return Ok(true);
        }
    }
    // Back up to the nearest guaranteed UAX #29 boundary (ticking every 64 bytes).
    let mut scan = end;
    let mut back_bytes = 0usize;
    if let Some(mut cur_ch) = s[start..scan].chars().next_back() {
        scan -= cur_ch.len_utf8();
        while scan > start {
            let Some(prev_ch) = s[start..scan].chars().next_back() else {
                break;
            };
            if is_guaranteed_grapheme_break(prev_ch, cur_ch) {
                break;
            }
            back_bytes += prev_ch.len_utf8();
            if back_bytes >= 64 {
                let steps = back_bytes / 64;
                back_bytes %= 64;
                if *step_budget < steps {
                    *step_budget = 0;
                    return Err(RegexRuntimeError::StepBudgetExceeded);
                }
                *step_budget -= steps;
            }
            cur_ch = prev_ch;
            scan -= prev_ch.len_utf8();
        }
    }
    let mut cur = scan;
    let mut fwd_bytes = 0usize;
    while cur < end {
        match next_grapheme_end_up_to_budgeted(s, cur, Some(end), &mut fwd_bytes, step_budget)
            .map_err(|_| RegexRuntimeError::StepBudgetExceeded)?
        {
            GraphemeStep::End(next) => {
                cur = next;
            }
            GraphemeStep::CrossedLimit | GraphemeStep::Eof => return Ok(false),
        }
    }
    Ok(cur == end)
}

/// Parameter-passing descriptor for subrule calls so `<*>` `ProtoDispatch`
/// forwards the active `Arc<[String]>` frame in O(1) with zero string copies.
#[derive(Clone, Copy)]
pub(super) enum SubruleArgs<'b> {
    Eval(&'b [RuleArg]),
    ForwardActiveFrame,
}

/// Step-budgeted string equality honoring `:i` (`ignore_case`), `:a` (`ascii`),
/// and Unicode 17.0 canonical (NFC) / §3.13 canonical caseless equivalence.
pub(super) fn eq_param_strings_budgeted(
    lhs: &str,
    rhs: &str,
    flags: RegexFlags,
    step_budget: &mut usize,
) -> Result<bool, RegexRuntimeError> {
    let mut tick_every_64 = |count: &mut usize| -> Result<(), RegexRuntimeError> {
        *count += 1;
        if (*count & 63) == 0 {
            if *step_budget == 0 {
                return Err(RegexRuntimeError::StepBudgetExceeded);
            }
            *step_budget -= 1;
        }
        Ok(())
    };
    const PARAM_NORM_LIMIT: usize = 4 * 1024 * 1024;
    if flags.ascii {
        if !flags.ignore_case {
            if lhs.len() != rhs.len() {
                return Ok(false);
            }
            let lb = lhs.as_bytes();
            let rb = rhs.as_bytes();
            let mut i = 0usize;
            while i < lb.len() {
                let end = (i + 64).min(lb.len());
                if i > 0 {
                    if *step_budget == 0 {
                        return Err(RegexRuntimeError::StepBudgetExceeded);
                    }
                    *step_budget -= 1;
                }
                if lb[i..end] != rb[i..end] {
                    return Ok(false);
                }
                i = end;
            }
            Ok(true)
        } else {
            if lhs.len() != rhs.len() {
                return Ok(false);
            }
            let mut l_chars = lhs.chars();
            let mut r_chars = rhs.chars();
            let mut checked = 0usize;
            loop {
                match (l_chars.next(), r_chars.next()) {
                    (None, None) => return Ok(true),
                    (Some(a), Some(b)) => {
                        tick_every_64(&mut checked)?;
                        if !eq_char(a, b, true, true) {
                            return Ok(false);
                        }
                    }
                    _ => return Ok(false),
                }
            }
        }
    } else if !flags.ignore_case {
        canon_eq_budgeted(lhs, rhs, step_budget, PARAM_NORM_LIMIT)
            .map_err(|e| norm_err_to_regex(e, PARAM_NORM_LIMIT))
    } else {
        if lhs.len() == rhs.len() {
            let mut checked = 0usize;
            let mut all_ascii = true;
            let mut ascii_eq = true;
            for (&a, &b) in lhs.as_bytes().iter().zip(rhs.as_bytes().iter()) {
                tick_every_64(&mut checked)?;
                if a >= 0x80 || b >= 0x80 {
                    all_ascii = false;
                    break;
                }
                if !a.eq_ignore_ascii_case(&b) {
                    ascii_eq = false;
                }
            }
            if all_ascii {
                return Ok(ascii_eq);
            }
        }
        let lf = canonical_casefold_budgeted(lhs, step_budget, PARAM_NORM_LIMIT)
            .map_err(|e| norm_err_to_regex(e, PARAM_NORM_LIMIT))?;
        let rf = canonical_casefold_budgeted(rhs, step_budget, PARAM_NORM_LIMIT)
            .map_err(|e| norm_err_to_regex(e, PARAM_NORM_LIMIT))?;
        Ok(lf == rf)
    }
}

/// Flat `Copy` positional capture record supporting Raku S05 static slot
/// numbering, hierarchical nested scopes, contiguous-run `BACKREF` coalescing,
/// and O(1) backtrack rollback via `Mark::pos_len`.
#[derive(Debug, Clone, Copy)]
pub(super) struct PosEntry {
    pub(super) scope_id: u32,
    pub(super) slot: u16,
    pub(super) start: usize,
    pub(super) end: usize,
}

/// O(1) Copy backtrack checkpoint into `Matcher`'s flat trails (zero heap allocs).
#[derive(Debug, Clone, Copy)]
struct Mark {
    cap_len: usize,
    pos_len: usize,
    next_pos_scope: u32,
    child_len: usize,
    span_len: usize,
    pub(super) cap_start_override: Option<usize>,
    pub(super) cap_end_override: Option<usize>,
}

/// Control-flow signal returned by matcher operations so `::` and `:::` cut
/// cleanly across sequences, alternations, quantifiers, and subrules, while
/// `:r` ratchet stops inside conjunctions unwind without suppressing active cuts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum MatchSignal {
    Matched(usize),
    Fail,
    CutAlt,
    CutRule,
    RatchetAbort,
}

/// Hard ceiling on cumulative CPS recursion frames inside `Matcher` so neither
/// flat `Seq`s nor nested compound quantifiers can ever overflow the Rust stack
/// (even on 2 MiB unoptimized debug thread stacks).
const MAX_CPS_DEPTH: usize = 128;

/// Declarative prefix score for Raku S05 Longest-Token Matching (`|`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LtmScore {
    decl_len: usize,
    lit_prefix: usize,
    still_lit: bool,
    /// `true` once probing hits a true procedural barrier (`::`, `:::`, lazy
    /// quant, `||`, `&&`, `~` goal, unset backref) where declarative prefix
    /// probing must stop without probing following atoms.
    terminated: bool,
    /// `true` once probing hits a local alternation cut (`::`) that aborts
    /// sibling alternatives of the innermost enclosing alternation (`|` / `||` / `<*>`).
    cut_alt: bool,
    /// `true` once probing hits a rule-wide cut (`:::`) that aborts backtracking
    /// within the enclosing rule (stopping at subrule boundaries).
    cut_rule: bool,
    /// `true` when probing encountered purely declarative multi-match ambiguity
    /// (`AltLongest` / `ProtoDispatch` with >1 matching branches, `Quant` with
    /// multiple valid lengths, or unequal-end `ConjLongest`) where sequential
    /// continuation cannot assume a single unique endpoint.
    ambiguous: bool,
}

impl LtmScore {
    const fn zero() -> Self {
        LtmScore {
            decl_len: 0,
            lit_prefix: 0,
            still_lit: true,
            terminated: false,
            cut_alt: false,
            cut_rule: false,
            ambiguous: false,
        }
    }

    #[inline]
    pub(super) fn has_cut(self) -> bool {
        self.cut_alt || self.cut_rule
    }

    #[inline]
    fn stops_seq(self) -> bool {
        self.terminated || self.ambiguous
    }

    fn key(self) -> (usize, usize) {
        (self.decl_len, self.lit_prefix)
    }
}


/// Recorded Raku S05 `~` goal-matching failure (`open` and `inner` matched,
/// `goal` closer could not match after exhausting inner backtracking).
#[derive(Debug, Clone)]
pub(super) struct GoalFail {
    pub(super) offset: usize,
    pub(super) rule: String,
    pub(super) goal_desc: String,
    pub(super) open_desc: String,
    pub(super) open_offset: usize,
}

pub(super) struct Matcher<'a> {
    pub(super) input: &'a str,
    /// Exclusive upper byte bound for character consumption (`input.len()`
    /// normally, or `pos` inside `<?after ...>` lookbehind so consumption never
    /// crosses `pos` while anchors still observe the full `input`).
    pub(super) match_end: usize,
    pub(super) grammar: &'a BTreeMap<String, Arc<RegexProgram>>,
    pub(super) flags: RegexFlags,
    pub(super) step_budget: &'a mut usize,
    pub(super) max_depth: usize,
    /// Cumulative CPS call depth guard preventing Rust stack overflow.
    pub(super) cps_depth: usize,
    /// Hard byte budget bounding trail, checkpoint, and trace allocations.
    pub(super) alloc_budget: usize,
    pub(super) alloc_used: usize,
    pub(super) record_trace: bool,
    pub(super) trace: Vec<TraceEvent>,
    /// Flat zero-copy span trails (rolled back in O(1) via `Mark`).
    pub(super) cap_trail: Vec<(String, usize, usize)>,
    pub(super) pos_trail: Vec<PosEntry>,
    /// Start index in `pos_trail` belonging to the currently active rule frame,
    /// isolating within-rule `$0`, `$1`, ... capture backreferences across subrule calls.
    pub(super) pos_base: usize,
    /// Active Raku S05 positional capture scope identifier (`0` at rule entry,
    /// fresh child scope per nested `(...)` group so child captures never shift
    /// or overwrite enclosing `$0`, `$1`, ... slots).
    pub(super) active_pos_scope: u32,
    /// Monotonic scope ID allocator (rewound on backtrack via `Mark`).
    pub(super) next_pos_scope: u32,
    /// When `true`, `RxNode::PosCapture` records `(start, end)` in `pos_trail`
    /// even while `flat_spans` is enabled so rules containing `$0` backreferences
    /// work identically in Helix flat highlight scanning.
    pub(super) record_pos_in_flat: bool,
    pub(super) child_trail: Vec<SpanNode>,
    /// Flat `Copy` highlight span trail used when `flat_spans` is enabled
    /// (zero per-node `String` / `BTreeMap` allocations, O(1) rewind via `Mark`).
    pub(super) span_trail: Vec<HighlightSpan>,
    pub(super) flat_spans: bool,
    pub(super) rule_id_lookup: Option<&'a BTreeMap<String, RuleId>>,
    /// Optional `<(` / `)>` capture boundary overrides for the active rule.
    pub(super) cap_start_override: Option<usize>,
    pub(super) cap_end_override: Option<usize>,
    /// Active rule parameter stack (for parameterized rules `<val('lambda')>`),
    /// using `Option<Arc<[String]>>` so unparameterized calls allocate zero bytes
    /// and `<*>` `ProtoDispatch` / identity forwarding clone in O(1).
    pub(super) param_stack: Vec<Option<Arc<[String]>>>,
    /// Always-on farthest-failure diagnostic tracking.
    pub(super) current_rule: String,
    pub(super) furthest_pos: usize,
    pub(super) furthest_rule: String,
    pub(super) furthest_expected: Vec<String>,
    /// Highest committed (`::` / `:::`) failure, taking precedence over non-committed misses.
    pub(super) committed_fail: Option<(usize, String, Vec<String>)>,
    /// Deepest Raku S05 `~` goal-matching expected-closer failure (`FAILGOAL`).
    pub(super) goal_fail: Option<GoalFail>,
    /// Monotonic counter incremented on every `goal_fail` update so subrule
    /// `Fail` traces never attach a stale `goal_fail` from an earlier call.
    pub(super) goal_fail_seq: u64,
    /// Non-zero inside negative lookahead (`<!before>` / `<!rule>`) or `<ws>` so
    /// rejected speculative probes never pollute expected tokens or committed cuts.
    pub(super) suppress_failures: usize,
    /// When `false` (e.g. live highlight scanning or speculative lookbehind),
    /// skips farthest-failure/committed-cut diagnostic bookkeeping and string clones.
    pub(super) track_diagnostics: bool,
    /// Optional byte cap limiting backward scan distance in `<?after>` / `<!after>`.
    pub(super) max_lookbehind_bytes: Option<usize>,
    /// Boundary context for matching viewport slices copied out of a larger document/rope.
    pub(super) slice_ctx: SliceContext,
    /// Optional pre-indexed `CompiledGrammar` for O(1) `RuleId` dispatch,
    /// precomputed `proto_candidates`, and 128-bit `FirstSet` LTM branch pruning.
    pub(super) compiled: Option<&'a CompiledGrammar>,
    /// Active rule's dense `RuleId` when `compiled` is `Some(...)`.
    pub(super) current_rule_id: Option<RuleId>,
}

impl<'a> Matcher<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        input: &'a str,
        grammar: &'a BTreeMap<String, Arc<RegexProgram>>,
        flags: RegexFlags,
        step_budget: &'a mut usize,
        max_depth: usize,
        alloc_budget: usize,
        record_trace: bool,
        start_rule: &str,
    ) -> Self {
        Matcher {
            input,
            match_end: input.len(),
            grammar,
            flags,
            step_budget,
            max_depth,
            cps_depth: 0,
            alloc_budget,
            alloc_used: 0,
            record_trace,
            trace: Vec::new(),
            cap_trail: Vec::new(),
            pos_trail: Vec::new(),
            pos_base: 0,
            active_pos_scope: 0,
            next_pos_scope: 1,
            record_pos_in_flat: false,
            child_trail: Vec::new(),
            span_trail: Vec::new(),
            flat_spans: false,
            rule_id_lookup: None,
            cap_start_override: None,
            cap_end_override: None,
            param_stack: Vec::new(),
            current_rule: start_rule.to_string(),
            furthest_pos: 0,
            furthest_rule: start_rule.to_string(),
            furthest_expected: Vec::new(),
            committed_fail: None,
            goal_fail: None,
            goal_fail_seq: 0,
            suppress_failures: 0,
            track_diagnostics: true,
            max_lookbehind_bytes: None,
            slice_ctx: SliceContext::full_document(),
            compiled: None,
            current_rule_id: None,
        }
    }

    #[inline]
    pub(super) fn charge_alloc(&mut self, bytes: usize) -> Result<(), RegexRuntimeError> {
        let next = self.alloc_used.saturating_add(bytes);
        if next > self.alloc_budget {
            return Err(RegexRuntimeError::OutputLimitExceeded(self.alloc_budget));
        }
        self.alloc_used = next;
        Ok(())
    }

    #[inline]
    pub(super) fn push_cap(&mut self, name: String, start: usize, end: usize) -> Result<(), RegexRuntimeError> {
        self.charge_alloc(name.len().saturating_add(48))?;
        self.cap_trail.push((name, start, end));
        Ok(())
    }

    #[inline]
    pub(super) fn push_pos(
        &mut self,
        scope_id: u32,
        slot: u16,
        start: usize,
        end: usize,
    ) -> Result<(), RegexRuntimeError> {
        self.charge_alloc(core::mem::size_of::<PosEntry>())?;
        self.pos_trail.push(PosEntry {
            scope_id,
            slot,
            start,
            end,
        });
        Ok(())
    }

    #[inline]
    pub(super) fn push_highlight_span(
        &mut self,
        rule_id: RuleId,
        depth: usize,
        start: usize,
        end: usize,
    ) -> Result<(), RegexRuntimeError> {
        if start >= end {
            return Ok(());
        }
        self.charge_alloc(core::mem::size_of::<HighlightSpan>())?;
        self.span_trail.push(HighlightSpan {
            rule_id,
            depth: depth.min(u16::MAX as usize) as u16,
            start,
            end,
        });
        Ok(())
    }

    #[inline]
    pub(super) fn push_child(&mut self, node: SpanNode) -> Result<(), RegexRuntimeError> {
        let est = node
            .rule
            .len()
            .saturating_add(node.captures.len().saturating_mul(48))
            .saturating_add(128);
        self.charge_alloc(est)?;
        self.child_trail.push(node);
        Ok(())
    }

    #[inline]
    pub(super) fn push_trace(&mut self, ev: TraceEvent) -> Result<(), RegexRuntimeError> {
        let cap_bytes = ev.captures.iter().fold(0usize, |acc, (k, v)| {
            acc.saturating_add(k.len())
                .saturating_add(v.len())
                .saturating_add(48)
        });
        let est = ev
            .rule
            .len()
            .saturating_add(ev.detail.len())
            .saturating_add(cap_bytes)
            .saturating_add(96);
        self.charge_alloc(est)?;
        self.trace.push(ev);
        Ok(())
    }

    /// Charges `alloc_budget` upfront for `rule`, `detail`, and the current
    /// `cap_trail` capture payloads before allocating any `String`s, then
    /// records the [`TraceEvent`].
    pub(super) fn push_trace_from_trail(
        &mut self,
        kind: TraceEventKind,
        rule: &str,
        depth: usize,
        offset: usize,
        end: usize,
        detail: String,
    ) -> Result<(), RegexRuntimeError> {
        let cap_bytes = self.cap_trail.iter().fold(0usize, |acc, (k, s, e)| {
            acc.saturating_add(k.len())
                .saturating_add(e.saturating_sub(*s))
                .saturating_add(48)
        });
        let est = rule
            .len()
            .saturating_add(detail.len())
            .saturating_add(cap_bytes)
            .saturating_add(96);
        self.charge_alloc(est)?;
        let mut captures = BTreeMap::new();
        for (k, s, e) in &self.cap_trail {
            captures.insert(k.clone(), self.input[*s..*e].to_string());
        }
        self.trace.push(TraceEvent {
            kind,
            rule: rule.to_string(),
            depth,
            offset,
            end,
            detail,
            captures,
        });
        Ok(())
    }

    /// Charges `alloc_budget` upfront for `rule`, the matched slice
    /// `detail_span`, and all captured slices in `sub_caps` before allocating
    /// any `String`s, then records the [`TraceEvent`].
    #[allow(clippy::too_many_arguments)]
    pub(super) fn push_trace_from_map(
        &mut self,
        kind: TraceEventKind,
        rule: &str,
        depth: usize,
        offset: usize,
        end: usize,
        detail_span: (usize, usize),
        sub_caps: &BTreeMap<String, (usize, usize)>,
    ) -> Result<(), RegexRuntimeError> {
        let detail_len = detail_span.1.saturating_sub(detail_span.0);
        let cap_bytes = sub_caps.iter().fold(0usize, |acc, (k, &(s, e))| {
            acc.saturating_add(k.len())
                .saturating_add(e.saturating_sub(s))
                .saturating_add(48)
        });
        let est = rule
            .len()
            .saturating_add(detail_len)
            .saturating_add(cap_bytes)
            .saturating_add(96);
        self.charge_alloc(est)?;
        let captures: BTreeMap<String, String> = sub_caps
            .iter()
            .map(|(k, &(s, e))| (k.clone(), self.input[s..e].to_string()))
            .collect();
        self.trace.push(TraceEvent {
            kind,
            rule: rule.to_string(),
            depth,
            offset,
            end,
            detail: self.input[detail_span.0..detail_span.1].to_string(),
            captures,
        });
        Ok(())
    }

    #[inline]
    fn mark(&self) -> Mark {
        Mark {
            cap_len: self.cap_trail.len(),
            pos_len: self.pos_trail.len(),
            next_pos_scope: self.next_pos_scope,
            child_len: self.child_trail.len(),
            span_len: self.span_trail.len(),
            cap_start_override: self.cap_start_override,
            cap_end_override: self.cap_end_override,
        }
    }

    #[inline]
    fn rewind(&mut self, m: Mark) {
        self.cap_trail.truncate(m.cap_len);
        self.pos_trail.truncate(m.pos_len);
        self.next_pos_scope = m.next_pos_scope;
        self.child_trail.truncate(m.child_len);
        self.span_trail.truncate(m.span_len);
        self.cap_start_override = m.cap_start_override;
        self.cap_end_override = m.cap_end_override;
    }

    #[inline]
    pub(super) fn effective_match_bounds(&self, start: usize, end: usize) -> (usize, usize) {
        let s = self.cap_start_override.unwrap_or(start).clamp(start, end);
        let e = self.cap_end_override.unwrap_or(end).clamp(s, end);
        (s, e)
    }

    /// Collects all `<current_rule>:sym<...>` candidate rule names in the grammar
    /// using a bounded `BTreeMap::range` scan with step and allocation metering.
    pub(super) fn proto_candidates(&mut self) -> Result<Vec<&'a str>, RegexRuntimeError> {
        let prefix = format!("{}:sym<", self.current_rule);
        let mut out: Vec<&'a str> = Vec::new();
        for (scanned, (k, _)) in self
            .grammar
            .range::<str, _>((
                core::ops::Bound::Included(prefix.as_str()),
                core::ops::Bound::Unbounded,
            ))
            .enumerate()
        {
            if scanned & 63 == 0 {
                self.tick()?;
            }
            if !k.starts_with(prefix.as_str()) {
                break;
            }
            if k.ends_with('>') {
                self.charge_alloc(core::mem::size_of::<&str>())?;
                out.push(k.as_str());
            }
        }
        Ok(out)
    }

    #[inline]
    pub(super) fn current_param(&self, index: usize) -> Option<&str> {
        self.param_stack
            .last()
            .and_then(|opt| opt.as_deref())
            .and_then(|frame| frame.get(index))
            .map(String::as_str)
    }

    /// Resolves positional capture backreference `$index` in the active capture
    /// scope using Raku/NQP `BACKREF` contiguous-run coalescing (returning `None`
    /// when the slot is unset or matched 0 times).
    #[inline]
    pub(super) fn current_backref_span(&self, index: usize) -> Option<(usize, usize)> {
        let target_slot = u16::try_from(index).ok()?;
        let target_scope = self.active_pos_scope;
        let slice = &self.pos_trail[self.pos_base..];
        let mut found: Option<(usize, usize)> = None;
        for entry in slice.iter().rev() {
            if entry.scope_id != target_scope || entry.slot != target_slot {
                continue;
            }
            match found {
                None => found = Some((entry.start, entry.end)),
                Some((cur_start, cur_end)) if entry.end == cur_start => {
                    found = Some((entry.start, cur_end));
                }
                Some(_) => break,
            }
        }
        found
    }

    /// Resolves positional capture backreference `$index` in the active rule scope
    /// directly as a zero-copy `&'a str` slice into `self.input`.
    #[inline]
    pub(super) fn current_backref(&self, index: usize) -> Option<&'a str> {
        let (s, e) = self.current_backref_span(index)?;
        self.input.get(s..e)
    }

    /// Materializes top-level (`scope_id == 0`) positional capture slots up to
    /// the highest captured slot (trimming trailing unset slots per Raku S05,
    /// preserving interior unset optional holes as `None`, and coalescing
    /// contiguous quantified runs identically to `current_backref_span`).
    pub(super) fn materialize_top_pos_slots(&self) -> Vec<Option<(usize, usize)>> {
        let mut max_slot: Option<usize> = None;
        for entry in &self.pos_trail {
            if entry.scope_id == 0 {
                let s = entry.slot as usize;
                max_slot = Some(max_slot.map_or(s, |m| m.max(s)));
            }
        }
        let Some(hi) = max_slot else {
            return Vec::new();
        };
        let mut slots: Vec<Option<(usize, usize)>> = alloc::vec![None; hi + 1];
        for (slot_idx, out_slot) in slots.iter_mut().enumerate() {
            let target = slot_idx as u16;
            let mut found: Option<(usize, usize)> = None;
            for entry in self.pos_trail.iter().rev() {
                if entry.scope_id != 0 || entry.slot != target {
                    continue;
                }
                match found {
                    None => found = Some((entry.start, entry.end)),
                    Some((cur_start, cur_end)) if entry.end == cur_start => {
                        found = Some((entry.start, cur_end));
                    }
                    Some(_) => break,
                }
            }
            *out_slot = found;
        }
        slots
    }

    /// Evaluates `<?eq($param, rhs)>` / `<!eq($param, rhs)>`, honoring `:i` and `:a`
    /// with zero heap allocation and step-budget charging.
    #[inline]
    pub(super) fn eval_param_eq(
        &mut self,
        index: usize,
        rhs: &RuleArg,
        positive: bool,
    ) -> Result<bool, RegexRuntimeError> {
        let frame = self.param_stack.last().and_then(|opt| opt.as_deref());
        let Some(lhs) = frame.and_then(|f| f.get(index)).map(String::as_str) else {
            return Ok(!positive);
        };
        let rhs_str = match rhs {
            RuleArg::Lit(s) => s.as_str(),
            RuleArg::Param(rhs_idx) => match frame.and_then(|f| f.get(*rhs_idx)).map(String::as_str)
            {
                Some(s) => s,
                None => return Ok(!positive),
            },
        };
        Ok(eq_param_strings_budgeted(lhs, rhs_str, self.flags, self.step_budget)? == positive)
    }

    /// Evaluates a subrule call's parameter frame with `alloc_budget` charging,
    /// returning `Ok(None)` if a referenced `RuleArg::Param` is unbound,
    /// `Ok(Some(None))` when unparameterized, or `Ok(Some(Some(arc)))` when bound
    /// (reusing `Arc::clone` in O(1) for `ForwardActiveFrame` or identity forwarding).
    pub(super) fn eval_param_frame(
        &mut self,
        args: SubruleArgs<'_>,
    ) -> Result<Option<Option<Arc<[String]>>>, RegexRuntimeError> {
        match args {
            SubruleArgs::ForwardActiveFrame => {
                Ok(Some(self.param_stack.last().cloned().flatten()))
            }
            SubruleArgs::Eval([]) => Ok(Some(None)),
            SubruleArgs::Eval(slice) => {
                // Fast O(1) zero-copy path when forwarding the exact active parameter frame
                // (e.g., recursive `<loop($delim)>` or `<wrap($open, $close)>`).
                if let Some(Some(cur)) = self.param_stack.last() {
                    if slice.len() == cur.len()
                        && slice
                            .iter()
                            .enumerate()
                            .all(|(idx, a)| matches!(a, RuleArg::Param(i) if *i == idx))
                    {
                        return Ok(Some(Some(Arc::clone(cur))));
                    }
                }
                let mut est_bytes = 32usize.saturating_add(slice.len().saturating_mul(24));
                for a in slice {
                    match a {
                        RuleArg::Lit(s) => est_bytes = est_bytes.saturating_add(s.len()),
                        RuleArg::Param(i) => {
                            let Some(val) = self.current_param(*i) else {
                                return Ok(None);
                            };
                            est_bytes = est_bytes.saturating_add(val.len());
                        }
                    }
                }
                self.charge_alloc(est_bytes)?;
                let mut v = Vec::with_capacity(slice.len());
                for a in slice {
                    match a {
                        RuleArg::Lit(s) => v.push(s.clone()),
                        RuleArg::Param(i) => {
                            let val = self.current_param(*i).unwrap();
                            v.push(val.to_string());
                        }
                    }
                }
                Ok(Some(Some(Arc::from(v.into_boxed_slice()))))
            }
        }
    }

    #[inline]
    pub(super) fn tick(&mut self) -> Result<(), RegexRuntimeError> {
        if *self.step_budget == 0 {
            return Err(RegexRuntimeError::StepBudgetExceeded);
        }
        *self.step_budget -= 1;
        Ok(())
    }

    #[inline]
    pub(super) fn note_failure(&mut self, pos: usize, node: &RxNode) {
        if !self.track_diagnostics || self.suppress_failures > 0 || pos < self.furthest_pos {
            return;
        }
        let Some(desc) = describe_expected_atom(node) else {
            return;
        };
        if pos > self.furthest_pos {
            self.furthest_pos = pos;
            self.furthest_rule.clone_from(&self.current_rule);
            self.furthest_expected.clear();
            self.furthest_expected.push(desc);
        } else if self.furthest_expected.len() < 12 && !self.furthest_expected.contains(&desc) {
            self.furthest_expected.push(desc);
        }
    }

    pub(super) fn note_failure_desc(&mut self, pos: usize, desc: String) {
        if !self.track_diagnostics || self.suppress_failures > 0 || pos < self.furthest_pos {
            return;
        }
        if pos > self.furthest_pos {
            self.furthest_pos = pos;
            self.furthest_rule.clone_from(&self.current_rule);
            self.furthest_expected.clear();
            self.furthest_expected.push(desc);
        } else if self.furthest_expected.len() < 12 && !self.furthest_expected.contains(&desc) {
            self.furthest_expected.push(desc);
        }
    }

    pub(super) fn record_committed_cand(&mut self, pos: usize, rule: String, expected: Vec<String>) {
        if !self.track_diagnostics || self.suppress_failures > 0 {
            return;
        }
        let cand = (pos, rule, expected);
        match &self.committed_fail {
            None => self.committed_fail = Some(cand),
            Some((prev_pos, _, _)) if cand.0 >= *prev_pos => self.committed_fail = Some(cand),
            _ => {}
        }
    }

    pub(super) fn record_goal_fail(
        &mut self,
        offset: usize,
        rule: String,
        goal_desc: String,
        open_desc: String,
        open_offset: usize,
    ) {
        if !self.track_diagnostics || self.suppress_failures > 0 {
            return;
        }
        let cand = GoalFail {
            offset,
            rule,
            goal_desc,
            open_desc,
            open_offset,
        };
        match &self.goal_fail {
            None => {
                self.goal_fail = Some(cand);
                self.goal_fail_seq = self.goal_fail_seq.wrapping_add(1);
            }
            Some(prev) if cand.offset >= prev.offset => {
                self.goal_fail = Some(cand);
                self.goal_fail_seq = self.goal_fail_seq.wrapping_add(1);
            }
            _ => {}
        }
    }

    pub(super) fn describe_goal_node(&self, node: &RxNode) -> String {
        match node {
            RxNode::PosCapture(_, inner)
            | RxNode::NamedCapture(_, inner)
            | RxNode::WithFlags { body: inner, .. } => self.describe_goal_node(inner),
            RxNode::ParamRef(idx) => match self.current_param(*idx) {
                Some(lit) => format!("'{}'", sanitize_display_snippet(lit)),
                None => format!("${}", idx),
            },
            RxNode::Backref(idx) => match self.current_backref(*idx) {
                Some(lit) => format!("'{}'", sanitize_display_snippet(lit)),
                None => format!("${}", idx),
            },
            RxNode::Literal(s) => format!("'{}'", sanitize_display_snippet(s)),
            RxNode::Seq(xs) => {
                let mut combined = String::new();
                let mut all_lit = !xs.is_empty();
                for x in xs {
                    match x {
                        RxNode::Literal(s) => combined.push_str(s),
                        RxNode::ParamRef(idx) => {
                            if let Some(s) = self.current_param(*idx) {
                                combined.push_str(s);
                            } else {
                                all_lit = false;
                                break;
                            }
                        }
                        RxNode::Backref(idx) => {
                            if let Some(s) = self.current_backref(*idx) {
                                combined.push_str(s);
                            } else {
                                all_lit = false;
                                break;
                            }
                        }
                        RxNode::SigSpace => {}
                        _ => {
                            all_lit = false;
                            break;
                        }
                    }
                }
                if all_lit && !combined.is_empty() {
                    format!("'{}'", sanitize_display_snippet(&combined))
                } else {
                    let parts: Vec<String> = xs
                        .iter()
                        .filter(|x| !matches!(x, RxNode::SigSpace))
                        .take(4)
                        .map(|x| self.describe_goal_node(x))
                        .collect();
                    if parts.is_empty() {
                        "closing goal".to_string()
                    } else {
                        parts.join(" ")
                    }
                }
            }
            other => describe_expected_atom(other).unwrap_or_else(|| "closing goal".to_string()),
        }
    }

    pub(super) fn describe_open_node(&self, open: &RxNode, start: usize, end: usize) -> String {
        match open {
            RxNode::PosCapture(_, inner)
            | RxNode::NamedCapture(_, inner)
            | RxNode::WithFlags { body: inner, .. } => {
                return self.describe_open_node(inner, start, end);
            }
            RxNode::Literal(s) => return format!("'{}'", sanitize_display_snippet(s)),
            RxNode::ParamRef(idx) => {
                if let Some(lit) = self.current_param(*idx) {
                    return format!("'{}'", sanitize_display_snippet(lit));
                }
            }
            RxNode::Backref(idx) => {
                if let Some(lit) = self.current_backref(*idx) {
                    return format!("'{}'", sanitize_display_snippet(lit));
                }
            }
            _ => {}
        }
        if let Some(desc) = describe_expected_atom(open) {
            return desc;
        }
        let slice = self.input.get(start..end).unwrap_or("");
        if slice.is_empty() {
            self.describe_goal_node(open)
        } else {
            format!("'{}'", sanitize_display_snippet(slice))
        }
    }

    pub(super) fn build_parse_error(&self, start_rule: &str) -> ParseError {
        if let Some(gf) = &self.goal_fail {
            if gf.offset >= self.furthest_pos
                && self
                    .committed_fail
                    .as_ref()
                    .is_none_or(|(cp, _, _)| gf.offset >= *cp)
            {
                let (line, col) = line_col_at(self.input, gf.offset);
                let (open_line, open_col) = line_col_at(self.input, gf.open_offset);
                let found = format_found_at(self.input, gf.offset);
                let rule = if gf.rule.is_empty() {
                    start_rule.to_string()
                } else {
                    gf.rule.clone()
                };
                let message = format!(
                    "Expected closing {} (to match {} at line {}:{}) in <{}> at line {}:{} (found {})",
                    gf.goal_desc, gf.open_desc, open_line, open_col, rule, line, col, found
                );
                return ParseError {
                    kind: ParseErrorKind::ParseError,
                    offset: gf.offset,
                    line,
                    col,
                    rule,
                    expected: alloc::vec![gf.goal_desc.clone()],
                    found,
                    committed: true,
                    message,
                };
            }
        }
        let (offset, rule, expected, committed) = if let Some((p, r, exp)) = &self.committed_fail {
            (*p, r.clone(), exp.clone(), true)
        } else {
            let r = if self.furthest_rule.is_empty() {
                start_rule.to_string()
            } else {
                self.furthest_rule.clone()
            };
            (self.furthest_pos, r, self.furthest_expected.clone(), false)
        };
        let (line, col) = line_col_at(self.input, offset);
        let found = format_found_at(self.input, offset);
        let message = if expected.is_empty() {
            format!(
                "Parse failed in <{}> at line {}:{} (found {})",
                rule, line, col, found
            )
        } else {
            format!(
                "Expected {} in <{}> at line {}:{} (found {})",
                expected.join(" or "),
                rule,
                line,
                col,
                found
            )
        };
        ParseError {
            kind: ParseErrorKind::ParseError,
            offset,
            line,
            col,
            rule,
            expected,
            found,
            committed,
            message,
        }
    }

    pub(super) fn match_top(
        &mut self,
        node: &RxNode,
        pos: usize,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.match_node(node, pos, 0)
    }



    #[inline]
    pub(super) fn rest_at(&self, pos: usize) -> &'a str {
        if pos >= self.match_end {
            ""
        } else {
            &self.input[pos..self.match_end]
        }
    }

    #[inline]
    pub(super) fn first_set_may_match_at(&self, fs: super::compiled::FirstSet, pos: usize) -> bool {
        if fs.nullable {
            return true;
        }
        let bytes = &self.input.as_bytes()[..self.match_end];
        let Some(&b) = bytes.get(pos) else {
            return false;
        };
        if b < 128 {
            if ((fs.ascii_mask >> b) & 1) != 0 {
                return true;
            }
            // In Unicode NFC/grapheme mode, an ASCII lead byte followed by a
            // non-ASCII combining mark (`>= 0x80`) or `\r` followed by `\n`
            // forms a multi-scalar grapheme cluster that can match non-ASCII
            // or negated grapheme classes (e.g. `"e\u{0301}"` -> `'é'`, `"\r\n"`
            // matching `<-[\r\n]>`). Checked unconditionally when `matches_non_ascii`
            // is true so nested `WithFlags` blocks remain sound too.
            fs.matches_non_ascii
                && bytes
                    .get(pos + 1)
                    .is_some_and(|&nb| nb >= 128 || (b == b'\r' && nb == b'\n'))
        } else {
            fs.matches_non_ascii
        }
    }

    /// Returns the NFC of a single grapheme cluster `g`, borrowing with zero
    /// allocation whenever `g` is already ASCII or passes `NFC_QC == Yes`.
    #[inline]
    pub(super) fn grapheme_nfc<'b>(&mut self, g: &'b str) -> Result<Cow<'b, str>, RegexRuntimeError> {
        if g.len() <= 1
            || is_nfc_quick_budgeted(g, self.step_budget)
                .map_err(|e| norm_err_to_regex(e, self.alloc_budget))?
                == NfcQuickCheck::Yes
        {
            return Ok(Cow::Borrowed(g));
        }
        let rem = self.alloc_budget.saturating_sub(self.alloc_used).max(256);
        let norm = normalize_nfc_budgeted(g, self.step_budget, rem)
            .map_err(|e| norm_err_to_regex(e, self.alloc_budget))?;
        Ok(Cow::Owned(norm))
    }

    #[inline]
    fn bytes_is_ascii_budgeted(&mut self, bytes: &[u8]) -> Result<bool, RegexRuntimeError> {
        for (idx, chunk) in bytes.chunks(64).enumerate() {
            if idx > 0 {
                self.tick()?;
            }
            if !chunk.is_ascii() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[inline]
    pub(super) fn match_literal(&mut self, lit: &str, pos: usize) -> Result<Option<usize>, RegexRuntimeError> {
        if lit.is_empty() {
            return Ok(Some(pos));
        }
        let rest = self.rest_at(pos);
        if self.flags.ascii {
            if !self.flags.ignore_case {
                if rest.len() < lit.len() {
                    return Ok(None);
                }
                let rb = rest.as_bytes();
                let lb = lit.as_bytes();
                let mut i = 0usize;
                while i < lb.len() {
                    let end = (i + 64).min(lb.len());
                    if i > 0 {
                        self.tick()?;
                    }
                    if rb[i..end] != lb[i..end] {
                        return Ok(None);
                    }
                    i = end;
                }
                return Ok(Some(pos + lit.len()));
            }
            let mut r_chars = rest.chars();
            let mut consumed = 0usize;
            let mut checked = 0usize;
            for lc in lit.chars() {
                checked += 1;
                if checked & 63 == 0 {
                    self.tick()?;
                }
                let Some(rc) = r_chars.next() else {
                    return Ok(None);
                };
                if !eq_char(rc, lc, true, true) {
                    return Ok(None);
                }
                consumed += rc.len_utf8();
            }
            return Ok(Some(pos + consumed));
        }

        // Default Raku S05 Unicode mode: grapheme-atomic + NFC canonical equivalence
        // (and Unicode §3.13 canonical caseless equivalence under `:i`).
        let bounded_input = &self.input[..self.match_end];
        if !self.flags.ignore_case {
            // Fast zero-alloc ASCII byte path when both `lit` and `rest` prefix match directly.
            let lb = lit.as_bytes();
            let rb = rest.as_bytes();
            if rb.len() >= lb.len() {
                let mut matched_exact = true;
                let mut prefix_all_ascii = true;
                let mut mismatch_byte = 0u8;
                let mut i = 0usize;
                while i < lb.len() {
                    if (i & 63) == 0 && i > 0 {
                        self.tick()?;
                    }
                    if lb[i] >= 0x80 {
                        prefix_all_ascii = false;
                    }
                    if rb[i] != lb[i] {
                        matched_exact = false;
                        mismatch_byte = rb[i];
                        break;
                    }
                    i += 1;
                }
                if matched_exact {
                    let end = pos + lit.len();
                    if is_grapheme_boundary_after(bounded_input, pos, end, self.step_budget)? {
                        return Ok(Some(end));
                    }
                    // Matched raw bytes landed mid-grapheme (e.g. `/e/` on `"e\u{0301}"` or
                    // `/\r/` on `"\r\n"`): cannot split an atomic grapheme cluster.
                    return Ok(None);
                }
                // If `lit` is pure ASCII and the mismatching input byte is also ASCII (not
                // followed by a combining mark), no canonical NFC match is possible.
                if prefix_all_ascii
                    && mismatch_byte < 0x80
                    && rb.get(i + 1).is_none_or(|&nb| nb < 0x80)
                    && self.bytes_is_ascii_budgeted(&lb[i..])?
                {
                    return Ok(None);
                }
            } else if self.bytes_is_ascii_budgeted(rb)? && self.bytes_is_ascii_budgeted(lb)? {
                return Ok(None);
            }

            // Grapheme-by-grapheme Unicode 17.0 canonical NFC comparison.
            let mut l_pos = 0usize;
            let mut r_pos = pos;
            let mut l_fwd_bytes = 0usize;
            let mut r_fwd_bytes = 0usize;
            let mut checked = 0usize;
            let rem_alloc = self.alloc_budget.saturating_sub(self.alloc_used).max(4096);
            while l_pos < lit.len() {
                checked += 1;
                if (checked & 15) == 0 {
                    self.tick()?;
                }
                let Some(l_end) = next_grapheme_end_budgeted(
                    lit,
                    l_pos,
                    &mut l_fwd_bytes,
                    self.step_budget,
                )
                .map_err(|_| RegexRuntimeError::StepBudgetExceeded)?
                else {
                    break;
                };
                let Some(r_end) = next_grapheme_end_budgeted(
                    bounded_input,
                    r_pos,
                    &mut r_fwd_bytes,
                    self.step_budget,
                )
                .map_err(|_| RegexRuntimeError::StepBudgetExceeded)?
                else {
                    return Ok(None);
                };
                let lg = &lit[l_pos..l_end];
                let rg = &bounded_input[r_pos..r_end];
                let eq = canon_eq_budgeted(lg, rg, self.step_budget, rem_alloc)
                    .map_err(|e| norm_err_to_regex(e, self.alloc_budget))?;
                if !eq {
                    return Ok(None);
                }
                l_pos = l_end;
                r_pos = r_end;
            }
            return Ok(Some(r_pos));
        }

        // Unicode `:i` (case-insensitive) mode: single-pass budgeted ASCII fast path.
        let lb = lit.as_bytes();
        let rb = rest.as_bytes();
        if rb.len() >= lb.len() {
            let mut all_ascii_match = true;
            let mut saw_non_ascii = false;
            let mut mismatch_idx = 0usize;
            for i in 0..lb.len() {
                if (i & 63) == 0 && i > 0 {
                    self.tick()?;
                }
                let l = lb[i];
                let r = rb[i];
                if l >= 0x80 || r >= 0x80 {
                    saw_non_ascii = true;
                    all_ascii_match = false;
                    break;
                }
                if !r.eq_ignore_ascii_case(&l) {
                    all_ascii_match = false;
                    mismatch_idx = i;
                    break;
                }
            }
            if all_ascii_match {
                let end = pos + lit.len();
                if is_grapheme_boundary_after(bounded_input, pos, end, self.step_budget)? {
                    return Ok(Some(end));
                }
                return Ok(None);
            }
            if !saw_non_ascii
                && rb.get(lb.len()).is_none_or(|&b| b < 0x80)
                && self.bytes_is_ascii_budgeted(&lb[mismatch_idx + 1..])?
                && self.bytes_is_ascii_budgeted(&rb[mismatch_idx + 1..lb.len()])?
            {
                return Ok(None);
            }
        }

        // General Unicode §3.13 canonical caseless grapheme-atomic matcher.
        let rem_alloc = self.alloc_budget.saturating_sub(self.alloc_used).max(4096);
        let lit_folded = canonical_casefold_budgeted(lit, self.step_budget, rem_alloc)
            .map_err(|e| norm_err_to_regex(e, self.alloc_budget))?;
        let mut matched_bytes = 0usize;
        let mut cur = pos;
        let mut checked = 0usize;
        while matched_bytes < lit_folded.len() {
            checked += 1;
            if (checked & 15) == 0 {
                self.tick()?;
            }
            let Some(g_end) =
                next_unit_end_budgeted(self.input, cur, self.match_end, false, self.step_budget)?
            else {
                return Ok(None);
            };
            let rg = &bounded_input[cur..g_end];
            let rg_folded = canonical_casefold_budgeted(rg, self.step_budget, rem_alloc)
                .map_err(|e| norm_err_to_regex(e, self.alloc_budget))?;
            if lit_folded[matched_bytes..].starts_with(rg_folded.as_str()) {
                matched_bytes += rg_folded.len();
                cur = g_end;
            } else {
                return Ok(None);
            }
        }
        Ok(Some(cur))
    }

    #[inline]
    fn char_before(&self, pos: usize) -> Option<char> {
        if pos > 0 {
            self.input[..pos].chars().next_back()
        } else {
            self.slice_ctx.prev_char
        }
    }

    #[inline]
    fn char_after(&self, pos: usize) -> Option<char> {
        if pos < self.input.len() {
            self.input[pos..].chars().next()
        } else {
            self.slice_ctx.next_char
        }
    }

    /// Base scalar of the unit immediately before `pos` (honoring grapheme
    /// boundaries in Unicode mode so `"cafe\u{0301}"` ends on a word character),
    /// with O(1) guaranteed UAX #29 boundary stop and budgeted stepping every
    /// 64 bytes on long combining clusters.
    #[inline]
    fn unit_base_before(&mut self, pos: usize) -> Result<Option<char>, RegexRuntimeError> {
        if self.flags.ascii {
            return Ok(self.char_before(pos));
        }
        if pos == 0 {
            return Ok(self.slice_ctx.prev_char);
        }
        let bytes = self.input.as_bytes();
        if bytes[pos - 1] < 0x80 {
            return Ok(Some(bytes[pos - 1] as char));
        }
        // Step backward to the nearest guaranteed UAX #29 grapheme break
        // (O(1) on ordinary non-ASCII text like `"é".repeat(50_000)`), charging
        // `self.tick()` every 64 bytes on degenerate multi-scalar clusters.
        let mut scan = pos;
        let mut back_bytes = 0usize;
        if let Some(mut cur_ch) = self.input[..scan].chars().next_back() {
            scan -= cur_ch.len_utf8();
            while scan > 0 {
                let Some(prev_ch) = self.input[..scan].chars().next_back() else {
                    break;
                };
                if is_guaranteed_grapheme_break(prev_ch, cur_ch) {
                    break;
                }
                back_bytes += prev_ch.len_utf8();
                if back_bytes >= 64 {
                    let steps = back_bytes / 64;
                    back_bytes %= 64;
                    if *self.step_budget < steps {
                        *self.step_budget = 0;
                        return Err(RegexRuntimeError::StepBudgetExceeded);
                    }
                    *self.step_budget -= steps;
                }
                cur_ch = prev_ch;
                scan -= prev_ch.len_utf8();
            }
        }
        let mut cur = scan;
        let mut last_start = scan;
        let mut fwd_bytes = 0usize;
        while cur < pos {
            last_start = cur;
            match next_grapheme_end_budgeted(
                &self.input[..pos],
                cur,
                &mut fwd_bytes,
                self.step_budget,
            )
            .map_err(|_| RegexRuntimeError::StepBudgetExceeded)?
            {
                Some(next) => {
                    cur = next;
                }
                None => break,
            }
        }
        Ok(self.input[last_start..pos]
            .chars()
            .next()
            .map(|c| canon_decomp_1(c).unwrap_or(c)))
    }

    /// Base scalar of the unit immediately starting at `pos`.
    #[inline]
    fn unit_base_after(&self, pos: usize) -> Option<char> {
        if self.flags.ascii {
            return self.char_after(pos);
        }
        self.char_after(pos)
            .map(|c| canon_decomp_1(c).unwrap_or(c))
    }

    pub(super) fn check_anchor(&mut self, anchor: Anchor, pos: usize) -> Result<bool, RegexRuntimeError> {
        Ok(match anchor {
            Anchor::StartOfString => pos == 0 && self.slice_ctx.at_doc_start,
            Anchor::EndOfString => pos == self.input.len() && self.slice_ctx.at_doc_end,
            Anchor::StartOfLine => {
                if pos == 0 {
                    self.slice_ctx.at_doc_start || self.slice_ctx.prev_char == Some('\n')
                } else {
                    self.input.as_bytes()[pos - 1] == b'\n'
                }
            }
            Anchor::EndOfLine => {
                let bytes = self.input.as_bytes();
                if pos == bytes.len() {
                    self.slice_ctx.at_doc_end
                        || matches!(self.slice_ctx.next_char, Some('\n' | '\r'))
                } else {
                    bytes[pos] == b'\n'
                        || (bytes[pos] == b'\r'
                            && (bytes.get(pos + 1) == Some(&b'\n')
                                || (pos + 1 == bytes.len()
                                    && self.slice_ctx.next_char == Some('\n'))))
                }
            }
            Anchor::WordBoundary => {
                let before = self
                    .unit_base_before(pos)?
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self
                    .unit_base_after(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before != after
            }
            Anchor::NonWordBoundary => {
                let before = self
                    .unit_base_before(pos)?
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self
                    .unit_base_after(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before == after
            }
            Anchor::LeftWordBoundary => {
                let before = self
                    .unit_base_before(pos)?
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self
                    .unit_base_after(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                !before && after
            }
            Anchor::RightWordBoundary => {
                let before = self
                    .unit_base_before(pos)?
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self
                    .unit_base_after(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before && !after
            }
        })
    }

    pub(super) fn match_default_ws(&mut self, pos: usize) -> Result<Option<usize>, RegexRuntimeError> {
        let ascii = self.flags.ascii;
        let before_word = self
            .unit_base_before(pos)?
            .is_some_and(|c| is_word_char(c, ascii));
        let after_word = self
            .unit_base_after(pos)
            .is_some_and(|c| is_word_char(c, ascii));
        // Raku `<ws>`: fails between two adjacent word characters without whitespace;
        // otherwise consumes `\s*`.
        if before_word && after_word {
            return Ok(None);
        }
        let mut cur = pos;
        let mut scanned = 0usize;
        while let Some(next_end) =
            next_unit_end_budgeted(self.input, cur, self.match_end, ascii, self.step_budget)?
        {
            let Some(ch) = self.input[cur..next_end].chars().next() else {
                break;
            };
            if is_ws_char(ch, ascii) {
                cur = next_end;
                scanned += 1;
                if scanned & 63 == 0 {
                    self.tick()?;
                }
            } else {
                break;
            }
        }
        Ok(Some(cur))
    }

    pub(super) fn match_builtin(
        &mut self,
        cls: BuiltinClass,
        pos: usize,
    ) -> Result<Option<usize>, RegexRuntimeError> {
        let ascii = self.flags.ascii;
        match cls {
            BuiltinClass::Ws => self.match_default_ws(pos),
            BuiltinClass::Ident => {
                let Some(first_end) = next_unit_end_budgeted(
                    self.input,
                    pos,
                    self.match_end,
                    ascii,
                    self.step_budget,
                )?
                else {
                    return Ok(None);
                };
                let first_raw = self.input[pos..first_end].chars().next().unwrap();
                let first = if ascii {
                    first_raw
                } else {
                    canon_decomp_1(first_raw).unwrap_or(first_raw)
                };
                let valid_first = if ascii {
                    first.is_ascii_alphabetic() || first == '_'
                } else {
                    first.is_alphabetic() || first == '_'
                };
                if !valid_first {
                    return Ok(None);
                }
                let mut cur = first_end;
                let mut scanned = 1usize;
                while let Some(next_end) = next_unit_end_budgeted(
                    self.input,
                    cur,
                    self.match_end,
                    ascii,
                    self.step_budget,
                )? {
                    let raw = self.input[cur..next_end].chars().next().unwrap();
                    let ch = if ascii {
                        raw
                    } else {
                        canon_decomp_1(raw).unwrap_or(raw)
                    };
                    if is_word_char(ch, ascii) {
                        cur = next_end;
                        scanned += 1;
                        if scanned & 63 == 0 {
                            self.tick()?;
                        }
                    } else {
                        break;
                    }
                }
                Ok(Some(cur))
            }
            other => {
                let Some(end) = next_unit_end_budgeted(
                    self.input,
                    pos,
                    self.match_end,
                    ascii,
                    self.step_budget,
                )?
                else {
                    return Ok(None);
                };
                let raw = self.input[pos..end].chars().next().unwrap();
                let ch = if ascii {
                    raw
                } else {
                    canon_decomp_1(raw).unwrap_or(raw)
                };
                if other.matches_char(ch, self.flags.ignore_case, ascii) {
                    Ok(Some(end))
                } else {
                    Ok(None)
                }
            }
        }
    }
}
