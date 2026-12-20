use alloc::{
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
    unicode::{eq_char, is_word_char, is_ws_char, FoldedChars},
};

mod engine;
mod ltm;
mod quant;

pub const DEFAULT_MAX_RULE_DEPTH: usize = 96;

/// Parameter-passing descriptor for subrule calls so `<*>` `ProtoDispatch`
/// forwards the active `Arc<[String]>` frame in O(1) with zero string copies.
#[derive(Clone, Copy)]
pub(super) enum SubruleArgs<'b> {
    Eval(&'b [RuleArg]),
    ForwardActiveFrame,
}

/// Zero-allocation, step-budgeted string equality honoring `:i` (`ignore_case`)
/// and `:a` (`ascii`), matching `Matcher::match_literal` semantics (including
/// full Unicode multi-scalar case folding).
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
    } else if flags.ascii {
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
    } else {
        let mut l_chars = lhs.chars();
        let mut r_chars = rhs.chars();
        let mut l_fold = FoldedChars::empty();
        let mut r_fold = FoldedChars::empty();
        let mut checked = 0usize;
        loop {
            let lc = match l_fold.next_char() {
                Some(c) => Some(c),
                None => match l_chars.next() {
                    Some(ch) => {
                        l_fold = FoldedChars::of(ch);
                        l_fold.next_char()
                    }
                    None => None,
                },
            };
            let rc = match r_fold.next_char() {
                Some(c) => Some(c),
                None => match r_chars.next() {
                    Some(ch) => {
                        r_fold = FoldedChars::of(ch);
                        r_fold.next_char()
                    }
                    None => None,
                },
            };
            match (lc, rc) {
                (None, None) => return Ok(true),
                (Some(a), Some(b)) => {
                    tick_every_64(&mut checked)?;
                    if a != b {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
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
    /// `true` once probing hits a procedural barrier (`::`, `:::`, lazy quant,
    /// `||`, or a backtracking sub-construct) so outer `Seq` probing stops here.
    terminated: bool,
}

impl LtmScore {
    const fn zero() -> Self {
        LtmScore {
            decl_len: 0,
            lit_prefix: 0,
            still_lit: true,
            terminated: false,
        }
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

    /// Collects all `<current_rule>:sym<...>` candidate rule names in the grammar.
    pub(super) fn proto_candidates(&self) -> Vec<String> {
        let prefix = format!("{}:sym<", self.current_rule);
        self.grammar
            .keys()
            .filter(|k| k.starts_with(&prefix) && k.ends_with('>'))
            .cloned()
            .collect()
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
        fs.may_match_at(&self.input[..self.match_end], pos)
    }

    #[inline]
    pub(super) fn match_literal(&mut self, lit: &str, pos: usize) -> Result<Option<usize>, RegexRuntimeError> {
        let rest = self.rest_at(pos);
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
            Ok(Some(pos + lit.len()))
        } else if self.flags.ascii {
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
            Ok(Some(pos + consumed))
        } else {
            // Streaming zero-allocation Unicode full case folding (`ß` <-> `ss`, `ﬁ` <-> `fi`, etc.).
            if lit.is_empty() {
                return Ok(Some(pos));
            }
            let mut l_chars = lit.chars();
            let mut r_chars = rest.chars();
            let mut l_fold = FoldedChars::empty();
            let mut r_fold = FoldedChars::empty();
            let mut consumed = 0usize;
            let mut checked = 0usize;
            loop {
                let lc = match l_fold.next_char() {
                    Some(c) => c,
                    None => match l_chars.next() {
                        Some(ch) => {
                            l_fold = FoldedChars::of(ch);
                            match l_fold.next_char() {
                                Some(c) => c,
                                None => continue,
                            }
                        }
                        None => {
                            // Succeed only on a whole input scalar boundary (never split e.g. `'ß'` -> `"ss"`).
                            return Ok(if r_fold.is_empty() {
                                Some(pos + consumed)
                            } else {
                                None
                            });
                        }
                    },
                };
                let rc = match r_fold.next_char() {
                    Some(c) => c,
                    None => match r_chars.next() {
                        Some(ch) => {
                            consumed += ch.len_utf8();
                            r_fold = FoldedChars::of(ch);
                            match r_fold.next_char() {
                                Some(c) => c,
                                None => return Ok(None),
                            }
                        }
                        None => return Ok(None),
                    },
                };
                checked += 1;
                if checked & 63 == 0 {
                    self.tick()?;
                }
                if lc != rc {
                    return Ok(None);
                }
            }
        }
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

    pub(super) fn check_anchor(&self, anchor: Anchor, pos: usize) -> bool {
        match anchor {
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
                    .char_before(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self
                    .char_after(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before != after
            }
            Anchor::NonWordBoundary => {
                let before = self
                    .char_before(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self
                    .char_after(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before == after
            }
            Anchor::LeftWordBoundary => {
                let before = self
                    .char_before(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self
                    .char_after(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                !before && after
            }
            Anchor::RightWordBoundary => {
                let before = self
                    .char_before(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self
                    .char_after(pos)
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before && !after
            }
        }
    }

    pub(super) fn match_default_ws(&mut self, pos: usize) -> Result<Option<usize>, RegexRuntimeError> {
        let ascii = self.flags.ascii;
        let before_word = self
            .char_before(pos)
            .is_some_and(|c| is_word_char(c, ascii));
        let after_word = self
            .char_after(pos)
            .is_some_and(|c| is_word_char(c, ascii));
        // Raku `<ws>`: fails between two adjacent word characters without whitespace;
        // otherwise consumes `\s*`.
        if before_word && after_word {
            return Ok(None);
        }
        let mut cur = pos;
        let mut scanned = 0usize;
        for ch in self.rest_at(cur).chars() {
            if is_ws_char(ch, ascii) {
                cur += ch.len_utf8();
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
        let rest = self.rest_at(pos);
        let ascii = self.flags.ascii;
        match cls {
            BuiltinClass::Ws => self.match_default_ws(pos),
            BuiltinClass::Ident => {
                let mut chars = rest.chars();
                let Some(first) = chars.next() else {
                    return Ok(None);
                };
                let valid_first = if ascii {
                    first.is_ascii_alphabetic() || first == '_'
                } else {
                    first.is_alphabetic() || first == '_'
                };
                if !valid_first {
                    return Ok(None);
                }
                let mut cur = pos + first.len_utf8();
                let mut scanned = 1usize;
                for ch in chars {
                    if is_word_char(ch, ascii) {
                        cur += ch.len_utf8();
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
                let Some(ch) = rest.chars().next() else {
                    return Ok(None);
                };
                if other.matches_char(ch, self.flags.ignore_case, ascii) {
                    Ok(Some(pos + ch.len_utf8()))
                } else {
                    Ok(None)
                }
            }
        }
    }
}
