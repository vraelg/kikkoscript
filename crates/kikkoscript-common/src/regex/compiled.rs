use alloc::{
    boxed::Box,
    collections::BTreeMap,
    format,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};

use super::{
    ast::{
        builtin_class_name, BuiltinClass, CharAtom, CharSet, CompositeCharClass, RegexFlags,
        RegexProgram, RxNode,
    },
    grammar::check_grammar_left_recursion_budgeted,
    matcher::{MatchSignal, Matcher},
    types::{
        runtime_err_to_parse_error, FlatScanResult, GrammarOptions, HighlightSpan, ParseError,
        ParseErrorKind, RegexRuntimeError, RuleId, SliceContext, SpanNode,
    },
};

/// Conservative 128-bit ASCII first-byte filter used to prune unreachable
/// `AltLongest` and `ProtoDispatch` branches in O(1) before running LTM probing.
///
/// Soundness invariant: every input byte that the pattern could possibly accept
/// as its first consumed byte MUST have its bit set (or `matches_non_ascii` for
/// bytes `>= 0x80`), and any pattern that may match 0 bytes MUST set `nullable`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FirstSet {
    /// Bit `b` (`0..128`) is set if the pattern may start with ASCII byte `b`.
    pub ascii_mask: u128,
    /// `true` if the pattern may start with a non-ASCII UTF-8 byte (`>= 0x80`).
    pub matches_non_ascii: bool,
    /// `true` if the pattern may match the empty string (0 bytes).
    pub nullable: bool,
}

impl FirstSet {
    /// Empty, non-nullable set (matches nothing).
    pub const fn empty() -> Self {
        FirstSet {
            ascii_mask: 0,
            matches_non_ascii: false,
            nullable: false,
        }
    }

    /// Empty, nullable set (matches zero bytes).
    pub const fn empty_nullable() -> Self {
        FirstSet {
            ascii_mask: 0,
            matches_non_ascii: false,
            nullable: true,
        }
    }

    /// Universal non-nullable set (matches any single UTF-8 scalar, including `\n`).
    pub const fn any_char() -> Self {
        FirstSet {
            ascii_mask: u128::MAX,
            matches_non_ascii: true,
            nullable: false,
        }
    }

    /// Universal nullable set (conservative fallback for dynamic runtime parameters).
    pub const fn any_nullable() -> Self {
        FirstSet {
            ascii_mask: u128::MAX,
            matches_non_ascii: true,
            nullable: true,
        }
    }

    /// Returns the union of two first sets.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        FirstSet {
            ascii_mask: self.ascii_mask | other.ascii_mask,
            matches_non_ascii: self.matches_non_ascii || other.matches_non_ascii,
            nullable: self.nullable || other.nullable,
        }
    }

    /// O(1) check whether the pattern could possibly start matching at `input[pos..]`.
    #[inline]
    pub fn may_match_at(self, input: &str, pos: usize) -> bool {
        if self.nullable {
            return true;
        }
        let Some(&b) = input.as_bytes().get(pos) else {
            return false;
        };
        if b < 128 {
            ((self.ascii_mask >> b) & 1) != 0
        } else {
            self.matches_non_ascii
        }
    }
}

/// Pre-indexed rule record stored inside a [`CompiledGrammar`].
#[derive(Debug, Clone)]
pub(super) struct CompiledRule {
    pub(super) id: RuleId,
    pub(super) name: String,
    pub(super) program: Arc<RegexProgram>,
    pub(super) first_set: FirstSet,
    pub(super) proto_candidates: Vec<RuleId>,
}

/// Pre-indexed, left-recursion-verified, `Send + Sync` compiled grammar ready
/// for O(1) rule dispatch, zero-scan `proto`/`multi` `:sym<...>` dispatch,
/// 128-bit ASCII `FirstSet` LTM branch pruning, and zero-allocation flat
/// [`HighlightSpan`] scanning.
#[derive(Debug, Clone)]
pub struct CompiledGrammar {
    /// Original rule map preserved for fallback compatibility with `Matcher`.
    rules_map: BTreeMap<String, Arc<RegexProgram>>,
    /// Dense rule array indexed by `RuleId.0`.
    pub(super) rules: Vec<CompiledRule>,
    /// Name -> dense `RuleId` lookup table.
    pub(super) name_to_id: BTreeMap<String, RuleId>,
    /// Precomputed `RuleId` for custom `"ws"` rule if defined.
    pub(super) ws_rule: Option<RuleId>,
    /// Precomputed `FirstSet` slices for `RxNode::AltLongest` nodes, keyed by
    /// `(owner_rule_id, pinned_slice_ptr)` so rules sharing an `Arc<RegexProgram>`
    /// never overwrite each other's `<*>`-dependent branch sets.
    pub(super) alt_first_sets: BTreeMap<(RuleId, usize), Vec<FirstSet>>,
}

impl CompiledGrammar {
    /// Compiles, verifies (static left-recursion check), and pre-indexes a grammar.
    pub fn compile(rules_map: BTreeMap<String, Arc<RegexProgram>>) -> Result<Self, RegexRuntimeError> {
        let mut budget = 5_000_000usize;
        Self::compile_budgeted(rules_map, &mut budget)
    }

    /// Extracts a `grammar Name do ... end` [`Data::Record`](crate::Data::Record)
    /// of [`Data::Regex`](crate::Data::Regex) rules and compiles it into a
    /// verified, pre-indexed [`CompiledGrammar`].
    pub fn from_data(data: &crate::Data) -> Result<Self, RegexRuntimeError> {
        let mut budget = 5_000_000usize;
        Self::from_data_budgeted(data, &mut budget)
    }

    /// Same as [`CompiledGrammar::from_data`], charging `step_budget` during
    /// left-recursion verification and `FirstSet` computation.
    pub fn from_data_budgeted(
        data: &crate::Data,
        step_budget: &mut usize,
    ) -> Result<Self, RegexRuntimeError> {
        let crate::Data::Record(rec) = data else {
            return Err(RegexRuntimeError::InvalidGrammar(format!(
                "expected a grammar Record of Regex rules, found {}",
                data.format_preview(128)
            )));
        };
        let mut rules_map = BTreeMap::new();
        for (k, v) in rec.iter() {
            match v {
                crate::Data::Regex(rx) => {
                    rules_map.insert(k.clone(), Arc::clone(rx));
                }
                other => {
                    return Err(RegexRuntimeError::InvalidGrammar(format!(
                        "grammar rule `{}` must be a Regex, found {}",
                        k,
                        other.format_preview(128)
                    )));
                }
            }
        }
        Self::compile_budgeted(rules_map, step_budget)
    }

    /// Same as [`CompiledGrammar::compile`], charging `step_budget` during static
    /// left-recursion verification and `FirstSet` fixed-point computation.
    pub fn compile_budgeted(
        rules_map: BTreeMap<String, Arc<RegexProgram>>,
        step_budget: &mut usize,
    ) -> Result<Self, RegexRuntimeError> {
        check_grammar_left_recursion_budgeted(&rules_map, step_budget)?;

        let mut rules: Vec<CompiledRule> = Vec::with_capacity(rules_map.len());
        let mut name_to_id: BTreeMap<String, RuleId> = BTreeMap::new();

        for (idx, (name, prog)) in rules_map.iter().enumerate() {
            let id = RuleId(idx as u32);
            name_to_id.insert(name.clone(), id);
            rules.push(CompiledRule {
                id,
                name: name.clone(),
                program: Arc::clone(prog),
                first_set: FirstSet::empty(),
                proto_candidates: Vec::new(),
            });
        }

        // Precompute `<rule>:sym<...>` proto candidate lists once in O(R^2) worst case
        // (typically tiny), avoiding per-dispatch `format!` and full-map scans.
        for i in 0..rules.len() {
            let prefix = format!("{}:sym<", rules[i].name);
            let mut cands = Vec::new();
            for r in &rules {
                if r.name.starts_with(&prefix) && r.name.ends_with('>') {
                    cands.push(r.id);
                }
            }
            rules[i].proto_candidates = cands;
        }

        let ws_rule = name_to_id.get("ws").copied();

        // Bounded fixed-point iteration to compute conservative `FirstSet` per rule.
        let mut rule_first: Vec<FirstSet> = vec![FirstSet::empty(); rules.len()];
        let max_passes = rules.len().saturating_add(2).min(128);
        for _ in 0..max_passes {
            let mut changed = false;
            for i in 0..rules.len() {
                let fs = compute_node_first_set(
                    &rules[i].program.root,
                    rules[i].program.flags,
                    i,
                    &rules,
                    &name_to_id,
                    ws_rule,
                    &rule_first,
                    step_budget,
                )?;
                let merged = rule_first[i].union(fs);
                if merged != rule_first[i] {
                    rule_first[i] = merged;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (i, fs) in rule_first.iter().copied().enumerate() {
            rules[i].first_set = fs;
        }

        // Precompute per-branch `FirstSet` tables for every `AltLongest` in the grammar.
        let mut alt_first_sets: BTreeMap<(RuleId, usize), Vec<FirstSet>> = BTreeMap::new();
        for i in 0..rules.len() {
            collect_alt_first_sets(
                &rules[i].program.root,
                rules[i].program.flags,
                i,
                &rules,
                &name_to_id,
                ws_rule,
                &rule_first,
                &mut alt_first_sets,
                step_budget,
            )?;
        }

        Ok(CompiledGrammar {
            rules_map,
            rules,
            name_to_id,
            ws_rule,
            alt_first_sets,
        })
    }

    /// Returns the number of rules in this compiled grammar.
    #[inline]
    pub fn rule_count(&self) -> usize {
        self.rules.len()
    }

    /// Resolves a rule name to its dense [`RuleId`].
    #[inline]
    pub fn rule_id(&self, name: &str) -> Option<RuleId> {
        self.name_to_id.get(name).copied()
    }

    /// Returns the rule name for `id`, or `None` if out of bounds.
    #[inline]
    pub fn rule_name(&self, id: RuleId) -> Option<&str> {
        self.rules.get(id.0 as usize).map(|r| r.name.as_str())
    }

    /// Returns the precomputed [`FirstSet`] for `id`.
    #[inline]
    pub fn first_set(&self, id: RuleId) -> Option<FirstSet> {
        self.rules.get(id.0 as usize).map(|r| r.first_set)
    }

    /// Returns the precomputed `:sym<...>` candidate [`RuleId`] slice for `proto` rule `id`.
    #[inline]
    pub fn proto_candidates(&self, id: RuleId) -> &[RuleId] {
        self.rules
            .get(id.0 as usize)
            .map_or(&[], |r| r.proto_candidates.as_slice())
    }

    /// Returns the underlying immutable rule map.
    #[inline]
    pub fn rules_map(&self) -> &BTreeMap<String, Arc<RegexProgram>> {
        &self.rules_map
    }

    /// Returns the declared named parameter list for rule `id` (empty if unparameterized).
    #[inline]
    pub fn rule_params(&self, id: RuleId) -> &[String] {
        self.rules
            .get(id.0 as usize)
            .map_or(&[], |r| r.program.params.as_slice())
    }

    #[inline]
    pub(super) fn rule(&self, id: RuleId) -> &CompiledRule {
        &self.rules[id.0 as usize]
    }

    #[inline]
    pub(super) fn alt_branch_first_sets(
        &self,
        owner: RuleId,
        branches: &[RxNode],
    ) -> Option<&[FirstSet]> {
        let key = (owner, branches.as_ptr() as usize);
        self.alt_first_sets.get(&key).map(Vec::as_slice)
    }

    /// Parses `input` starting at byte 0 with `start_rule` using the pre-indexed
    /// `CompiledGrammar` fast paths, returning a zero-copy [`SpanNode`] tree or
    /// detailed [`ParseError`].
    pub fn parse_spans(
        &self,
        start_rule: &str,
        input: &str,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<SpanNode, Box<ParseError>> {
        if input.len() > options.max_bytes {
            return Err(Box::new(ParseError {
                kind: ParseErrorKind::InputTooLarge,
                offset: 0,
                line: 1,
                col: 1,
                rule: start_rule.to_string(),
                expected: Vec::new(),
                found: format!("{} bytes", input.len()),
                committed: false,
                message: format!(
                    "Input length ({} bytes) exceeds grammar max_bytes limit ({} bytes)",
                    input.len(),
                    options.max_bytes
                ),
            }));
        }

        let Some(root_id) = self.rule_id(start_rule) else {
            let err = RegexRuntimeError::MissingRule(start_rule.to_string());
            return Err(Box::new(runtime_err_to_parse_error(&err, start_rule, input, 0)));
        };
        let root_rule = self.rule(root_id);

        let initial_outer = *step_budget;
        let mut effective_budget = initial_outer.min(options.max_steps);

        let mut matcher = Matcher::new(
            input,
            &self.rules_map,
            root_rule.program.flags,
            &mut effective_budget,
            options.max_depth.max(1),
            options.max_alloc_bytes,
            false,
            start_rule,
        );
        matcher.max_lookbehind_bytes = options.max_lookbehind_bytes;
        matcher.compiled = Some(self);
        matcher.current_rule_id = Some(root_id);

        let res = matcher.match_top(&root_rule.program.root, 0);
        let remaining_budget = *matcher.step_budget;
        let consumed = initial_outer
            .min(options.max_steps)
            .saturating_sub(remaining_budget);
        *step_budget = initial_outer.saturating_sub(consumed);

        match res {
            Ok(MatchSignal::Matched(end)) => {
                let (m_start, m_end) = matcher.effective_match_bounds(0, end);
                let mut captures = BTreeMap::new();
                let mut captures_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
                for (k, s, e) in core::mem::take(&mut matcher.cap_trail) {
                    captures_all.entry(k.clone()).or_default().push((s, e));
                    captures.insert(k, (s, e));
                }
                Ok(SpanNode {
                    rule: start_rule.to_string(),
                    alias: None,
                    start: m_start,
                    end: m_end,
                    captures,
                    captures_all,
                    children: matcher.child_trail,
                })
            }
            Ok(_) => Err(Box::new(matcher.build_parse_error(start_rule))),
            Err(rt_err) => {
                let pos = matcher.furthest_pos;
                Err(Box::new(runtime_err_to_parse_error(&rt_err, start_rule, input, pos)))
            }
        }
    }

    /// Matches a single rule (`rule_id`, with optional runtime `params`) at
    /// `start_offset` in flat-span highlight mode, appending any matched
    /// [`HighlightSpan`]s to `out_spans` and returning the match end offset on hit.
    #[allow(clippy::too_many_arguments)]
    pub fn match_rule_highlights_at(
        &self,
        rule_id: RuleId,
        params: &[String],
        input: &str,
        start_offset: usize,
        slice_ctx: SliceContext,
        options: GrammarOptions,
        step_budget: &mut usize,
        out_spans: &mut Vec<HighlightSpan>,
    ) -> Result<Option<usize>, RegexRuntimeError> {
        if input.len() > options.max_bytes {
            return Err(RegexRuntimeError::InputTooLarge(options.max_bytes));
        }
        if start_offset > input.len() || !input.is_char_boundary(start_offset) {
            return Ok(None);
        }
        let Some(root_rule) = self.rules.get(rule_id.0 as usize) else {
            return Err(RegexRuntimeError::MissingRule(format!("RuleId({})", rule_id.0)));
        };

        let initial_outer = *step_budget;
        let mut effective_budget = initial_outer.min(options.max_steps);

        let mut matcher = Matcher::new(
            input,
            &self.rules_map,
            root_rule.program.flags,
            &mut effective_budget,
            options.max_depth.max(1),
            options.max_alloc_bytes,
            false,
            "",
        );
        matcher.max_lookbehind_bytes = options.max_lookbehind_bytes;
        matcher.slice_ctx = slice_ctx;
        matcher.track_diagnostics = false;
        matcher.flat_spans = true;
        matcher.record_pos_in_flat = root_rule.program.has_backrefs;
        matcher.compiled = Some(self);
        matcher.current_rule_id = Some(rule_id);
        if !params.is_empty() {
            matcher
                .param_stack
                .push(Some(Arc::from(params.to_vec().into_boxed_slice())));
        }

        let res = matcher.match_top(&root_rule.program.root, start_offset);
        let remaining_budget = *matcher.step_budget;
        let consumed = initial_outer
            .min(options.max_steps)
            .saturating_sub(remaining_budget);
        *step_budget = initial_outer.saturating_sub(consumed);

        match res? {
            MatchSignal::Matched(end) => {
                let (m_start, m_end) = matcher.effective_match_bounds(start_offset, end);
                out_spans.extend(matcher.span_trail);
                if m_end > m_start {
                    out_spans.push(HighlightSpan {
                        rule_id,
                        depth: 0,
                        start: m_start,
                        end: m_end,
                    });
                }
                Ok(Some(end))
            }
            _ => Ok(None),
        }
    }

    /// Scans `input[start_offset..end_offset]` in flat, zero-`SpanNode` highlight
    /// mode using the pre-indexed `CompiledGrammar` fast paths (`RuleId` dispatch,
    /// precomputed `proto_map`, and 128-bit `FirstSet` branch pruning).
    #[allow(clippy::too_many_arguments)]
    pub fn scan_highlights(
        &self,
        token_rule: RuleId,
        input: &str,
        start_offset: usize,
        end_offset: usize,
        slice_ctx: SliceContext,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<FlatScanResult, RegexRuntimeError> {
        self.scan_highlights_with_params(
            token_rule,
            &[],
            input,
            start_offset,
            end_offset,
            slice_ctx,
            options,
            step_budget,
        )
    }

    /// Same as [`CompiledGrammar::scan_highlights`], passing lexical `params`
    /// (`$0`, `$1`, ...) to `token_rule` (e.g., for parameterized heredoc or raw-string states).
    #[allow(clippy::too_many_arguments)]
    pub fn scan_highlights_with_params(
        &self,
        token_rule: RuleId,
        params: &[String],
        input: &str,
        start_offset: usize,
        end_offset: usize,
        slice_ctx: SliceContext,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<FlatScanResult, RegexRuntimeError> {
        if input.len() > options.max_bytes {
            return Err(RegexRuntimeError::InputTooLarge(options.max_bytes));
        }
        let Some(root_rule) = self.rules.get(token_rule.0 as usize) else {
            return Err(RegexRuntimeError::MissingRule(format!(
                "RuleId({})",
                token_rule.0
            )));
        };

        let initial_outer = *step_budget;
        let mut effective_budget = initial_outer.min(options.max_steps);

        let limit = end_offset.min(input.len());
        let mut pos = start_offset.min(limit);
        while pos < limit && !input.is_char_boundary(pos) {
            pos += 1;
        }

        let mut skipped: Vec<(usize, usize)> = Vec::new();
        let mut truncated_by: Option<RegexRuntimeError> = None;

        let mut matcher = Matcher::new(
            input,
            &self.rules_map,
            root_rule.program.flags,
            &mut effective_budget,
            options.max_depth.max(1),
            options.max_alloc_bytes,
            false,
            "",
        );
        matcher.max_lookbehind_bytes = options.max_lookbehind_bytes;
        matcher.slice_ctx = slice_ctx;
        matcher.track_diagnostics = false;
        matcher.flat_spans = true;
        matcher.record_pos_in_flat = root_rule.program.has_backrefs;
        matcher.compiled = Some(self);
        matcher.current_rule_id = Some(token_rule);
        if !params.is_empty() {
            matcher
                .param_stack
                .push(Some(Arc::from(params.to_vec().into_boxed_slice())));
        }

        while pos < limit {
            let mark_len = matcher.span_trail.len();
            matcher.pos_trail.clear();
            matcher.pos_base = 0;
            matcher.active_pos_scope = 0;
            matcher.next_pos_scope = 1;
            matcher.record_pos_in_flat = root_rule.program.has_backrefs;
            matcher.cap_start_override = None;
            matcher.cap_end_override = None;
            match matcher.match_top(&root_rule.program.root, pos) {
                Ok(MatchSignal::Matched(end)) if end > pos => {
                    let (m_start, m_end) = matcher.effective_match_bounds(pos, end);
                    if let Err(err) = matcher.push_highlight_span(token_rule, 0, m_start, m_end) {
                        truncated_by = Some(err);
                        break;
                    }
                    pos = end;
                }
                Ok(_) => {
                    matcher.span_trail.truncate(mark_len);
                    let ch_len = input[pos..].chars().next().map_or(1, char::len_utf8);
                    let next_pos = (pos + ch_len).min(limit);
                    if let Some(last) = skipped.last_mut() {
                        if last.1 == pos {
                            last.1 = next_pos;
                        } else {
                            skipped.push((pos, next_pos));
                        }
                    } else {
                        skipped.push((pos, next_pos));
                    }
                    pos = next_pos;
                }
                Err(err) => {
                    matcher.span_trail.truncate(mark_len);
                    truncated_by = Some(err);
                    break;
                }
            }
        }

        let spans = matcher.span_trail;
        let remaining_budget = *matcher.step_budget;
        let consumed = initial_outer
            .min(options.max_steps)
            .saturating_sub(remaining_budget);
        *step_budget = initial_outer.saturating_sub(consumed);

        Ok(FlatScanResult {
            spans,
            skipped,
            end_offset: pos,
            truncated_by,
        })
    }
}

fn tick_budget(step_budget: &mut usize) -> Result<(), RegexRuntimeError> {
    if *step_budget == 0 {
        return Err(RegexRuntimeError::StepBudgetExceeded);
    }
    *step_budget -= 1;
    Ok(())
}

fn builtin_first_set(cls: BuiltinClass, flags: RegexFlags) -> FirstSet {
    match cls {
        BuiltinClass::Ws => {
            let mut mask = 0u128;
            for b in 0u8..128 {
                if BuiltinClass::Space.matches_char(b as char, false, flags.ascii) {
                    mask |= 1u128 << b;
                }
            }
            FirstSet {
                ascii_mask: mask,
                matches_non_ascii: !flags.ascii,
                nullable: true,
            }
        }
        BuiltinClass::Ident => {
            let mut mask = 0u128;
            for b in b'a'..=b'z' {
                mask |= 1u128 << b;
            }
            for b in b'A'..=b'Z' {
                mask |= 1u128 << b;
            }
            mask |= 1u128 << b'_';
            FirstSet {
                ascii_mask: mask,
                matches_non_ascii: !flags.ascii,
                nullable: false,
            }
        }
        other => {
            let mut mask = 0u128;
            for b in 0u8..128 {
                if other.matches_char(b as char, flags.ignore_case, flags.ascii) {
                    mask |= 1u128 << b;
                }
            }
            let non_ascii = if flags.ascii {
                false
            } else {
                !matches!(other, BuiltinClass::XDigit)
            };
            FirstSet {
                ascii_mask: mask,
                matches_non_ascii: non_ascii,
                nullable: false,
            }
        }
    }
}

/// ASCII bytes that have a non-ASCII Unicode 17.0 canonical singleton decomposition
/// (`U+037E` -> `';'`, `U+212A` -> `'K'`, `U+1FEF` -> ``'`'``).
const ASCII_CANON_SINGLETON_MASK: u128 = (1u128 << b';') | (1u128 << b'K') | (1u128 << b'`');

fn charset_first_set(set: &CharSet, flags: RegexFlags) -> FirstSet {
    let mask = set.ascii_mask(flags.ignore_case, flags.ascii);
    let matches_non_ascii = if set.negated
        || (!flags.ascii && (flags.ignore_case || (mask & ASCII_CANON_SINGLETON_MASK) != 0))
    {
        true
    } else {
        set.chars.iter().any(|c| !c.is_ascii())
            || set.ranges.iter().any(|&(lo, hi)| !lo.is_ascii() || !hi.is_ascii())
    };
    FirstSet {
        ascii_mask: mask,
        matches_non_ascii,
        nullable: false,
    }
}

fn composite_class_first_set(cc: &CompositeCharClass, flags: RegexFlags) -> FirstSet {
    let mut mask = 0u128;
    for b in 0u8..128 {
        let hit = if flags.ascii {
            cc.matches(b as char, flags.ignore_case, true)
        } else {
            let mut buf = [0u8; 4];
            let s = (b as char).encode_utf8(&mut buf);
            cc.matches_grapheme(s, flags.ignore_case)
        };
        if hit {
            mask |= 1u128 << b;
        }
    }
    let matches_non_ascii = if cc.negated || (!flags.ascii && (mask & ASCII_CANON_SINGLETON_MASK) != 0) {
        true
    } else {
        cc.terms.iter().any(|(is_add, atom)| {
            if !*is_add {
                return false;
            }
            match atom {
                CharAtom::Builtin(cls) => builtin_first_set(*cls, flags).matches_non_ascii,
                CharAtom::Set(set) => charset_first_set(set, flags).matches_non_ascii,
            }
        })
    };
    FirstSet {
        ascii_mask: mask,
        matches_non_ascii,
        nullable: false,
    }
}

fn literal_first_set(lit: &str, flags: RegexFlags) -> FirstSet {
    let Some(ch) = lit.chars().next() else {
        return FirstSet::empty_nullable();
    };
    if !flags.ignore_case {
        if ch.is_ascii() {
            let b = ch as u8;
            let bit = 1u128 << b;
            // In Unicode mode:
            // - ASCII bytes `';'`, `'K'`, ``'`'`` match non-ASCII canonical singletons.
            // - An ASCII char followed by a non-ASCII combining mark (`"e\u{0301}"`)
            //   can match a precomposed non-ASCII character (`"é"`).
            let matches_non_ascii = !flags.ascii
                && ((bit & ASCII_CANON_SINGLETON_MASK) != 0
                    || lit.as_bytes().get(1).is_some_and(|&nb| nb >= 128));
            FirstSet {
                ascii_mask: bit,
                matches_non_ascii,
                nullable: false,
            }
        } else {
            let mut mask = 0u128;
            if !flags.ascii {
                if let Some(canon) = crate::unicode::norm::canon_decomp_1(ch) {
                    if canon.is_ascii() {
                        mask |= 1u128 << (canon as u8);
                    }
                }
            }
            FirstSet {
                ascii_mask: mask,
                matches_non_ascii: true,
                nullable: false,
            }
        }
    } else if flags.ascii {
        if ch.is_ascii() {
            let lo = ch.to_ascii_lowercase() as u8;
            let hi = ch.to_ascii_uppercase() as u8;
            FirstSet {
                ascii_mask: (1u128 << lo) | (1u128 << hi),
                matches_non_ascii: false,
                nullable: false,
            }
        } else {
            FirstSet {
                ascii_mask: 0,
                matches_non_ascii: true,
                nullable: false,
            }
        }
    } else {
        let mut mask = 0u128;
        if ch.is_ascii() {
            mask |= 1u128 << (ch.to_ascii_lowercase() as u8);
            mask |= 1u128 << (ch.to_ascii_uppercase() as u8);
        } else {
            if let Some(canon) = crate::unicode::norm::canon_decomp_1(ch) {
                if canon.is_ascii() {
                    mask |= 1u128 << (canon.to_ascii_lowercase() as u8);
                    mask |= 1u128 << (canon.to_ascii_uppercase() as u8);
                }
            }
            if let Some(first_folded) = super::unicode::FoldedChars::of(ch).next_char() {
                // Non-ASCII scalars whose Unicode CaseFolding.txt C+F expansion begins
                // with an ASCII scalar (`ﬁ` -> `fi`, `ß` -> `ss`, `ſ` -> `s`, `K` -> `k`,
                // `ẖ` -> `h\u{0331}`, etc.) can match ASCII lead bytes under `:i`.
                if first_folded.is_ascii() {
                    mask |= 1u128 << (first_folded.to_ascii_lowercase() as u8);
                    mask |= 1u128 << (first_folded.to_ascii_uppercase() as u8);
                }
            }
        }
        // Conservative on non-ASCII under full Unicode casefold (`ss` <-> `ß`, `fi` <-> `ﬁ`, etc.).
        FirstSet {
            ascii_mask: mask,
            matches_non_ascii: true,
            nullable: false,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn compute_node_first_set(
    node: &RxNode,
    flags: RegexFlags,
    cur_rule_idx: usize,
    rules: &[CompiledRule],
    name_to_id: &BTreeMap<String, RuleId>,
    ws_rule: Option<RuleId>,
    rule_first: &[FirstSet],
    step_budget: &mut usize,
) -> Result<FirstSet, RegexRuntimeError> {
    tick_budget(step_budget)?;
    Ok(match node {
        RxNode::Empty
        | RxNode::Anchor(_)
        | RxNode::Commit
        | RxNode::CommitRule
        | RxNode::CaptureStart
        | RxNode::CaptureEnd
        | RxNode::Lookahead { .. }
        | RxNode::Lookbehind { .. }
        | RxNode::ParamEq { .. } => FirstSet::empty_nullable(),
        RxNode::ParamRef(_) | RxNode::Backref(_) => FirstSet::any_nullable(),
        RxNode::Literal(s) => literal_first_set(s, flags),
        RxNode::AnyChar => FirstSet::any_char(),
        RxNode::LogicalNewline => {
            let mask = (1u128 << b'\n') | (1u128 << b'\r') | (1u128 << 0x0B) | (1u128 << 0x0C);
            FirstSet {
                ascii_mask: mask,
                matches_non_ascii: !flags.ascii,
                nullable: false,
            }
        }
        RxNode::NotNewline => {
            let nl = (1u128 << b'\n') | (1u128 << b'\r') | (1u128 << 0x0B) | (1u128 << 0x0C);
            FirstSet {
                ascii_mask: !nl,
                matches_non_ascii: true,
                nullable: false,
            }
        }
        RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
            if let Some(ws_id) = ws_rule {
                rule_first[ws_id.0 as usize]
            } else {
                builtin_first_set(BuiltinClass::Ws, flags)
            }
        }
        RxNode::Builtin(cls) => {
            let bname = builtin_class_name(*cls);
            if let Some(&rid) = name_to_id.get(bname) {
                rule_first[rid.0 as usize]
            } else {
                builtin_first_set(*cls, flags)
            }
        }
        RxNode::CharBuiltin(cls) => builtin_first_set(*cls, flags),
        RxNode::NegBuiltin(cls) => {
            let pos = builtin_first_set(*cls, flags);
            FirstSet {
                ascii_mask: !pos.ascii_mask,
                matches_non_ascii: true,
                nullable: false,
            }
        }
        RxNode::Class(set) => charset_first_set(set, flags),
        RxNode::CompositeClass(cc) => composite_class_first_set(cc, flags),
        RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => compute_node_first_set(
            inner,
            flags,
            cur_rule_idx,
            rules,
            name_to_id,
            ws_rule,
            rule_first,
            step_budget,
        )?,
        RxNode::WithFlags { flags: f, body } => compute_node_first_set(
            body,
            *f,
            cur_rule_idx,
            rules,
            name_to_id,
            ws_rule,
            rule_first,
            step_budget,
        )?,
        RxNode::Seq(items) => {
            let mut acc = FirstSet::empty();
            let mut all_null = true;
            for item in items {
                let item_fs = compute_node_first_set(
                    item,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    step_budget,
                )?;
                acc.ascii_mask |= item_fs.ascii_mask;
                acc.matches_non_ascii |= item_fs.matches_non_ascii;
                if !item_fs.nullable {
                    all_null = false;
                    break;
                }
            }
            acc.nullable = all_null;
            acc
        }
        RxNode::AltOrdered(branches) | RxNode::AltLongest(branches) => {
            let mut acc = FirstSet::empty();
            for b in branches {
                let b_fs = compute_node_first_set(
                    b,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    step_budget,
                )?;
                acc = acc.union(b_fs);
            }
            acc
        }
        RxNode::ConjOrdered(branches) | RxNode::ConjLongest(branches) => {
            if branches.is_empty() {
                FirstSet::empty_nullable()
            } else {
                // Every branch must match at `pos`: intersect non-nullable sets, or
                // fall back to conservative union if all branches are nullable.
                let mut sets = Vec::with_capacity(branches.len());
                for b in branches {
                    sets.push(compute_node_first_set(
                        b,
                        flags,
                        cur_rule_idx,
                        rules,
                        name_to_id,
                        ws_rule,
                        rule_first,
                        step_budget,
                    )?);
                }
                let all_nullable = sets.iter().all(|s| s.nullable);
                if all_nullable {
                    let mut acc = FirstSet::empty_nullable();
                    for s in sets {
                        acc = acc.union(s);
                    }
                    acc
                } else {
                    let mut mask = u128::MAX;
                    let mut non_ascii = true;
                    for s in &sets {
                        if !s.nullable {
                            mask &= s.ascii_mask;
                            non_ascii &= s.matches_non_ascii;
                        }
                    }
                    FirstSet {
                        ascii_mask: mask,
                        matches_non_ascii: non_ascii,
                        nullable: false,
                    }
                }
            }
        }
        RxNode::Goal {
            open,
            goal,
            inner,
            sigspace,
            ..
        } => {
            let mut acc = compute_node_first_set(
                open,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                step_budget,
            )?;
            if acc.nullable {
                acc.nullable = false;
                let mut still_null = true;
                if *sigspace {
                    let ws_fs = if let Some(ws_id) = ws_rule {
                        rule_first[ws_id.0 as usize]
                    } else {
                        builtin_first_set(BuiltinClass::Ws, flags)
                    };
                    acc.ascii_mask |= ws_fs.ascii_mask;
                    acc.matches_non_ascii |= ws_fs.matches_non_ascii;
                    still_null &= ws_fs.nullable;
                }
                if still_null {
                    let inner_fs = compute_node_first_set(
                        inner,
                        flags,
                        cur_rule_idx,
                        rules,
                        name_to_id,
                        ws_rule,
                        rule_first,
                        step_budget,
                    )?;
                    acc.ascii_mask |= inner_fs.ascii_mask;
                    acc.matches_non_ascii |= inner_fs.matches_non_ascii;
                    still_null &= inner_fs.nullable;
                }
                if still_null {
                    let goal_fs = compute_node_first_set(
                        goal,
                        flags,
                        cur_rule_idx,
                        rules,
                        name_to_id,
                        ws_rule,
                        rule_first,
                        step_budget,
                    )?;
                    acc.ascii_mask |= goal_fs.ascii_mask;
                    acc.matches_non_ascii |= goal_fs.matches_non_ascii;
                    still_null &= goal_fs.nullable;
                }
                acc.nullable = still_null;
            }
            acc
        }
        RxNode::Quant { body, min, sep, .. } => {
            let mut fs = compute_node_first_set(
                body,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                step_budget,
            )?;
            if *min == 0 {
                fs.nullable = true;
            } else if fs.nullable && *min >= 2 {
                if let Some(s) = sep {
                    let sep_fs = compute_node_first_set(
                        s,
                        flags,
                        cur_rule_idx,
                        rules,
                        name_to_id,
                        ws_rule,
                        rule_first,
                        step_budget,
                    )?;
                    fs.ascii_mask |= sep_fs.ascii_mask;
                    fs.matches_non_ascii |= sep_fs.matches_non_ascii;
                    fs.nullable = sep_fs.nullable;
                }
            }
            fs
        }
        RxNode::Subrule {
            name,
            zero_width,
            negated,
            ..
        } => {
            if *zero_width || *negated {
                FirstSet::empty_nullable()
            } else if let Some(&rid) = name_to_id.get(name.as_str()) {
                rule_first[rid.0 as usize]
            } else if let Some(cls) = BuiltinClass::from_name(name.as_str()) {
                builtin_first_set(cls, flags)
            } else {
                FirstSet::any_char()
            }
        }
        RxNode::ProtoDispatch => {
            let mut acc = FirstSet::empty();
            for &cand_id in &rules[cur_rule_idx].proto_candidates {
                acc = acc.union(rule_first[cand_id.0 as usize]);
            }
            acc
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn collect_alt_first_sets(
    node: &RxNode,
    flags: RegexFlags,
    cur_rule_idx: usize,
    rules: &[CompiledRule],
    name_to_id: &BTreeMap<String, RuleId>,
    ws_rule: Option<RuleId>,
    rule_first: &[FirstSet],
    out: &mut BTreeMap<(RuleId, usize), Vec<FirstSet>>,
    step_budget: &mut usize,
) -> Result<(), RegexRuntimeError> {
    tick_budget(step_budget)?;
    match node {
        RxNode::AltLongest(branches) => {
            let key = (rules[cur_rule_idx].id, branches.as_ptr() as usize);
            let mut bsets = Vec::with_capacity(branches.len());
            for b in branches {
                bsets.push(compute_node_first_set(
                    b,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    step_budget,
                )?);
                collect_alt_first_sets(
                    b,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    out,
                    step_budget,
                )?;
            }
            out.insert(key, bsets);
        }
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::ConjOrdered(xs)
        | RxNode::ConjLongest(xs) => {
            for x in xs {
                collect_alt_first_sets(
                    x,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    out,
                    step_budget,
                )?;
            }
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            collect_alt_first_sets(
                open,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                out,
                step_budget,
            )?;
            collect_alt_first_sets(
                inner,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                out,
                step_budget,
            )?;
            collect_alt_first_sets(
                goal,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                out,
                step_budget,
            )?;
        }
        RxNode::Quant { body, sep, .. } => {
            collect_alt_first_sets(
                body,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                out,
                step_budget,
            )?;
            if let Some(s) = sep {
                collect_alt_first_sets(
                    s,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    out,
                    step_budget,
                )?;
            }
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => {
            collect_alt_first_sets(
                inner,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                out,
                step_budget,
            )?;
        }
        RxNode::WithFlags { flags: f, body } => {
            collect_alt_first_sets(
                body,
                *f,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                out,
                step_budget,
            )?;
        }
        _ => {}
    }
    Ok(())
}
