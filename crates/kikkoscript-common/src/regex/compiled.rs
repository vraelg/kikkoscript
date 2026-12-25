use alloc::{
    boxed::Box,
    collections::BTreeMap,
    format,
    string::String,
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
    types::{
        DfaBranchInspection, DfaRejectReason, DfaSiteInspection, DfaTableInspection, DfaTelemetry,
        FlatCst, FlatScanResult, GrammarInspection, GrammarOptions, HighlightSpan, ParseError,
        RegexRuntimeError, RuleId, RuleInspection, SliceContext, SpanNode, TraceEvent,
    },
    vm::{
        compile_compiled_grammar_bounded,
        ir::{builtin_ascii_mask, compute_composite_ascii_masks},
        ltm_dfa::EMIT_RULE_NONE,
        BytecodeModule,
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

    /// O(1) check whether the pattern could possibly start matching at `input[pos..]`,
    /// accounting for Unicode NFC combining marks following an ASCII base byte and
    /// 2-scalar `\r\n` grapheme clusters.
    #[inline]
    pub fn may_match_at(self, input: &str, pos: usize) -> bool {
        if self.nullable {
            return true;
        }
        let bytes = input.as_bytes();
        let Some(&b) = bytes.get(pos) else {
            return false;
        };
        if b < 128 {
            if ((self.ascii_mask >> b) & 1) != 0 {
                return true;
            }
            if self.matches_non_ascii {
                if let Some(&nb) = bytes.get(pos + 1) {
                    if nb >= 128 || (b == b'\r' && nb == b'\n') {
                        return true;
                    }
                }
            }
            false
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

/// Pre-indexed, left-recursion-verified, `Send + Sync` compiled grammar backed
/// by a flat-arena bytecode module and Hybrid LTM-DFA declarative-prefix tables
/// for O(1) rule dispatch, zero-scan `proto`/`multi` `:sym<...>` dispatch,
/// 128-bit ASCII `FirstSet` branch pruning, and zero-allocation flat
/// [`HighlightSpan`] scanning.
#[derive(Debug, Clone)]
pub struct CompiledGrammar {
    /// Original immutable rule map.
    rules_map: BTreeMap<String, Arc<RegexProgram>>,
    /// Dense rule array indexed by `RuleId.0`.
    pub(super) rules: Vec<CompiledRule>,
    /// Name -> dense `RuleId` lookup table.
    pub(super) name_to_id: BTreeMap<String, RuleId>,
    /// Compiled flat-arena bytecode module executed by the non-recursive VM.
    pub(super) bytecode: BytecodeModule,
    /// Estimated heap footprint (bytes) of this compiled grammar for cache accounting.
    compiled_bytes: usize,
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
        Self::compile_inner(rules_map, step_budget, None)
    }

    /// Same as [`CompiledGrammar::compile_budgeted`], also bounding heap allocations
    /// during grammar indexing and bytecode compilation by `max_alloc_bytes`.
    pub fn compile_budgeted_bounded(
        rules_map: BTreeMap<String, Arc<RegexProgram>>,
        step_budget: &mut usize,
        max_alloc_bytes: usize,
    ) -> Result<Self, RegexRuntimeError> {
        Self::compile_inner(rules_map, step_budget, Some(max_alloc_bytes))
    }

    fn compile_inner(
        rules_map: BTreeMap<String, Arc<RegexProgram>>,
        step_budget: &mut usize,
        alloc_budget: Option<usize>,
    ) -> Result<Self, RegexRuntimeError> {
        check_grammar_left_recursion_budgeted(&rules_map, step_budget)?;

        let mut alloc_used = 0usize;
        let charge_alloc = |used: &mut usize, bytes: usize| -> Result<(), RegexRuntimeError> {
            let next = used.saturating_add(bytes);
            if let Some(cap) = alloc_budget {
                if next > cap {
                    return Err(RegexRuntimeError::OutputLimitExceeded(cap));
                }
            }
            *used = next;
            Ok(())
        };

        let base_est = rules_map
            .len()
            .saturating_mul(
                core::mem::size_of::<CompiledRule>()
                    .saturating_add(core::mem::size_of::<(String, RuleId)>())
                    .saturating_add(24),
            )
            .saturating_add(
                rules_map
                    .keys()
                    .fold(0usize, |acc, k| acc.saturating_add(k.len().saturating_mul(2))),
            );
        charge_alloc(&mut alloc_used, base_est)?;

        let mut rules: Vec<CompiledRule> = Vec::with_capacity(rules_map.len());
        let mut name_to_id: BTreeMap<String, RuleId> = BTreeMap::new();

        for (idx, (name, prog)) in rules_map.iter().enumerate() {
            let rid = u32::try_from(idx)
                .map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
            let id = RuleId(rid);
            name_to_id.insert(name.clone(), id);
            rules.push(CompiledRule {
                id,
                name: name.clone(),
                program: Arc::clone(prog),
                first_set: FirstSet::empty(),
                proto_candidates: Vec::new(),
            });
        }

        // Precompute `<rule>:sym<...>` proto candidate lists via binary search over
        // `rules` (which is already sorted by `BTreeMap` key order) in O(R log R + C).
        for i in 0..rules.len() {
            tick_budget(step_budget)?;
            let prefix = format!("{}:sym<", rules[i].name);
            let start = rules.partition_point(|r| r.name.as_str() < prefix.as_str());
            let mut cands = Vec::new();
            for r in &rules[start..] {
                if !r.name.starts_with(&prefix) {
                    break;
                }
                tick_budget(step_budget)?;
                if r.name.ends_with('>') {
                    charge_alloc(&mut alloc_used, core::mem::size_of::<RuleId>())?;
                    cands.push(r.id);
                }
            }
            rules[i].proto_candidates = cands;
        }

        let ws_rule = name_to_id.get("ws").copied();

        // Bounded fixed-point pass computing transitive `MissingRule` and `Commit`/`CommitRule`
        // presence per rule (used to keep Lookahead/Lookbehind and Conjunction FirstSets exact).
        charge_alloc(
            &mut alloc_used,
            rules
                .len()
                .saturating_mul(core::mem::size_of::<bool>().saturating_mul(2))
                .saturating_add(rules.len().saturating_mul(core::mem::size_of::<FirstInfo>())),
        )?;
        let mut rule_has_missing: Vec<bool> = vec![false; rules.len()];
        let mut rule_has_cut: Vec<bool> = vec![false; rules.len()];
        let max_passes = rules.len().saturating_add(2).min(128);
        let mut side_effects_converged = false;
        for _ in 0..max_passes {
            let mut changed = false;
            for i in 0..rules.len() {
                tick_budget(step_budget)?;
                let (m, c) = scan_node_side_effects(
                    &rules[i].program.root,
                    i,
                    &rules,
                    &name_to_id,
                    ws_rule,
                    &rule_has_missing,
                    &rule_has_cut,
                    0,
                    step_budget,
                )?;
                if m && !rule_has_missing[i] {
                    rule_has_missing[i] = true;
                    changed = true;
                }
                if c && !rule_has_cut[i] {
                    rule_has_cut[i] = true;
                    changed = true;
                }
            }
            if !changed {
                side_effects_converged = true;
                break;
            }
        }
        if !side_effects_converged {
            // Fail closed on unconverged chains (> 128 passes) so pruning never
            // skips a reachable `MissingRule` or `Commit`/`CommitRule` barrier.
            rule_has_missing.fill(true);
            rule_has_cut.fill(true);
        }

        // Bounded fixed-point iteration to compute conservative `FirstSet` (and
        // zero-offset LTM/cut barrier reachability) per rule.
        let mut rule_first: Vec<FirstInfo> = vec![FirstInfo::empty(); rules.len()];
        let mut first_converged = false;
        for _ in 0..max_passes {
            let mut changed = false;
            for i in 0..rules.len() {
                let info = compute_node_first_set(
                    &rules[i].program.root,
                    rules[i].program.flags,
                    i,
                    &rules,
                    &name_to_id,
                    ws_rule,
                    &rule_first,
                    &rule_has_missing,
                    &rule_has_cut,
                    step_budget,
                )?;
                let merged = rule_first[i].union(info);
                if merged != rule_first[i] {
                    rule_first[i] = merged;
                    changed = true;
                }
            }
            if !changed {
                first_converged = true;
                break;
            }
        }
        if !first_converged {
            // Fail closed: mark unconverged deep chains completely unprunable so
            // compiled execution preserves 100% parity with uncompiled matching.
            rule_first.fill(FirstInfo::missing_rule());
            rule_has_missing.fill(true);
            rule_has_cut.fill(true);
        }
        for (i, info) in rule_first.iter().copied().enumerate() {
            rules[i].first_set = info.set;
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
                &rule_has_missing,
                &rule_has_cut,
                &mut alt_first_sets,
                step_budget,
                &mut alloc_used,
                alloc_budget,
            )?;
        }

        let use_first_sets = !rule_has_missing.iter().any(|&b| b);
        let rem_alloc = alloc_budget.map(|cap| cap.saturating_sub(alloc_used));
        let (bytecode, bc_bytes) = compile_compiled_grammar_bounded(
            &rules,
            &name_to_id,
            ws_rule,
            &alt_first_sets,
            use_first_sets,
            step_budget,
            rem_alloc,
        )
        .map_err(|err| match (err, alloc_budget) {
            (RegexRuntimeError::OutputLimitExceeded(_), Some(cap)) => {
                RegexRuntimeError::OutputLimitExceeded(cap)
            }
            (other, _) => other,
        })?;

        let compiled_bytes = alloc_used
            .saturating_add(bc_bytes)
            .saturating_add(core::mem::size_of::<CompiledGrammar>());

        Ok(CompiledGrammar {
            rules_map,
            rules,
            name_to_id,
            bytecode,
            compiled_bytes,
        })
    }

    /// Returns the estimated heap footprint (in bytes) of this compiled grammar.
    #[inline]
    pub fn compiled_bytes(&self) -> usize {
        self.compiled_bytes
    }

    /// Returns a clone of this compiled grammar with LTM byte-transition DFAs
    /// disabled, forcing all `AltLongest` and `ProtoDispatch` dispatch sites
    /// onto the bytecode LTM prober for differential verification.
    pub fn without_ltm_dfa(&self) -> Self {
        let mut cloned = self.clone();
        cloned.bytecode.dfa_enabled = false;
        cloned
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

    /// Resolves an interned string ID from [`FlatCstNode::alias_id`](super::FlatCstNode::alias_id)
    /// or [`FlatCap::name_id`](super::FlatCap::name_id), or `None` if out of bounds.
    #[inline]
    pub fn str_at(&self, id: u32) -> Option<&str> {
        self.bytecode.get_str(id)
    }

    /// Returns the interned string ID for `s` in this compiled grammar's string
    /// pool in `O(log S)` time, or `None` if `s` was not interned.
    #[inline]
    pub fn str_id(&self, s: &str) -> Option<u32> {
        self.bytecode.str_id(s)
    }

    /// Returns the number of interned strings in this compiled grammar's string pool.
    #[inline]
    pub fn string_count(&self) -> usize {
        self.bytecode.string_count()
    }

    /// Returns `true` if any LTM-DFA site on this compiled grammar was rejected
    /// due to a DFA byte budget limit, without allocating an inspection snapshot.
    #[inline]
    pub fn has_dfa_budget_rejection(&self) -> bool {
        self.bytecode.dfa_budget_rejected
    }

    /// Returns the declared `:sym<...>` literal for rule `id`, if any.
    #[inline]
    pub fn rule_sym_literal(&self, id: RuleId) -> Option<&str> {
        self.rules
            .get(id.0 as usize)
            .and_then(|r| r.program.sym_literal.as_deref())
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

    /// Returns a full structural and LTM-DFA inspection snapshot of this compiled grammar.
    pub fn inspect(&self) -> GrammarInspection {
        let rules = self
            .rules
            .iter()
            .map(|r| {
                let rm = self.bytecode.rule(r.id);
                RuleInspection {
                    id: r.id,
                    name: r.name.clone(),
                    entry_pc: rm.entry_pc,
                    op_count: rm.end_pc.saturating_sub(rm.entry_pc) as usize,
                    flags: r.program.flags,
                    sym_literal: r.program.sym_literal.clone(),
                    params: r.program.params.clone(),
                    first_set: r.first_set,
                    proto_candidates: r
                        .proto_candidates
                        .iter()
                        .map(|&cid| (cid, self.rules[cid.0 as usize].name.clone()))
                        .collect(),
                }
            })
            .collect();

        let dfa_sites = self
            .bytecode
            .dfa_sites
            .iter()
            .map(|rec| {
                let owner_rule = self.rules[rec.owner_rule_id.0 as usize].name.clone();
                let (table, reject_reason) = if !self.bytecode.dfa_enabled && rec.dfa_id.is_some() {
                    (None, Some(DfaRejectReason::Disabled))
                } else if let Some(dfa_id) = rec.dfa_id {
                    let dfa = &self.bytecode.ltm_dfas[dfa_id as usize];
                    let mut guard_masks = vec![0u16; dfa.branch_meta.len()];
                    for acc in &dfa.accept_pool {
                        if let Some(slot) = guard_masks.get_mut(acc.branch_idx as usize) {
                            *slot |= acc.guard;
                        }
                    }
                    let branches = dfa
                        .branch_meta
                        .iter()
                        .enumerate()
                        .map(|(bi, &meta)| DfaBranchInspection {
                            branch_idx: bi as u16,
                            flags: meta.flags,
                            pure_flat: meta.is_pure_flat(),
                            pure_cst: meta.is_pure_cst(),
                            infallible: meta.is_infallible(),
                            single_rule_span: meta.single_rule_span().is_some(),
                            emit_rule: (meta.emit_rule != EMIT_RULE_NONE)
                                .then(|| self.rule_name(RuleId(meta.emit_rule)).map(String::from))
                                .flatten(),
                            guard_mask: guard_masks[bi],
                        })
                        .collect();
                    (
                        Some(DfaTableInspection {
                            dfa_id,
                            state_count: dfa.state_accepts.len(),
                            num_classes: dfa.num_classes,
                            heap_bytes: dfa.heap_bytes(),
                            all_ascii_mode: dfa.all_ascii_mode,
                            max_call_depth: dfa.max_call_depth,
                            uses_sub_vm: dfa.uses_sub_vm,
                            branches,
                        }),
                        None,
                    )
                } else {
                    (None, rec.reject_reason.clone())
                };
                DfaSiteInspection {
                    owner_rule,
                    site_kind: rec.site_kind,
                    site_pc: rec.site_pc,
                    branch_count: rec.branch_count,
                    table,
                    reject_reason,
                }
            })
            .collect();

        let dfa_heap_bytes = if self.bytecode.dfa_enabled {
            self.bytecode
                .ltm_dfas
                .iter()
                .fold(0usize, |acc, d| acc.saturating_add(d.heap_bytes()))
        } else {
            0
        };

        GrammarInspection {
            rules,
            dfa_sites,
            dfa_heap_bytes,
            bytecode_ops: self.bytecode.ops.len(),
        }
    }

    /// Formats a human-readable bytecode disassembly of `rule_name`, or `None`
    /// if no rule with that name exists in this grammar.
    pub fn disassemble_rule(&self, rule_name: &str) -> Option<String> {
        let rid = self.rule_id(rule_name)?;
        self.bytecode.disassemble_rule(rid)
    }

    #[inline]
    pub(super) fn get_rule(&self, id: RuleId) -> Option<&CompiledRule> {
        self.rules.get(id.0 as usize)
    }

    /// Parses `input` starting at byte 0 with `start_rule`, returning a compact
    /// arena-allocated [`FlatCst`] with zero intermediate [`SpanNode`] allocations.
    pub fn parse_flat_cst(
        &self,
        start_rule: &str,
        input: &str,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<Result<FlatCst, ParseError>, RegexRuntimeError> {
        self.bytecode
            .parse_flat_cst(start_rule, input, options, step_budget)
    }

    /// Iteratively converts a [`FlatCst`] produced by this grammar into a
    /// [`SpanNode`] tree while enforcing `max_alloc_bytes`.
    pub fn flat_cst_to_span_node(
        &self,
        cst: &FlatCst,
        max_alloc_bytes: usize,
    ) -> Result<SpanNode, RegexRuntimeError> {
        cst.to_span_node(&self.bytecode, max_alloc_bytes)
    }

    /// Parses `input` starting at byte 0 with `start_rule` while recording
    /// opt-in runtime [`DfaTelemetry`] counters and bounded fallback samples.
    pub fn parse_spans_with_telemetry(
        &self,
        start_rule: &str,
        input: &str,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<(Result<SpanNode, ParseError>, DfaTelemetry), RegexRuntimeError> {
        self.bytecode
            .parse_spans_with_telemetry(start_rule, input, options, step_budget)
    }

    /// Parses `input` starting at byte 0 with `start_rule` using the compiled
    /// flat-bytecode non-recursive VM, returning a zero-copy [`SpanNode`] tree
    /// or detailed [`ParseError`].
    pub fn parse_spans(
        &self,
        start_rule: &str,
        input: &str,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<SpanNode, Box<ParseError>> {
        self.bytecode
            .parse_spans_traced::<false>(start_rule, input, options, step_budget)
            .0
    }

    /// Parses `input` starting at byte 0 with `start_rule`, optionally recording
    /// a [`TraceEvent`] log when `record_trace` is `true`.
    pub fn parse_spans_traced(
        &self,
        start_rule: &str,
        input: &str,
        options: GrammarOptions,
        step_budget: &mut usize,
        record_trace: bool,
    ) -> (Result<SpanNode, Box<ParseError>>, Vec<TraceEvent>) {
        if record_trace {
            self.bytecode
                .parse_spans_traced::<true>(start_rule, input, options, step_budget)
        } else {
            self.bytecode
                .parse_spans_traced::<false>(start_rule, input, options, step_budget)
        }
    }

    /// Matches a single rule (`rule_id`, with optional runtime `params`) at
    /// `start_offset` in flat-span highlight mode on the non-recursive VM,
    /// appending any matched [`HighlightSpan`]s to `out_spans` and returning
    /// the match end offset on hit.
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
        self.bytecode.match_rule_highlights_at(
            rule_id,
            params,
            input,
            start_offset,
            slice_ctx,
            options,
            step_budget,
            out_spans,
        )
    }

    /// Scans `input[start_offset..end_offset]` in flat, zero-`SpanNode` highlight
    /// mode using the pre-indexed `CompiledGrammar` bytecode VM.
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
        self.bytecode.scan_highlights_mapped(
            token_rule,
            params,
            None,
            None,
            input,
            start_offset,
            end_offset,
            slice_ctx,
            options,
            step_budget,
        )
    }

    /// Same as [`CompiledGrammar::scan_highlights_with_params`], skipping span
    /// emission and allocation billing for any [`RuleId`] listed in
    /// `transparent_rules` (e.g., outer wrapper `tok` or whitespace `ws` rules).
    #[allow(clippy::too_many_arguments)]
    pub fn scan_highlights_filtered(
        &self,
        token_rule: RuleId,
        params: &[String],
        transparent_rules: &[RuleId],
        input: &str,
        start_offset: usize,
        end_offset: usize,
        slice_ctx: SliceContext,
        options: GrammarOptions,
        step_budget: &mut usize,
    ) -> Result<FlatScanResult, RegexRuntimeError> {
        if transparent_rules.is_empty() {
            return self.scan_highlights_with_params(
                token_rule,
                params,
                input,
                start_offset,
                end_offset,
                slice_ctx,
                options,
                step_budget,
            );
        }
        let words = self.rules.len().div_ceil(64).max(1);
        let mask_bytes = words.saturating_mul(core::mem::size_of::<u64>());
        if mask_bytes > options.max_alloc_bytes {
            return Err(RegexRuntimeError::OutputLimitExceeded(options.max_alloc_bytes));
        }
        let mut mask = vec![0u64; words];
        for &rid in transparent_rules {
            let idx = rid.0 as usize;
            if let Some(w) = mask.get_mut(idx >> 6) {
                *w |= 1u64 << (idx & 63);
            }
        }
        let forwarded_opts = GrammarOptions {
            max_alloc_bytes: options.max_alloc_bytes.saturating_sub(mask_bytes),
            ..options
        };
        self.bytecode.scan_highlights_mapped(
            token_rule,
            params,
            None,
            Some(&mask),
            input,
            start_offset,
            end_offset,
            slice_ctx,
            forwarded_opts,
            step_budget,
        )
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
        BuiltinClass::Ws => FirstSet {
            ascii_mask: builtin_ascii_mask(BuiltinClass::Space, false),
            matches_non_ascii: !flags.ascii,
            nullable: true,
        },
        BuiltinClass::Ident => FirstSet {
            ascii_mask: builtin_ascii_mask(BuiltinClass::Alpha, false) | (1u128 << b'_'),
            matches_non_ascii: !flags.ascii,
            nullable: false,
        },
        other => {
            let non_ascii = if flags.ascii {
                false
            } else {
                !matches!(other, BuiltinClass::XDigit)
            };
            FirstSet {
                ascii_mask: builtin_ascii_mask(other, flags.ignore_case),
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
    let mut mask = set.ascii_mask(flags.ignore_case, flags.ascii);
    // In Unicode grapheme-atomic mode, `\r\n` is a 2-scalar grapheme cluster
    // and therefore always matches any negated `<-[...]>` class.
    if !flags.ascii && set.negated {
        mask |= 1u128 << b'\r';
    }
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
    let (cs_a, ci_a, cs_u, ci_u) = compute_composite_ascii_masks(cc);
    let mut mask = match (flags.ascii, flags.ignore_case) {
        (true, false) => cs_a,
        (true, true) => ci_a,
        (false, false) => cs_u,
        (false, true) => ci_u,
    };
    if !flags.ascii && cc.matches_grapheme("\r\n", flags.ignore_case) {
        mask |= 1u128 << b'\r';
    }
    let has_subtracted_term = !flags.ascii && cc.terms.iter().any(|(is_add, _)| !*is_add);
    let matches_non_ascii = if cc.negated
        || has_subtracted_term
        || (!flags.ascii && (mask & ASCII_CANON_SINGLETON_MASK) != 0)
    {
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

/// Internal fixed-point carrier pairing a conservative [`FirstSet`] with
/// whether the node can hit an LTM declarative or ambiguity barrier (`::`,
/// `:::`, frugal quantifier, unset backref, nullable `||` / `&&` / `~`,
/// multi-nullable `|` / `<*>`, or ambiguous zero-width quantifier) or a
/// runtime `MissingRule` error before consuming input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FirstInfo {
    set: FirstSet,
    barrier_at_zero: bool,
    may_error_at_zero: bool,
}

impl FirstInfo {
    const fn empty() -> Self {
        FirstInfo {
            set: FirstSet::empty(),
            barrier_at_zero: false,
            may_error_at_zero: false,
        }
    }

    const fn from_set(set: FirstSet) -> Self {
        FirstInfo {
            set,
            barrier_at_zero: false,
            may_error_at_zero: false,
        }
    }

    const fn barrier() -> Self {
        FirstInfo {
            set: FirstSet::empty_nullable(),
            barrier_at_zero: true,
            may_error_at_zero: false,
        }
    }

    const fn missing_rule() -> Self {
        FirstInfo {
            set: FirstSet::any_nullable(),
            barrier_at_zero: true,
            may_error_at_zero: true,
        }
    }

    const fn union(self, other: Self) -> Self {
        let barrier = self.barrier_at_zero || other.barrier_at_zero;
        let may_err = self.may_error_at_zero || other.may_error_at_zero;
        let mut set = self.set.union(other.set);
        if barrier || may_err {
            set.nullable = true;
        }
        FirstInfo {
            set,
            barrier_at_zero: barrier,
            may_error_at_zero: may_err,
        }
    }
}

/// Returns `(may_raise_missing_rule, may_emit_cut)` anywhere inside `node`,
/// transitively consulting `rule_has_missing` and `rule_has_cut`, while
/// charging `step_budget` on every AST node visited.
#[allow(clippy::too_many_arguments)]
fn scan_node_side_effects(
    node: &RxNode,
    cur_rule_idx: usize,
    rules: &[CompiledRule],
    name_to_id: &BTreeMap<String, RuleId>,
    ws_rule: Option<RuleId>,
    rule_has_missing: &[bool],
    rule_has_cut: &[bool],
    depth: usize,
    step_budget: &mut usize,
) -> Result<(bool, bool), RegexRuntimeError> {
    tick_budget(step_budget)?;
    if depth > 64 {
        return Ok((true, true));
    }
    Ok(match node {
        RxNode::Commit | RxNode::CommitRule => (false, true),
        RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
            if let Some(ws_id) = ws_rule {
                (rule_has_missing[ws_id.0 as usize], rule_has_cut[ws_id.0 as usize])
            } else {
                (false, false)
            }
        }
        RxNode::Builtin(cls) => {
            let bname = builtin_class_name(*cls);
            if let Some(&rid) = name_to_id.get(bname) {
                (rule_has_missing[rid.0 as usize], rule_has_cut[rid.0 as usize])
            } else {
                (false, false)
            }
        }
        RxNode::Subrule { name, args, .. } => {
            if let Some(&rid) = name_to_id.get(name.as_str()) {
                (rule_has_missing[rid.0 as usize], rule_has_cut[rid.0 as usize])
            } else if args.is_empty() && BuiltinClass::from_name(name.as_str()).is_some() {
                (false, false)
            } else {
                (true, false)
            }
        }
        RxNode::ProtoDispatch => {
            let mut m = false;
            let mut c = false;
            for &cand_id in &rules[cur_rule_idx].proto_candidates {
                tick_budget(step_budget)?;
                m |= rule_has_missing[cand_id.0 as usize];
                c |= rule_has_cut[cand_id.0 as usize];
            }
            (m, c)
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. } => scan_node_side_effects(
            inner,
            cur_rule_idx,
            rules,
            name_to_id,
            ws_rule,
            rule_has_missing,
            rule_has_cut,
            depth + 1,
            step_budget,
        )?,
        RxNode::Lookahead { body: inner, .. } | RxNode::Lookbehind { body: inner, .. } => {
            // Lookarounds swallow cuts internally, but propagate MissingRule errors.
            let (m, _) = scan_node_side_effects(
                inner,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_has_missing,
                rule_has_cut,
                depth + 1,
                step_budget,
            )?;
            (m, false)
        }
        RxNode::Seq(items)
        | RxNode::AltOrdered(items)
        | RxNode::AltLongest(items)
        | RxNode::ConjOrdered {
            branches: items, ..
        }
        | RxNode::ConjLongest {
            branches: items, ..
        } => {
            let mut m = false;
            let mut c = false;
            for n in items {
                let (nm, nc) = scan_node_side_effects(
                    n,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_has_missing,
                    rule_has_cut,
                    depth + 1,
                    step_budget,
                )?;
                m |= nm;
                c |= nc;
            }
            (m, c)
        }
        RxNode::Quant { body, sep, .. } => {
            let (mut m, mut c) = scan_node_side_effects(
                body,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_has_missing,
                rule_has_cut,
                depth + 1,
                step_budget,
            )?;
            if let Some(s) = sep.as_deref() {
                let (sm, sc) = scan_node_side_effects(
                    s,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_has_missing,
                    rule_has_cut,
                    depth + 1,
                    step_budget,
                )?;
                m |= sm;
                c |= sc;
            }
            (m, c)
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            let (m1, c1) = scan_node_side_effects(
                open,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_has_missing,
                rule_has_cut,
                depth + 1,
                step_budget,
            )?;
            let (m2, c2) = scan_node_side_effects(
                goal,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_has_missing,
                rule_has_cut,
                depth + 1,
                step_budget,
            )?;
            let (m3, c3) = scan_node_side_effects(
                inner,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_has_missing,
                rule_has_cut,
                depth + 1,
                step_budget,
            )?;
            (m1 || m2 || m3, c1 || c2 || c3)
        }
        _ => (false, false),
    })
}

#[allow(clippy::too_many_arguments)]
fn compute_node_first_set(
    node: &RxNode,
    flags: RegexFlags,
    cur_rule_idx: usize,
    rules: &[CompiledRule],
    name_to_id: &BTreeMap<String, RuleId>,
    ws_rule: Option<RuleId>,
    rule_first: &[FirstInfo],
    rule_has_missing: &[bool],
    rule_has_cut: &[bool],
    step_budget: &mut usize,
) -> Result<FirstInfo, RegexRuntimeError> {
    tick_budget(step_budget)?;
    Ok(match node {
        RxNode::Empty
        | RxNode::Anchor(_)
        | RxNode::CaptureStart
        | RxNode::CaptureEnd
        | RxNode::ParamEq { .. } => FirstInfo::from_set(FirstSet::empty_nullable()),
        RxNode::Lookahead { body, .. } | RxNode::Lookbehind { body, .. } => {
            let (may_missing, _) = scan_node_side_effects(
                body,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_has_missing,
                rule_has_cut,
                0,
                step_budget,
            )?;
            if may_missing {
                FirstInfo::missing_rule()
            } else {
                FirstInfo::from_set(FirstSet::empty_nullable())
            }
        }
        RxNode::Commit | RxNode::CommitRule => FirstInfo::barrier(),
        RxNode::ParamRef(_) => FirstInfo::from_set(FirstSet::any_nullable()),
        RxNode::Backref(_) | RxNode::NamedBackref(_) => FirstInfo {
            set: FirstSet::any_nullable(),
            barrier_at_zero: true,
            may_error_at_zero: false,
        },
        RxNode::Literal(s) => FirstInfo::from_set(literal_first_set(s, flags)),
        RxNode::AnyChar => FirstInfo::from_set(FirstSet::any_char()),
        RxNode::LogicalNewline => {
            let mask = (1u128 << b'\n') | (1u128 << b'\r') | (1u128 << 0x0B) | (1u128 << 0x0C);
            FirstInfo::from_set(FirstSet {
                ascii_mask: mask,
                matches_non_ascii: !flags.ascii,
                nullable: false,
            })
        }
        RxNode::NotNewline => {
            let nl = (1u128 << b'\n') | (1u128 << b'\r') | (1u128 << 0x0B) | (1u128 << 0x0C);
            FirstInfo::from_set(FirstSet {
                ascii_mask: !nl,
                matches_non_ascii: true,
                nullable: false,
            })
        }
        RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
            if let Some(ws_id) = ws_rule {
                rule_first[ws_id.0 as usize]
            } else {
                FirstInfo::from_set(builtin_first_set(BuiltinClass::Ws, flags))
            }
        }
        RxNode::Builtin(cls) => {
            let bname = builtin_class_name(*cls);
            if let Some(&rid) = name_to_id.get(bname) {
                rule_first[rid.0 as usize]
            } else {
                FirstInfo::from_set(builtin_first_set(*cls, flags))
            }
        }
        RxNode::CharBuiltin(cls) => FirstInfo::from_set(builtin_first_set(*cls, flags)),
        RxNode::NegBuiltin(cls) => {
            let pos = builtin_first_set(*cls, flags);
            FirstInfo::from_set(FirstSet {
                ascii_mask: !pos.ascii_mask,
                matches_non_ascii: true,
                nullable: false,
            })
        }
        RxNode::Class(set) => FirstInfo::from_set(charset_first_set(set, flags)),
        RxNode::CompositeClass(cc) => FirstInfo::from_set(composite_class_first_set(cc, flags)),
        RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => compute_node_first_set(
            inner,
            flags,
            cur_rule_idx,
            rules,
            name_to_id,
            ws_rule,
            rule_first,
            rule_has_missing,
            rule_has_cut,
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
            rule_has_missing,
            rule_has_cut,
            step_budget,
        )?,
        RxNode::Seq(items) => {
            let mut acc = FirstSet::empty();
            let mut all_null = true;
            let mut barrier = false;
            let mut may_err = false;
            for item in items {
                let item_info = compute_node_first_set(
                    item,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    rule_has_missing,
                    rule_has_cut,
                    step_budget,
                )?;
                acc.ascii_mask |= item_info.set.ascii_mask;
                acc.matches_non_ascii |= item_info.set.matches_non_ascii;
                may_err |= item_info.may_error_at_zero;
                if item_info.barrier_at_zero || item_info.may_error_at_zero {
                    barrier = true;
                    all_null = true;
                    break;
                }
                if !item_info.set.nullable {
                    all_null = false;
                    break;
                }
            }
            acc.nullable = all_null;
            FirstInfo {
                set: acc,
                barrier_at_zero: barrier,
                may_error_at_zero: may_err,
            }
        }
        RxNode::AltOrdered(branches) => {
            let mut acc = FirstInfo::empty();
            for b in branches {
                let b_info = compute_node_first_set(
                    b,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    rule_has_missing,
                    rule_has_cut,
                    step_budget,
                )?;
                acc = acc.union(b_info);
            }
            // `||` is procedural: any matching branch sets `terminated = true`,
            // so a nullable branch terminates LTM probing at offset 0.
            if acc.set.nullable {
                acc.barrier_at_zero = true;
            }
            acc
        }
        RxNode::AltLongest(branches) => {
            let mut acc = FirstInfo::empty();
            let mut nullable_branches = 0usize;
            for b in branches {
                let b_info = compute_node_first_set(
                    b,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    rule_has_missing,
                    rule_has_cut,
                    step_budget,
                )?;
                if b_info.set.nullable {
                    nullable_branches += 1;
                }
                acc = acc.union(b_info);
            }
            // When two or more branches can match empty at offset 0, LTM
            // probing returns `ambiguous = true` (`stops_seq()`) at `decl = 0`
            // without probing subsequent `Seq` items.
            if nullable_branches >= 2 {
                acc.barrier_at_zero = true;
                acc.set.nullable = true;
            }
            acc
        }
        RxNode::ConjOrdered { branches, .. } | RxNode::ConjLongest { branches, .. } => {
            let is_ordered = matches!(node, RxNode::ConjOrdered { .. });
            if branches.is_empty() {
                FirstInfo::from_set(FirstSet::empty_nullable())
            } else {
                // Every branch must match at `pos`: intersect non-nullable sets ONLY
                // when no branch can raise `MissingRule` or emit a cut after consuming
                // its own prefix (otherwise evaluating branch 0 on its own FirstSet
                // triggers a side effect before branch 1 is checked).
                let mut infos = Vec::with_capacity(branches.len());
                let mut any_side_effect = false;
                for b in branches {
                    let (m, c) = scan_node_side_effects(
                        b,
                        cur_rule_idx,
                        rules,
                        name_to_id,
                        ws_rule,
                        rule_has_missing,
                        rule_has_cut,
                        0,
                        step_budget,
                    )?;
                    any_side_effect |= m || c;
                    infos.push(compute_node_first_set(
                        b,
                        flags,
                        cur_rule_idx,
                        rules,
                        name_to_id,
                        ws_rule,
                        rule_first,
                        rule_has_missing,
                        rule_has_cut,
                        step_budget,
                    )?);
                }
                let any_barrier = infos
                    .iter()
                    .any(|info| info.barrier_at_zero || info.may_error_at_zero);
                let any_err = infos.iter().any(|info| info.may_error_at_zero);
                let all_nullable = infos.iter().all(|info| info.set.nullable);
                if any_barrier || all_nullable {
                    let mut acc = FirstInfo {
                        set: FirstSet::empty_nullable(),
                        // `&&` is procedural and sets `terminated = true` whenever
                        // all branches match, so an all-nullable `&&` stops LTM at 0.
                        barrier_at_zero: any_barrier || (is_ordered && all_nullable),
                        may_error_at_zero: any_err,
                    };
                    for info in infos {
                        acc = acc.union(info);
                    }
                    acc
                } else if any_side_effect {
                    let mut acc = FirstInfo::empty();
                    for info in infos {
                        acc = acc.union(info);
                    }
                    acc
                } else {
                    // Sound intersection across mixed `:a` ASCII and Unicode NFC/grapheme
                    // branches matching `FirstSet::may_match_at`: an ASCII lead byte
                    // followed by a combining mark or `\r\n` can match a branch whose
                    // `matches_non_ascii` is true even when its `ascii_mask` bit is 0.
                    let mut acc_set: Option<(u128, bool)> = None;
                    for info in &infos {
                        if !info.set.nullable {
                            acc_set = Some(match acc_set {
                                None => (info.set.ascii_mask, info.set.matches_non_ascii),
                                Some((mask, non_ascii)) => {
                                    let next_mask = (mask & info.set.ascii_mask)
                                        | if non_ascii { info.set.ascii_mask } else { 0 }
                                        | if info.set.matches_non_ascii { mask } else { 0 };
                                    let next_non_ascii = non_ascii && info.set.matches_non_ascii;
                                    (next_mask, next_non_ascii)
                                }
                            });
                        }
                    }
                    let (mask, non_ascii) = acc_set.unwrap_or((u128::MAX, true));
                    FirstInfo::from_set(FirstSet {
                        ascii_mask: mask,
                        matches_non_ascii: non_ascii,
                        nullable: false,
                    })
                }
            }
        }
        RxNode::Goal { open, .. } => {
            // `open ~ goal inner` is declarative through `open` and procedural at
            // the `~` boundary: if `open` can match empty or hit a barrier at
            // offset 0, LTM stops at offset 0 and runtime enters `inner`.
            let open_info = compute_node_first_set(
                open,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                rule_has_missing,
                rule_has_cut,
                step_budget,
            )?;
            if open_info.barrier_at_zero || open_info.may_error_at_zero || open_info.set.nullable {
                FirstInfo {
                    set: FirstSet {
                        nullable: true,
                        ..open_info.set
                    },
                    barrier_at_zero: true,
                    may_error_at_zero: open_info.may_error_at_zero,
                }
            } else {
                open_info
            }
        }
        RxNode::Quant {
            body,
            min,
            max,
            sep,
            trailing_sep,
            mode,
            ..
        } => {
            let mut info = compute_node_first_set(
                body,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                rule_has_missing,
                rule_has_cut,
                step_budget,
            )?;
            if *mode == super::ast::QuantMode::Lazy {
                info.set.nullable = true;
                info.barrier_at_zero = true;
                return Ok(info);
            }
            let body_nullable = info.set.nullable;
            if *min == 0 {
                info.set.nullable = true;
                // With `min == 0`, `max != Some(0)`, and a nullable body, LTM
                // probing without a local tail records two zero-length counts
                // (`0` and `1`), setting `ambiguous = true` at offset 0.
                if *max != Some(0) && body_nullable {
                    info.barrier_at_zero = true;
                }
            }
            if !info.barrier_at_zero && !info.may_error_at_zero && body_nullable {
                if let Some(s) = sep {
                    if *min >= 2 {
                        let sep_info = compute_node_first_set(
                            s,
                            flags,
                            cur_rule_idx,
                            rules,
                            name_to_id,
                            ws_rule,
                            rule_first,
                            rule_has_missing,
                            rule_has_cut,
                            step_budget,
                        )?;
                        info.set.ascii_mask |= sep_info.set.ascii_mask;
                        info.set.matches_non_ascii |= sep_info.set.matches_non_ascii;
                        info.may_error_at_zero |= sep_info.may_error_at_zero;
                        if sep_info.barrier_at_zero || sep_info.may_error_at_zero {
                            info.barrier_at_zero = true;
                            info.set.nullable = true;
                        } else {
                            info.set.nullable = sep_info.set.nullable;
                            if *trailing_sep && *max != Some(0) && sep_info.set.nullable {
                                info.barrier_at_zero = true;
                            }
                        }
                    } else if *trailing_sep && *max != Some(0) {
                        let sep_info = compute_node_first_set(
                            s,
                            flags,
                            cur_rule_idx,
                            rules,
                            name_to_id,
                            ws_rule,
                            rule_first,
                            rule_has_missing,
                            rule_has_cut,
                            step_budget,
                        )?;
                        info.set.ascii_mask |= sep_info.set.ascii_mask;
                        info.set.matches_non_ascii |= sep_info.set.matches_non_ascii;
                        info.may_error_at_zero |= sep_info.may_error_at_zero;
                        if sep_info.barrier_at_zero
                            || sep_info.may_error_at_zero
                            || sep_info.set.nullable
                        {
                            info.barrier_at_zero = true;
                        }
                        info.set.nullable = true;
                    }
                }
            }
            info
        }
        RxNode::Subrule {
            name,
            zero_width,
            negated,
            args,
            ..
        } => {
            if let Some(&rid) = name_to_id.get(name.as_str()) {
                let target = rule_first[rid.0 as usize];
                if *zero_width || *negated {
                    if rule_has_missing[rid.0 as usize] {
                        FirstInfo::missing_rule()
                    } else {
                        FirstInfo::from_set(FirstSet::empty_nullable())
                    }
                } else {
                    target
                }
            } else if args.is_empty() {
                if let Some(cls) = BuiltinClass::from_name(name.as_str()) {
                    if *zero_width || *negated {
                        FirstInfo::from_set(FirstSet::empty_nullable())
                    } else {
                        FirstInfo::from_set(builtin_first_set(cls, flags))
                    }
                } else {
                    // Unknown subrule name raises `RegexRuntimeError::MissingRule`
                    // whenever reached (even under zero-width `<?...>` / `<!...>`),
                    // so FirstSet pruning must never skip it.
                    FirstInfo::missing_rule()
                }
            } else {
                // Parameterized calls to non-grammar names never fall back to
                // `BuiltinClass`; runtime raises `MissingRule`.
                FirstInfo::missing_rule()
            }
        }
        RxNode::ProtoDispatch => {
            let mut acc = FirstInfo::empty();
            let mut nullable_cands = 0usize;
            for &cand_id in &rules[cur_rule_idx].proto_candidates {
                tick_budget(step_budget)?;
                let c_info = rule_first[cand_id.0 as usize];
                if c_info.set.nullable {
                    nullable_cands += 1;
                }
                acc = acc.union(c_info);
            }
            // Mirror `AltLongest`: two or more nullable `:sym<...>` candidates
            // stop LTM probing ambiguously at `decl = 0`.
            if nullable_cands >= 2 {
                acc.barrier_at_zero = true;
                acc.set.nullable = true;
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
    rule_first: &[FirstInfo],
    rule_has_missing: &[bool],
    rule_has_cut: &[bool],
    out: &mut BTreeMap<(RuleId, usize), Vec<FirstSet>>,
    step_budget: &mut usize,
    alloc_used: &mut usize,
    alloc_budget: Option<usize>,
) -> Result<(), RegexRuntimeError> {
    tick_budget(step_budget)?;
    match node {
        RxNode::AltLongest(branches) | RxNode::AltOrdered(branches) => {
            let bytes = branches
                .len()
                .saturating_mul(core::mem::size_of::<FirstSet>())
                .saturating_add(48);
            let next = alloc_used.saturating_add(bytes);
            if let Some(cap) = alloc_budget {
                if next > cap {
                    return Err(RegexRuntimeError::OutputLimitExceeded(cap));
                }
            }
            *alloc_used = next;
            let key = (rules[cur_rule_idx].id, branches.as_ptr() as usize);
            let mut bsets = Vec::with_capacity(branches.len());
            for b in branches {
                bsets.push(
                    compute_node_first_set(
                        b,
                        flags,
                        cur_rule_idx,
                        rules,
                        name_to_id,
                        ws_rule,
                        rule_first,
                        rule_has_missing,
                        rule_has_cut,
                        step_budget,
                    )?
                    .set,
                );
                collect_alt_first_sets(
                    b,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    rule_has_missing,
                    rule_has_cut,
                    out,
                    step_budget,
                    alloc_used,
                    alloc_budget,
                )?;
            }
            out.insert(key, bsets);
        }
        RxNode::Seq(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                collect_alt_first_sets(
                    x,
                    flags,
                    cur_rule_idx,
                    rules,
                    name_to_id,
                    ws_rule,
                    rule_first,
                    rule_has_missing,
                    rule_has_cut,
                    out,
                    step_budget,
                    alloc_used,
                    alloc_budget,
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
                rule_has_missing,
                rule_has_cut,
                out,
                step_budget,
                alloc_used,
                alloc_budget,
            )?;
            collect_alt_first_sets(
                inner,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                rule_has_missing,
                rule_has_cut,
                out,
                step_budget,
                alloc_used,
                alloc_budget,
            )?;
            collect_alt_first_sets(
                goal,
                flags,
                cur_rule_idx,
                rules,
                name_to_id,
                ws_rule,
                rule_first,
                rule_has_missing,
                rule_has_cut,
                out,
                step_budget,
                alloc_used,
                alloc_budget,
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
                rule_has_missing,
                rule_has_cut,
                out,
                step_budget,
                alloc_used,
                alloc_budget,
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
                    rule_has_missing,
                    rule_has_cut,
                    out,
                    step_budget,
                    alloc_used,
                    alloc_budget,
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
                rule_has_missing,
                rule_has_cut,
                out,
                step_budget,
                alloc_used,
                alloc_budget,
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
                rule_has_missing,
                rule_has_cut,
                out,
                step_budget,
                alloc_used,
                alloc_budget,
            )?;
        }
        _ => {}
    }
    Ok(())
}

/// Computes a conservative lead-byte [`FirstSet`] for a standalone, subrule-free
/// and `<*>`-free [`RegexProgram`](super::RegexProgram) root AST.
pub(super) fn compute_standalone_first_set(
    root: &RxNode,
    flags: RegexFlags,
    step_budget: &mut usize,
) -> Result<FirstSet, RegexRuntimeError> {
    let empty_map = BTreeMap::new();
    let info = compute_node_first_set(
        root,
        flags,
        0,
        &[],
        &empty_map,
        None,
        &[],
        &[],
        &[],
        step_budget,
    )?;
    Ok(info.set)
}

#[cfg(test)]
mod tests {
    use alloc::{collections::BTreeMap, string::ToString, sync::Arc};

    use super::CompiledGrammar;
    use crate::regex::{RegexFlags, RegexProgram};

    #[test]
    fn m4_public_first_set_may_match_at_handles_nfc_combining_and_crlf() {
        let mut g = BTreeMap::new();
        g.insert(
            "r".to_string(),
            Arc::new(RegexProgram::compile("'é'", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "neg".to_string(),
            Arc::new(RegexProgram::compile("<-[\r]>", RegexFlags::default()).unwrap()),
        );
        let cg = CompiledGrammar::compile(g).unwrap();
        let r_id = cg.rule_id("r").unwrap();
        let r_fs = cg.first_set(r_id).unwrap();
        assert!(
            r_fs.may_match_at("e\u{0301}", 0),
            "FirstSet::may_match_at must return true for ASCII base + combining mark when matches_non_ascii is set"
        );
        assert!(
            !r_fs.may_match_at("ex", 0),
            "plain ASCII pair must not falsely match non-ASCII-only FirstSet"
        );

        let neg_id = cg.rule_id("neg").unwrap();
        let neg_fs = cg.first_set(neg_id).unwrap();
        assert!(
            neg_fs.may_match_at("\r\n", 0),
            "FirstSet::may_match_at must accept 2-scalar CRLF grapheme cluster"
        );
    }

    #[test]
    fn dfa_budget_rejected_flag_survives_dropped_site_record() {
        let mut g = BTreeMap::new();
        g.insert(
            "top".to_string(),
            Arc::new(
                RegexProgram::compile("'alpha' | 'beta' | 'gamma' | 'delta'", RegexFlags::default())
                    .unwrap(),
            ),
        );

        let mut saw_dropped_record_with_flag = false;
        let mut saw_flag_set = false;
        for cap in (200usize..=4096).step_by(8) {
            let mut steps = 500_000usize;
            if let Ok(cg) = CompiledGrammar::compile_budgeted_bounded(g.clone(), &mut steps, cap) {
                if cg.has_dfa_budget_rejection() {
                    saw_flag_set = true;
                    let inspect = cg.inspect();
                    if inspect.dfa_sites.is_empty() {
                        saw_dropped_record_with_flag = true;
                        break;
                    }
                }
            }
        }
        assert!(
            saw_flag_set,
            "tight alloc budget must trigger DfaByteBudget rejection and set dfa_budget_rejected"
        );
        assert!(
            saw_dropped_record_with_flag,
            "dfa_budget_rejected must remain true even when record_dfa_site declines pushing DfaSiteRecord under tight alloc_budget"
        );
    }
}
