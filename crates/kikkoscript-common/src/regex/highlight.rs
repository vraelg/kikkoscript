use alloc::{
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};

use super::{
    compiled::CompiledGrammar,
    types::{GrammarOptions, HighlightSpan, RegexRuntimeError, RuleId, SliceContext},
    vm::VmScratch,
};

/// Maximum nesting depth for pushed lexer mode stacks (e.g. nested block comments).
pub const MAX_LEXER_STATE_STACK: usize = 64;

/// Maximum byte length retained for a dynamically captured delimiter parameter
/// (`TransitionTarget::PushCaptureParam`), preventing unbounded state growth.
pub const MAX_CAPTURE_PARAM_BYTES: usize = 4096;

/// Line-boundary lexer state carried from one line to the next in an
/// [`IncrementalHighlighter`].
///
/// `rule` selects the active line-token grammar rule (e.g., `ground`,
/// `in_block_comment`, `in_heredoc`), `params` carries optional dynamic
/// delimiter parameters (`$0`, `$1`, ...) for parameterized Raku grammar rules,
/// `stack` stores up to [`MAX_LEXER_STATE_STACK`] enclosing parent states for
/// nested modes, and `overflow_depth` tracks saturating additional nesting
/// depth beyond `MAX_LEXER_STATE_STACK` so deep nested delimiters balance
/// accurately without unbounded stack growth. Empty `params` and `stack`
/// allocate zero heap bytes in the common ground state.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LexerState {
    pub rule: RuleId,
    pub params: Vec<String>,
    pub stack: Vec<(RuleId, Vec<String>)>,
    pub overflow_depth: u32,
}

impl LexerState {
    /// Constructs a ground (non-nested, parameter-free) lexer state for `rule`.
    pub const fn ground(rule: RuleId) -> Self {
        LexerState {
            rule,
            params: Vec::new(),
            stack: Vec::new(),
            overflow_depth: 0,
        }
    }

    /// Constructs a lexer state carrying lexical `$0`, `$1`, ... rule parameters.
    pub const fn with_params(rule: RuleId, params: Vec<String>) -> Self {
        LexerState {
            rule,
            params,
            stack: Vec::new(),
            overflow_depth: 0,
        }
    }

    /// Pushes the current `(rule, params)` onto `stack` (up to
    /// [`MAX_LEXER_STATE_STACK`]), incrementing saturating `overflow_depth`
    /// once `stack` is full, and enters `(next_rule, next_params)`.
    pub fn push_mode(&mut self, next_rule: RuleId, next_params: Vec<String>) {
        if self.overflow_depth == 0 && self.stack.len() < MAX_LEXER_STATE_STACK {
            let prev_rule = self.rule;
            let prev_params = core::mem::take(&mut self.params);
            self.stack.push((prev_rule, prev_params));
        } else {
            self.overflow_depth = self.overflow_depth.saturating_add(1);
        }
        self.rule = next_rule;
        self.params = next_params;
    }

    /// Decrements `overflow_depth` if non-zero; otherwise pops the enclosing
    /// `(rule, params)` from `stack`, or resets to `fallback_ground`.
    pub fn pop_mode(&mut self, fallback_ground: RuleId) {
        if self.overflow_depth > 0 {
            self.overflow_depth -= 1;
            return;
        }
        if let Some((prev_rule, prev_params)) = self.stack.pop() {
            self.rule = prev_rule;
            self.params = prev_params;
        } else {
            self.rule = fallback_ground;
            self.params.clear();
        }
    }
}

/// Declarative mode transition triggered whenever a specific rule matches during
/// incremental line lexing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransitionTarget {
    /// Switch directly to `target_rule` with optional fixed `params`, clearing
    /// `stack` and resetting `overflow_depth` to `0`.
    Fixed {
        target_rule: RuleId,
        params: Vec<String>,
    },
    /// Push current state onto `stack` and enter `target_rule` with optional `params`
    /// (supports nested constructs such as Rust `/* /* */ */` block comments).
    Push {
        target_rule: RuleId,
        params: Vec<String>,
    },
    /// Pop back to the enclosing state on `stack` (or `ground_rule` when empty).
    Pop,
    /// Push current state and enter `target_rule` with `$0` set to the matched
    /// token slice after stripping `strip_prefix_bytes` and `strip_suffix_bytes`
    /// (e.g., `q:to/END/` -> `$0 = "END"`, `r###"` -> `$0 = "###"`).
    PushCaptureParam {
        target_rule: RuleId,
        strip_prefix_bytes: usize,
        strip_suffix_bytes: usize,
    },
}

/// Highlighting output produced for a single line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LineHighlight {
    /// 0-based line index in the document.
    pub line_index: usize,
    /// Lexer state upon entering this line.
    pub entry_state: LexerState,
    /// Lexer state upon exiting this line.
    pub exit_state: LexerState,
    /// Flat `Copy` highlight spans (byte offsets relative to this line's `&str`).
    pub spans: Vec<HighlightSpan>,
    /// Coalesced unmatched byte ranges skipped during resynchronization.
    pub skipped: Vec<(usize, usize)>,
    /// Non-`None` if this line hit a resource cap mid-scan (already-matched spans preserved).
    pub truncated_by: Option<RegexRuntimeError>,
}

/// Summary returned by [`IncrementalHighlighter::highlight_viewport`] and
/// [`IncrementalHighlighter::update_from_edit`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViewportHighlights {
    /// Highlighted lines in ascending `line_index` order.
    pub lines: Vec<LineHighlight>,
    /// Total number of lines lexed during this call (includes off-screen dirty
    /// lines scanned to establish accurate viewport entry state).
    pub lines_lexed: usize,
    /// `true` if dirty-state propagation converged early before reaching the end
    /// of the requested limit.
    pub converged_early: bool,
    /// `true` if any line hit a step/allocation budget limit.
    pub truncated: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct LineCheckpoint {
    entry: LexerState,
    exit: LexerState,
    dirty: bool,
}

/// Stateful, `#![no_std]` incremental line-checkpoint highlighter built over a
/// [`CompiledGrammar`].
///
/// Modeled on Scintillua/Vis's per-line state checkpointing and extended with
/// KK's parameterized rules (`$0`) and bounded mode stacks:
/// - Stores only compact `(entry_state, exit_state, dirty)` checkpoints per line
///   (zero cached span allocations for off-screen lines).
/// - On edits (`apply_line_edit`), re-lexes downward from the earliest dirty
///   line and terminates early the moment `new_exit_state == cached_exit_state`.
/// - Emits flat `Copy` [`HighlightSpan`]s strictly for requested viewport/changed
///   lines while honoring [`GrammarOptions`] step and memory budgets.
#[derive(Debug, Clone)]
pub struct IncrementalHighlighter {
    grammar: Arc<CompiledGrammar>,
    ground_rule: RuleId,
    transitions: Vec<Option<TransitionTarget>>,
    has_transitions: bool,
    options: GrammarOptions,
    checkpoints: Vec<Option<LineCheckpoint>>,
    vm_scratch: VmScratch,
}

impl IncrementalHighlighter {
    /// Creates a new incremental highlighter starting in `ground_rule`.
    pub fn new(
        grammar: Arc<CompiledGrammar>,
        ground_rule: RuleId,
        options: GrammarOptions,
    ) -> Self {
        let rule_count = grammar.rule_count();
        IncrementalHighlighter {
            grammar,
            ground_rule,
            transitions: vec![None; rule_count],
            has_transitions: false,
            options,
            checkpoints: Vec::new(),
            vm_scratch: VmScratch::default(),
        }
    }

    /// Registers a declarative mode transition triggered whenever `trigger_rule` matches.
    pub fn with_transition(mut self, trigger_rule: RuleId, target: TransitionTarget) -> Self {
        self.add_transition(trigger_rule, target);
        self
    }

    /// Registers a declarative mode transition in place.
    pub fn add_transition(&mut self, trigger_rule: RuleId, target: TransitionTarget) {
        let idx = trigger_rule.0 as usize;
        if idx < self.transitions.len() {
            self.transitions[idx] = Some(target);
            self.has_transitions = true;
        }
    }

    /// Returns a reference to the backing [`CompiledGrammar`].
    pub fn grammar(&self) -> &Arc<CompiledGrammar> {
        &self.grammar
    }

    /// Returns the number of tracked document lines.
    pub fn line_count(&self) -> usize {
        self.checkpoints.len()
    }

    /// Returns the cached exit state of `line_index`, if cleanly computed.
    pub fn cached_exit_state(&self, line_index: usize) -> Option<&LexerState> {
        self.checkpoints
            .get(line_index)
            .and_then(|opt| opt.as_ref())
            .filter(|cp| !cp.dirty)
            .map(|cp| &cp.exit)
    }

    /// Synchronizes the checkpoint vector length with `total_lines`, marking any
    /// newly appended lines dirty (`None`).
    pub fn sync_line_count(&mut self, total_lines: usize) {
        if self.checkpoints.len() != total_lines {
            self.checkpoints.resize(total_lines, None);
        }
    }

    /// Records a line-level edit replacing `old_line_count` lines starting at
    /// `start_line` with `new_line_count` lines, splicing the checkpoint table
    /// and marking the edited range dirty while preserving clean checkpoints
    /// before and after the edit.
    pub fn apply_line_edit(
        &mut self,
        start_line: usize,
        old_line_count: usize,
        new_line_count: usize,
    ) {
        let len = self.checkpoints.len();
        let clamped_start = start_line.min(len);
        let clamped_end = clamped_start.saturating_add(old_line_count).min(len);

        if old_line_count == new_line_count {
            for slot in &mut self.checkpoints[clamped_start..clamped_end] {
                if let Some(cp) = slot.as_mut() {
                    cp.dirty = true;
                }
            }
            if old_line_count == 0 && clamped_start < len {
                if let Some(cp) = self.checkpoints[clamped_start].as_mut() {
                    cp.dirty = true;
                }
            }
            return;
        }

        let replacement = (0..new_line_count).map(|_| None);
        self.checkpoints
            .splice(clamped_start..clamped_end, replacement);
        if clamped_start < self.checkpoints.len() {
            if let Some(cp) = self.checkpoints[clamped_start].as_mut() {
                cp.dirty = true;
            }
        }
    }

    /// Re-lexes strictly from `edit_start_line` downward up to `max_line_exclusive`
    /// (clamped to `total_lines`), stopping as soon as a line's exit state converges
    /// with the cached entry state of the following clean line.
    ///
    /// Returns only the lines actually re-lexed, enabling O(1)-line incremental
    /// highlight patches on ordinary single-line edits in multi-thousand-line files.
    pub fn update_from_edit<'a, F>(
        &mut self,
        total_lines: usize,
        edit_start_line: usize,
        max_line_exclusive: usize,
        mut get_line: F,
        step_budget: &mut usize,
    ) -> Result<ViewportHighlights, RegexRuntimeError>
    where
        F: FnMut(usize) -> &'a str,
    {
        self.sync_line_count(total_lines);
        let limit = max_line_exclusive.min(total_lines);
        if edit_start_line >= limit {
            return Ok(ViewportHighlights {
                lines: Vec::new(),
                lines_lexed: 0,
                converged_early: true,
                truncated: false,
            });
        }

        // Ensure entry state at `edit_start_line` is valid by finding earliest
        // uncomputed/dirty line at or before `edit_start_line`.
        let mut scan_start = edit_start_line;
        while scan_start > 0 {
            let prev_clean = self.checkpoints[scan_start - 1]
                .as_ref()
                .is_some_and(|cp| !cp.dirty);
            if prev_clean {
                break;
            }
            scan_start -= 1;
        }

        let mut cur_state = if scan_start == 0 {
            LexerState::ground(self.ground_rule)
        } else {
            self.checkpoints[scan_start - 1]
                .as_ref()
                .map_or_else(|| LexerState::ground(self.ground_rule), |cp| cp.exit.clone())
        };

        let mut changed_lines: Vec<LineHighlight> = Vec::new();
        let mut lines_lexed = 0usize;
        let mut converged_early = false;
        let mut truncated = false;

        for line_idx in scan_start..limit {
            let line_text = get_line(line_idx);
            let slice_ctx = SliceContext::subslice(
                0,
                line_idx == 0,
                line_idx + 1 == total_lines,
                if line_idx == 0 { None } else { Some('\n') },
                if line_idx + 1 == total_lines {
                    None
                } else {
                    Some('\n')
                },
            );
            let emit_spans = line_idx >= edit_start_line;
            let lh = self.lex_single_line(
                line_idx,
                line_text,
                cur_state,
                slice_ctx,
                emit_spans,
                step_budget,
            )?;
            lines_lexed += 1;
            let hit_limit = lh.truncated_by.is_some();
            if hit_limit {
                truncated = true;
            }
            let next_state = lh.exit_state.clone();
            self.checkpoints[line_idx] = Some(LineCheckpoint {
                entry: lh.entry_state.clone(),
                exit: next_state.clone(),
                dirty: hit_limit,
            });
            if emit_spans {
                changed_lines.push(lh);
            }
            cur_state = next_state;

            if hit_limit {
                break;
            }
            if line_idx >= edit_start_line {
                let next_is_converged = line_idx + 1 < limit
                    && self.checkpoints[line_idx + 1]
                        .as_ref()
                        .is_some_and(|cp| !cp.dirty && cp.entry == cur_state);
                if next_is_converged {
                    converged_early = true;
                    break;
                }
                if line_idx + 1 < total_lines {
                    if let Some(next_cp) = self.checkpoints[line_idx + 1].as_mut() {
                        if next_cp.entry != cur_state {
                            next_cp.dirty = true;
                        }
                    }
                }
            }
            if *step_budget == 0 && line_idx + 1 < limit {
                truncated = true;
                break;
            }
        }

        Ok(ViewportHighlights {
            lines: changed_lines,
            lines_lexed,
            converged_early,
            truncated,
        })
    }

    /// Computes accurate highlights for the visible viewport `top_line..bot_line`
    /// (clamped to `total_lines`), updating only dirty/uncomputed prefix checkpoints
    /// needed to establish exact multiline entry state for `top_line` and emitting
    /// flat [`HighlightSpan`]s strictly for lines inside `top_line..bot_line`.
    pub fn highlight_viewport<'a, F>(
        &mut self,
        total_lines: usize,
        top_line: usize,
        bot_line: usize,
        mut get_line: F,
        step_budget: &mut usize,
    ) -> Result<ViewportHighlights, RegexRuntimeError>
    where
        F: FnMut(usize) -> &'a str,
    {
        self.sync_line_count(total_lines);
        let top = top_line.min(total_lines);
        let bot = bot_line.min(total_lines);
        if top >= bot {
            return Ok(ViewportHighlights {
                lines: Vec::new(),
                lines_lexed: 0,
                converged_early: true,
                truncated: false,
            });
        }

        let mut lines_lexed = 0usize;
        let mut converged_early = false;
        let mut truncated = false;

        // 1. Repair any dirty/missing checkpoints before `top` (skipping clean spans
        //    and stopping early whenever a dirty island converges before `top`).
        let mut idx = 0usize;
        'prefix: while idx < top {
            let needs_lex = self.checkpoints[idx]
                .as_ref()
                .is_none_or(|cp| cp.dirty);
            if !needs_lex {
                idx += 1;
                continue;
            }
            if *step_budget == 0 {
                truncated = true;
                break 'prefix;
            }
            let mut cur_state = if idx == 0 {
                LexerState::ground(self.ground_rule)
            } else {
                self.checkpoints[idx - 1]
                    .as_ref()
                    .map_or_else(|| LexerState::ground(self.ground_rule), |cp| cp.exit.clone())
            };
            while idx < top {
                let line_text = get_line(idx);
                let slice_ctx = SliceContext::subslice(
                    0,
                    idx == 0,
                    idx + 1 == total_lines,
                    if idx == 0 { None } else { Some('\n') },
                    if idx + 1 == total_lines {
                        None
                    } else {
                        Some('\n')
                    },
                );
                let lh = self.lex_single_line(
                    idx,
                    line_text,
                    cur_state,
                    slice_ctx,
                    false,
                    step_budget,
                )?;
                lines_lexed += 1;
                let hit_limit = lh.truncated_by.is_some();
                if hit_limit {
                    truncated = true;
                }
                let next_state = lh.exit_state;
                self.checkpoints[idx] = Some(LineCheckpoint {
                    entry: lh.entry_state,
                    exit: next_state.clone(),
                    dirty: hit_limit,
                });
                cur_state = next_state;
                idx += 1;

                if hit_limit {
                    break 'prefix;
                }
                if idx < total_lines {
                    if let Some(next_cp) = self.checkpoints[idx].as_mut() {
                        if !next_cp.dirty && next_cp.entry == cur_state {
                            converged_early = true;
                            break;
                        }
                        if next_cp.entry != cur_state {
                            next_cp.dirty = true;
                        }
                    }
                }
                if *step_budget == 0 && idx < top {
                    truncated = true;
                    break 'prefix;
                }
            }
        }

        if truncated {
            return Ok(ViewportHighlights {
                lines: Vec::new(),
                lines_lexed,
                converged_early,
                truncated: true,
            });
        }

        // 2. Highlight every line in the visible viewport `top..bot`, keeping checkpoints current.
        let mut cur_state = if top == 0 {
            LexerState::ground(self.ground_rule)
        } else {
            self.checkpoints[top - 1]
                .as_ref()
                .map_or_else(|| LexerState::ground(self.ground_rule), |cp| cp.exit.clone())
        };

        let mut viewport_lines = Vec::with_capacity(bot - top);
        for line_idx in top..bot {
            if *step_budget == 0 {
                truncated = true;
                break;
            }
            let line_text = get_line(line_idx);
            let slice_ctx = SliceContext::subslice(
                0,
                line_idx == 0,
                line_idx + 1 == total_lines,
                if line_idx == 0 { None } else { Some('\n') },
                if line_idx + 1 == total_lines {
                    None
                } else {
                    Some('\n')
                },
            );
            let lh = self.lex_single_line(
                line_idx,
                line_text,
                cur_state,
                slice_ctx,
                true,
                step_budget,
            )?;
            lines_lexed += 1;
            let hit_limit = lh.truncated_by.is_some();
            if hit_limit {
                truncated = true;
            }
            let next_state = lh.exit_state.clone();
            self.checkpoints[line_idx] = Some(LineCheckpoint {
                entry: lh.entry_state.clone(),
                exit: next_state.clone(),
                dirty: hit_limit,
            });
            viewport_lines.push(lh);
            cur_state = next_state;
            if !hit_limit && line_idx + 1 < total_lines {
                if let Some(next_cp) = self.checkpoints[line_idx + 1].as_mut() {
                    if next_cp.entry != cur_state {
                        next_cp.dirty = true;
                    }
                }
            }
            if hit_limit || (*step_budget == 0 && line_idx + 1 < bot) {
                truncated = true;
                break;
            }
        }

        // Propagate state change into the line immediately below the viewport if needed.
        if !truncated && bot < total_lines {
            if let Some(after_cp) = self.checkpoints[bot].as_mut() {
                if after_cp.entry != cur_state {
                    after_cp.dirty = true;
                }
            }
        }

        Ok(ViewportHighlights {
            lines: viewport_lines,
            lines_lexed,
            converged_early,
            truncated,
        })
    }

    fn lex_single_line(
        &mut self,
        line_index: usize,
        line: &str,
        entry_state: LexerState,
        slice_ctx: SliceContext,
        emit_spans: bool,
        step_budget: &mut usize,
    ) -> Result<LineHighlight, RegexRuntimeError> {
        if line.len() > self.options.max_bytes {
            return Err(RegexRuntimeError::InputTooLarge(self.options.max_bytes));
        }

        let initial_outer = *step_budget;
        let effective_budget = initial_outer.min(self.options.max_steps);
        let mut active_rule = entry_state.rule;
        let mut mutated_state: Option<LexerState> = None;
        let mut pos = 0usize;
        let limit = line.len();
        let mut skipped: Vec<(usize, usize)> = Vec::new();
        let mut truncated_by: Option<RegexRuntimeError> = None;
        let mut fatal_err: Option<RegexRuntimeError> = None;

        if self.grammar.get_rule(active_rule).is_none() {
            return Err(RegexRuntimeError::MissingRule(alloc::format!(
                "RuleId({})",
                active_rule.0
            )));
        }
        let mut cached_params: Option<Arc<[String]>> = if entry_state.params.is_empty() {
            None
        } else {
            Some(Arc::from(entry_state.params.clone().into_boxed_slice()))
        };

        let scratch = core::mem::take(&mut self.vm_scratch);
        let mut vm = self.grammar.bytecode.line_highlighter_vm(
            line,
            active_rule,
            slice_ctx,
            self.options,
            effective_budget,
            scratch,
        );

        while pos < limit {
            let mark_len = vm.mark_span_len();
            match vm.match_active_rule_at(active_rule, cached_params.as_ref(), pos) {
                Ok(Some((end, m_start, m_end))) => {
                    // Inspect newly emitted subrule spans (plus the active rule itself)
                    // for a registered mode transition when transitions exist.
                    let mut transition_hit: Option<(usize, usize, &TransitionTarget)> = None;
                    if self.has_transitions {
                        for sp in vm.spans_since(mark_len) {
                            if let Some(target) = self
                                .transitions
                                .get(sp.rule_id.0 as usize)
                                .and_then(Option::as_ref)
                            {
                                transition_hit = Some((sp.start, sp.end, target));
                            }
                        }
                        if transition_hit.is_none() {
                            if let Some(target) = self
                                .transitions
                                .get(active_rule.0 as usize)
                                .and_then(Option::as_ref)
                            {
                                transition_hit = Some((m_start, m_end, target));
                            }
                        }
                    }

                    if emit_spans {
                        if m_end > m_start {
                            if let Err(err) = vm.push_outer_span(active_rule, m_start, m_end) {
                                vm.truncate_spans(mark_len);
                                truncated_by = Some(err);
                                break;
                            }
                        }
                    } else {
                        vm.truncate_spans(mark_len);
                    }

                    if let Some((ts, te, target)) = transition_hit {
                        let st = mutated_state.get_or_insert_with(|| entry_state.clone());
                        Self::apply_transition(self.ground_rule, st, target, &line[ts..te]);
                        active_rule = st.rule;
                        if self.grammar.get_rule(active_rule).is_none() {
                            fatal_err = Some(RegexRuntimeError::MissingRule(alloc::format!(
                                "RuleId({})",
                                active_rule.0
                            )));
                            break;
                        }
                        cached_params = if st.params.is_empty() {
                            None
                        } else {
                            Some(Arc::from(st.params.clone().into_boxed_slice()))
                        };
                    }
                    pos = end;
                }
                Ok(None) => {
                    vm.truncate_spans(mark_len);
                    let ch_len = line[pos..].chars().next().map_or(1, char::len_utf8);
                    let next_pos = (pos + ch_len).min(limit);
                    if emit_spans {
                        let coalesce = skipped.last_mut().is_some_and(|last| {
                            if last.1 == pos {
                                last.1 = next_pos;
                                true
                            } else {
                                false
                            }
                        });
                        if !coalesce {
                            if let Err(err) =
                                vm.charge_alloc(core::mem::size_of::<(usize, usize)>())
                            {
                                truncated_by = Some(err);
                                break;
                            }
                            skipped.push((pos, next_pos));
                        }
                    }
                    pos = next_pos;
                }
                Err(err) => {
                    vm.truncate_spans(mark_len);
                    truncated_by = Some(err);
                    break;
                }
            }
        }

        let spans = if emit_spans {
            vm.clone_spans()
        } else {
            Vec::new()
        };
        let remaining_budget = vm.remaining_budget();
        self.vm_scratch = vm.into_scratch();
        let consumed = effective_budget.saturating_sub(remaining_budget);
        *step_budget = initial_outer.saturating_sub(consumed);

        if let Some(err) = fatal_err {
            return Err(err);
        }

        let exit_state = mutated_state.unwrap_or_else(|| entry_state.clone());
        Ok(LineHighlight {
            line_index,
            entry_state,
            exit_state,
            spans,
            skipped,
            truncated_by,
        })
    }

    fn apply_transition(
        ground_rule: RuleId,
        state: &mut LexerState,
        target: &TransitionTarget,
        matched: &str,
    ) {
        match target {
            TransitionTarget::Fixed {
                target_rule,
                params,
            } => {
                state.stack.clear();
                state.overflow_depth = 0;
                state.rule = *target_rule;
                state.params = params.clone();
            }
            TransitionTarget::Push {
                target_rule,
                params,
            } => {
                state.push_mode(*target_rule, params.clone());
            }
            TransitionTarget::Pop => {
                state.pop_mode(ground_rule);
            }
            TransitionTarget::PushCaptureParam {
                target_rule,
                strip_prefix_bytes,
                strip_suffix_bytes,
            } => {
                let s = (*strip_prefix_bytes).min(matched.len());
                let raw_e = matched.len().saturating_sub(*strip_suffix_bytes).max(s);
                let mut e = raw_e.min(s.saturating_add(MAX_CAPTURE_PARAM_BYTES));
                while e > s && !matched.is_char_boundary(e) {
                    e -= 1;
                }
                let param = if matched.is_char_boundary(s) && matched.is_char_boundary(e) {
                    matched[s..e].to_string()
                } else {
                    String::new()
                };
                state.push_mode(*target_rule, alloc::vec![param]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::{collections::BTreeMap, string::ToString, sync::Arc};

    use super::{
        IncrementalHighlighter, LexerState, TransitionTarget, MAX_CAPTURE_PARAM_BYTES,
    };
    use crate::regex::{
        CompiledGrammar, GrammarOptions, RegexFlags, RegexProgram, RegexRuntimeError, RuleId,
    };

    #[test]
    fn m1_incremental_highlighter_bounds_checks_param_cap_alloc_and_dirty_recovery() {
        let mut g = BTreeMap::new();
        g.insert(
            "tok".to_string(),
            Arc::new(RegexProgram::compile("<alpha>+ | ' '", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "open".to_string(),
            Arc::new(RegexProgram::compile("'<' <alpha>+ '>'", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "body".to_string(),
            Arc::new(RegexProgram::compile("<alpha>+", RegexFlags::default()).unwrap()),
        );
        let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
        let tok_id = cg.rule_id("tok").unwrap();
        let open_id = cg.rule_id("open").unwrap();
        let body_id = cg.rule_id("body").unwrap();

        // 1. Out-of-bounds ground RuleId returns MissingRule instead of panicking.
        let mut oob_hl = IncrementalHighlighter::new(
            Arc::clone(&cg),
            RuleId(999),
            GrammarOptions::default(),
        );
        let mut b = 10_000;
        let err = oob_hl
            .highlight_viewport(1, 0, 1, |_| "abc", &mut b)
            .expect_err("OOB ground RuleId must return MissingRule error");
        assert!(matches!(err, RegexRuntimeError::MissingRule(_)));

        // 2. PushCaptureParam caps captured delimiter length at MAX_CAPTURE_PARAM_BYTES.
        let mut param_hl =
            IncrementalHighlighter::new(Arc::clone(&cg), open_id, GrammarOptions::default());
        param_hl.add_transition(
            open_id,
            TransitionTarget::PushCaptureParam {
                target_rule: body_id,
                strip_prefix_bytes: 1,
                strip_suffix_bytes: 1,
            },
        );
        let huge_delim = alloc::format!("<{}>", "a".repeat(MAX_CAPTURE_PARAM_BYTES * 3));
        let mut b2 = 200_000;
        let vp2 = param_hl
            .highlight_viewport(1, 0, 1, |_| huge_delim.as_str(), &mut b2)
            .expect("PushCaptureParam must succeed cleanly");
        assert_eq!(vp2.lines.len(), 1);
        assert_eq!(
            vp2.lines[0].exit_state.params[0].len(),
            MAX_CAPTURE_PARAM_BYTES
        );

        // 3. Top-level spans.push / skipped.push honors max_alloc_bytes.
        let tiny_alloc_opts = GrammarOptions {
            max_alloc_bytes: 64,
            ..GrammarOptions::default()
        };
        let mut alloc_hl =
            IncrementalHighlighter::new(Arc::clone(&cg), tok_id, tiny_alloc_opts);
        let line_many = "a b c d e f g h i j k l m n o p";
        let mut b3 = 100_000;
        let vp3 = alloc_hl
            .highlight_viewport(1, 0, 1, |_| line_many, &mut b3)
            .expect("budget truncation returns truncated LineHighlight");
        assert!(vp3.truncated);
        assert!(matches!(
            vp3.lines[0].truncated_by,
            Some(RegexRuntimeError::OutputLimitExceeded(_))
        ));

        // 4. StepBudgetExceeded breaks outer loop early AND leaves checkpoint dirty
        //    so a follow-up call with sufficient budget produces complete highlights.
        let mut budget_hl =
            IncrementalHighlighter::new(Arc::clone(&cg), tok_id, GrammarOptions::default());
        let lines = ["alpha beta gamma delta", "one two three", "four five six"];
        let mut tiny_budget = 4usize;
        let vp_trunc = budget_hl
            .highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut tiny_budget)
            .expect("step truncation must return cleanly");
        assert!(vp_trunc.truncated);
        assert!(vp_trunc.lines_lexed < lines.len() || vp_trunc.lines[0].truncated_by.is_some());

        // Subsequent highlight with ample budget MUST re-lex the dirty truncated checkpoint.
        let mut full_budget = 100_000usize;
        let vp_full = budget_hl
            .highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut full_budget)
            .expect("recovery pass must succeed");
        assert!(!vp_full.truncated);
        assert_eq!(vp_full.lines.len(), 3);
        assert!(vp_full.lines.iter().all(|l| l.truncated_by.is_none() && !l.spans.is_empty()));
        assert_eq!(vp_full.lines[0].entry_state, LexerState::ground(tok_id));
    }

    #[test]
    fn r2_m3_highlight_viewport_dirties_next_checkpoint_on_step_truncation() {
        let mut g = BTreeMap::new();
        g.insert(
            "open_comment".to_string(),
            Arc::new(RegexProgram::compile("'/*'", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "close_comment".to_string(),
            Arc::new(RegexProgram::compile("'*/'", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "ground".to_string(),
            Arc::new(
                RegexProgram::compile("<open_comment> | <alpha>+ | ' '", RegexFlags::default())
                    .unwrap(),
            ),
        );
        g.insert(
            "comment".to_string(),
            Arc::new(
                RegexProgram::compile("<close_comment> | <-[\n]>", RegexFlags::default()).unwrap(),
            ),
        );
        let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
        let ground_id = cg.rule_id("ground").unwrap();
        let comment_id = cg.rule_id("comment").unwrap();
        let open_id = cg.rule_id("open_comment").unwrap();
        let close_id = cg.rule_id("close_comment").unwrap();

        let mut hl = IncrementalHighlighter::new(Arc::clone(&cg), ground_id, GrammarOptions::default());
        hl.add_transition(
            open_id,
            TransitionTarget::Push {
                target_rule: comment_id,
                params: alloc::vec::Vec::new(),
            },
        );
        hl.add_transition(close_id, TransitionTarget::Pop);

        // 1. Initial full highlight of 3 lines in ground state.
        let initial_lines = ["alpha", "beta", "gamma"];
        let mut b_init = 100_000usize;
        let vp_init = hl
            .highlight_viewport(3, 0, 3, |i| initial_lines[i], &mut b_init)
            .expect("initial highlight must succeed");
        assert!(!vp_init.truncated);
        assert_eq!(vp_init.lines.len(), 3);
        assert_eq!(vp_init.lines[2].entry_state.rule, ground_id);

        // Measure the exact step cost of lexing line 0 after editing it to open a block comment.
        let edited_lines = ["/*", "beta", "gamma"];
        let mut probe_hl =
            IncrementalHighlighter::new(Arc::clone(&cg), ground_id, GrammarOptions::default());
        probe_hl.add_transition(
            open_id,
            TransitionTarget::Push {
                target_rule: comment_id,
                params: alloc::vec::Vec::new(),
            },
        );
        probe_hl.add_transition(close_id, TransitionTarget::Pop);
        let mut probe_budget = 10_000usize;
        let vp_probe = probe_hl
            .highlight_viewport(1, 0, 1, |_| edited_lines[0], &mut probe_budget)
            .expect("probe must succeed");
        assert!(vp_probe.lines[0].truncated_by.is_none());
        assert_eq!(vp_probe.lines[0].exit_state.rule, comment_id);
        let exact_line0_steps = 10_000usize - probe_budget;

        // 2. Edit line 0 to `"/*"` and run `highlight_viewport(3, 0, 3)` with
        //    exact budget so line 0 finishes cleanly (`!hit_limit`) and
        //    `*step_budget == 0` breaks right before line 1.
        hl.apply_line_edit(0, 1, 1);
        let mut exact_budget = exact_line0_steps;
        let vp_trunc = hl
            .highlight_viewport(3, 0, 3, |i| edited_lines[i], &mut exact_budget)
            .expect("truncated highlight must succeed");
        assert!(vp_trunc.truncated);
        assert_eq!(vp_trunc.lines.len(), 1);
        assert!(vp_trunc.lines[0].truncated_by.is_none());
        assert_eq!(vp_trunc.lines[0].exit_state.rule, comment_id);
        assert_eq!(exact_budget, 0);

        // 3. Scroll straight to line 2 (`highlight_viewport(3, 2, 3)`) with ample budget:
        //    line 1 must have been marked dirty so its comment state propagates to line 2.
        let mut full_budget = 100_000usize;
        let vp_tail = hl
            .highlight_viewport(3, 2, 3, |i| edited_lines[i], &mut full_budget)
            .expect("follow-up viewport highlight must succeed");
        assert!(!vp_tail.truncated);
        assert_eq!(vp_tail.lines.len(), 1);
        assert_eq!(
            vp_tail.lines[0].entry_state.rule, comment_id,
            "line 2 must inherit comment mode after line 0 truncated viewport left line 1 dirty"
        );
    }

    #[test]
    fn wave11b_r1_h3_bounded_vm_scratch_retention_and_hot_zero_realloc() {
        let tok = RegexFlags {
            ratchet: true,
            ..RegexFlags::default()
        };
        let mut g = BTreeMap::new();
        g.insert(
            "kw".to_string(),
            Arc::new(RegexProgram::compile("'let' | 'fn' | 'return' | 'if' | 'else'", tok).unwrap()),
        );
        g.insert(
            "ident".to_string(),
            Arc::new(RegexProgram::compile("<alpha> [ <alnum> | '_' ]*", tok).unwrap()),
        );
        g.insert(
            "num".to_string(),
            Arc::new(RegexProgram::compile("<digit>+", tok).unwrap()),
        );
        g.insert(
            "str".to_string(),
            Arc::new(
                RegexProgram::compile(r#"'"' [ '\\' . | <-["\\]> ]* '"'"#, RegexFlags::default())
                    .unwrap(),
            ),
        );
        g.insert(
            "greedy_runs".to_string(),
            Arc::new(RegexProgram::compile("'@' [ 'aa' | 'a' ]+ ';'", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "ws".to_string(),
            Arc::new(RegexProgram::compile(r"\s+", tok).unwrap()),
        );
        g.insert(
            "punct".to_string(),
            Arc::new(RegexProgram::compile("<[=;,(){}+-]>", tok).unwrap()),
        );
        g.insert(
            "tok".to_string(),
            Arc::new(
                RegexProgram::compile(
                    "<kw> | <ident> | <num> | <str> | <greedy_runs> | <ws> | <punct>",
                    tok,
                )
                .unwrap(),
            ),
        );

        let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
        let tok_id = cg.rule_id("tok").unwrap();

        // 1. Hot 1-line edit (~23 tokens) stays 100% zero-realloc (well below 4 KiB / 16 KiB caps).
        let hot_opts = GrammarOptions {
            max_steps: 500_000,
            max_alloc_bytes: 1024 * 1024,
            ..GrammarOptions::default()
        };
        let mut hot_hl = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, hot_opts);
        let line_v1 = "let value_42 = fn(alpha, beta) + 12345; return else if;";
        let line_v2 = "let value_99 = fn(gamma, delta) + 67890; return else if;";
        let mut b1 = 500_000usize;
        let vp1 = hot_hl
            .highlight_viewport(1, 0, 1, |_| line_v1, &mut b1)
            .expect("warmup highlight must succeed");
        assert!(!vp1.truncated && vp1.lines[0].spans.len() >= 23);
        let before_edit = hot_hl.vm_scratch.hot_buffer_identity();
        assert!(before_edit.1 > 0 && before_edit.3 > 0);

        hot_hl.apply_line_edit(0, 1, 1);
        let mut b2 = 500_000usize;
        let vp2 = hot_hl
            .update_from_edit(1, 0, 1, |_| line_v2, &mut b2)
            .expect("1-line edit must succeed");
        assert!(!vp2.truncated && vp2.lines.len() == 1);
        assert_eq!(
            hot_hl.vm_scratch.hot_buffer_identity(),
            before_edit,
            "hot 1-line edit must retain scratch buffers with zero shrink or reallocation"
        );

        // 2. A pathological line under max_alloc_bytes = 1 MiB must trim oversized
        //    flat and pooled buffers in Vm::into_scratch instead of pinning >1 MiB.
        let mut evil_line = alloc::string::String::with_capacity(14_000);
        evil_line.push('"');
        for _ in 0..2_500 {
            evil_line.push_str("\\\"a");
        }
        evil_line.push('"');
        evil_line.push(' ');
        evil_line.push('@');
        for _ in 0..800 {
            evil_line.push('a');
        }
        evil_line.push(';');
        for _ in 0..1_000 {
            evil_line.push_str(" x");
        }

        let patho_opts = GrammarOptions {
            max_steps: 2_000_000,
            max_alloc_bytes: 1024 * 1024,
            ..GrammarOptions::default()
        };
        let mut patho_hl = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, patho_opts);
        let mut bp = 2_000_000usize;
        let vpp = patho_hl
            .highlight_viewport(1, 0, 1, |_| evil_line.as_str(), &mut bp)
            .expect("pathological line highlight must complete");
        assert!(!vpp.truncated && vpp.lines[0].truncated_by.is_none());
        let retained = patho_hl.vm_scratch.retained_capacity_bytes();
        assert!(
            retained <= 128 * 1024,
            "VmScratch retained {} bytes after pathological line (must stay bounded well below 1 MiB)",
            retained
        );
    }
}
