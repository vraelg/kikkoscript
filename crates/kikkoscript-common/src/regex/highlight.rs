use alloc::{
    collections::BTreeMap,
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};

use super::{
    compiled::CompiledGrammar,
    matcher::{MatchSignal, Matcher},
    types::{GrammarOptions, HighlightSpan, RegexRuntimeError, RuleId, SliceContext},
};

/// Maximum nesting depth for pushed lexer mode stacks (e.g. nested block comments).
pub const MAX_LEXER_STATE_STACK: usize = 64;

/// Line-boundary lexer state carried from one line to the next in an
/// [`IncrementalHighlighter`].
///
/// `rule` selects the active line-token grammar rule (e.g., `ground`,
/// `in_block_comment`, `in_heredoc`), `params` carries optional dynamic
/// delimiter parameters (`$0`, `$1`, ...) for parameterized Raku grammar rules,
/// and `stack` stores enclosing parent states for nested modes. Empty `params`
/// and `stack` allocate zero heap bytes in the common ground state.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LexerState {
    pub rule: RuleId,
    pub params: Vec<String>,
    pub stack: Vec<(RuleId, Vec<String>)>,
}

impl LexerState {
    /// Constructs a ground (non-nested, parameter-free) lexer state for `rule`.
    pub const fn ground(rule: RuleId) -> Self {
        LexerState {
            rule,
            params: Vec::new(),
            stack: Vec::new(),
        }
    }

    /// Constructs a lexer state carrying lexical `$0`, `$1`, ... rule parameters.
    pub const fn with_params(rule: RuleId, params: Vec<String>) -> Self {
        LexerState {
            rule,
            params,
            stack: Vec::new(),
        }
    }

    /// Pushes the current `(rule, params)` onto `stack` (up to `MAX_LEXER_STATE_STACK`)
    /// and enters `(next_rule, next_params)`.
    pub fn push_mode(&mut self, next_rule: RuleId, next_params: Vec<String>) {
        if self.stack.len() < MAX_LEXER_STATE_STACK {
            let prev_rule = self.rule;
            let prev_params = core::mem::take(&mut self.params);
            self.stack.push((prev_rule, prev_params));
        }
        self.rule = next_rule;
        self.params = next_params;
    }

    /// Pops the enclosing `(rule, params)` from `stack`, or resets to `fallback_ground`.
    pub fn pop_mode(&mut self, fallback_ground: RuleId) {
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
    /// Switch directly to `target_rule` with optional fixed `params`, clearing `stack`.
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
    transitions: BTreeMap<RuleId, TransitionTarget>,
    options: GrammarOptions,
    checkpoints: Vec<Option<LineCheckpoint>>,
}

impl IncrementalHighlighter {
    /// Creates a new incremental highlighter starting in `ground_rule`.
    pub fn new(
        grammar: Arc<CompiledGrammar>,
        ground_rule: RuleId,
        options: GrammarOptions,
    ) -> Self {
        IncrementalHighlighter {
            grammar,
            ground_rule,
            transitions: BTreeMap::new(),
            options,
            checkpoints: Vec::new(),
        }
    }

    /// Registers a declarative mode transition triggered whenever `trigger_rule` matches.
    pub fn with_transition(mut self, trigger_rule: RuleId, target: TransitionTarget) -> Self {
        self.transitions.insert(trigger_rule, target);
        self
    }

    /// Registers a declarative mode transition in place.
    pub fn add_transition(&mut self, trigger_rule: RuleId, target: TransitionTarget) {
        self.transitions.insert(trigger_rule, target);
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
            if lh.truncated_by.is_some() {
                truncated = true;
            }
            let next_state = lh.exit_state.clone();
            self.checkpoints[line_idx] = Some(LineCheckpoint {
                entry: lh.entry_state.clone(),
                exit: next_state.clone(),
                dirty: false,
            });
            if emit_spans {
                changed_lines.push(lh);
            }
            cur_state = next_state;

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
        while idx < top {
            let needs_lex = self.checkpoints[idx]
                .as_ref()
                .is_none_or(|cp| cp.dirty);
            if !needs_lex {
                idx += 1;
                continue;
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
                if lh.truncated_by.is_some() {
                    truncated = true;
                }
                let next_state = lh.exit_state;
                self.checkpoints[idx] = Some(LineCheckpoint {
                    entry: lh.entry_state,
                    exit: next_state.clone(),
                    dirty: false,
                });
                cur_state = next_state;
                idx += 1;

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
            }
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
            if lh.truncated_by.is_some() {
                truncated = true;
            }
            let next_state = lh.exit_state.clone();
            self.checkpoints[line_idx] = Some(LineCheckpoint {
                entry: lh.entry_state.clone(),
                exit: next_state.clone(),
                dirty: false,
            });
            viewport_lines.push(lh);
            cur_state = next_state;
        }

        // Propagate state change into the line immediately below the viewport if needed.
        if bot < total_lines {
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
        &self,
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
        let mut effective_budget = initial_outer.min(self.options.max_steps);
        let mut state = entry_state.clone();
        let mut pos = 0usize;
        let limit = line.len();
        let mut spans: Vec<HighlightSpan> = Vec::new();
        let mut skipped: Vec<(usize, usize)> = Vec::new();
        let mut truncated_by: Option<RegexRuntimeError> = None;

        let mut matcher = Matcher::new(
            line,
            self.grammar.rules_map(),
            self.grammar.rule(state.rule).program.flags,
            &mut effective_budget,
            self.options.max_depth.max(1),
            self.options.max_alloc_bytes,
            false,
            "",
        );
        matcher.max_lookbehind_bytes = self.options.max_lookbehind_bytes;
        matcher.slice_ctx = slice_ctx;
        matcher.track_diagnostics = false;
        matcher.flat_spans = true;
        matcher.compiled = Some(&self.grammar);

        while pos < limit {
            let active_rule = self.grammar.rule(state.rule);
            matcher.flags = active_rule.program.flags;
            matcher.current_rule_id = Some(state.rule);
            matcher.pos_trail.clear();
            matcher.pos_base = 0;
            matcher.active_pos_scope = 0;
            matcher.next_pos_scope = 1;
            matcher.record_pos_in_flat = active_rule.program.has_backrefs;
            matcher.cap_start_override = None;
            matcher.cap_end_override = None;
            matcher.param_stack.clear();
            if !state.params.is_empty() {
                matcher
                    .param_stack
                    .push(Some(Arc::from(state.params.clone().into_boxed_slice())));
            }

            let mark_len = matcher.span_trail.len();
            match matcher.match_top(&active_rule.program.root, pos) {
                Ok(MatchSignal::Matched(end)) if end > pos => {
                    let (m_start, m_end) = matcher.effective_match_bounds(pos, end);
                    // Inspect newly emitted subrule spans (plus the active rule itself)
                    // for a registered mode transition.
                    let mut transition_hit: Option<(usize, usize, &TransitionTarget)> = None;
                    for sp in &matcher.span_trail[mark_len..] {
                        if let Some(target) = self.transitions.get(&sp.rule_id) {
                            transition_hit = Some((sp.start, sp.end, target));
                        }
                    }
                    if transition_hit.is_none() {
                        if let Some(target) = self.transitions.get(&state.rule) {
                            transition_hit = Some((m_start, m_end, target));
                        }
                    }

                    if emit_spans {
                        spans.extend_from_slice(&matcher.span_trail[mark_len..]);
                        if m_end > m_start {
                            spans.push(HighlightSpan {
                                rule_id: state.rule,
                                depth: 0,
                                start: m_start,
                                end: m_end,
                            });
                        }
                    }
                    matcher.span_trail.truncate(mark_len);

                    if let Some((ts, te, target)) = transition_hit {
                        self.apply_transition(&mut state, target, &line[ts..te]);
                    }
                    pos = end;
                }
                Ok(_) => {
                    matcher.span_trail.truncate(mark_len);
                    let ch_len = line[pos..].chars().next().map_or(1, char::len_utf8);
                    let next_pos = (pos + ch_len).min(limit);
                    if emit_spans {
                        if let Some(last) = skipped.last_mut() {
                            if last.1 == pos {
                                last.1 = next_pos;
                            } else {
                                skipped.push((pos, next_pos));
                            }
                        } else {
                            skipped.push((pos, next_pos));
                        }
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

        let remaining_budget = *matcher.step_budget;
        let consumed = initial_outer
            .min(self.options.max_steps)
            .saturating_sub(remaining_budget);
        *step_budget = initial_outer.saturating_sub(consumed);

        Ok(LineHighlight {
            line_index,
            entry_state,
            exit_state: state,
            spans,
            skipped,
            truncated_by,
        })
    }

    fn apply_transition(&self, state: &mut LexerState, target: &TransitionTarget, matched: &str) {
        match target {
            TransitionTarget::Fixed {
                target_rule,
                params,
            } => {
                state.stack.clear();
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
                state.pop_mode(self.ground_rule);
            }
            TransitionTarget::PushCaptureParam {
                target_rule,
                strip_prefix_bytes,
                strip_suffix_bytes,
            } => {
                let s = (*strip_prefix_bytes).min(matched.len());
                let e = matched.len().saturating_sub(*strip_suffix_bytes).max(s);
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
