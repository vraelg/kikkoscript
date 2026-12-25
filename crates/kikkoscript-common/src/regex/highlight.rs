use alloc::{
    boxed::Box,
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

/// Minimum byte stride between intra-line lexer state checkpoints stored for
/// long lines (such as minified single-line bundles). Lines shorter than this
/// threshold allocate zero sub-line checkpoint storage.
pub const SUBLINE_CHECKPOINT_STRIDE: usize = 4096;

/// Hard upper bound on sub-line checkpoints retained per line.
const MAX_SUBLINE_CHECKPOINT_ENTRIES: usize = 4096;

/// Hard byte cap on sub-line checkpoint storage per line.
const MAX_SUBLINE_CHECKPOINT_BYTES: usize = 512 * 1024;

/// Hard document-wide byte cap on sub-line checkpoint storage retained across
/// all lines of an [`IncrementalHighlighter`].
const MAX_DOC_SUBLINE_CHECKPOINT_BYTES: usize = 2 * 1024 * 1024;

#[inline]
fn lexer_state_bytes(st: &LexerState) -> usize {
    let mut bytes = core::mem::size_of::<(usize, LexerState)>();
    for p in &st.params {
        bytes = bytes
            .saturating_add(core::mem::size_of::<String>())
            .saturating_add(p.len());
    }
    for (_, ps) in &st.stack {
        bytes = bytes.saturating_add(core::mem::size_of::<(RuleId, Vec<String>)>());
        for p in ps {
            bytes = bytes
                .saturating_add(core::mem::size_of::<String>())
                .saturating_add(p.len());
        }
    }
    bytes
}

#[inline]
fn sub_checkpoints_bytes(subs: &[(usize, LexerState)]) -> usize {
    subs.iter()
        .fold(0usize, |acc, (_, st)| acc.saturating_add(lexer_state_bytes(st)))
}

#[inline]
fn line_cp_sub_bytes(cp: &Option<LineCheckpoint>) -> usize {
    cp.as_ref()
        .and_then(|c| c.sub_checkpoints.as_deref())
        .map_or(0, |v| sub_checkpoints_bytes(v))
}

#[inline]
fn clear_sub_cps(doc_sub_bytes: &mut usize, cp: &mut LineCheckpoint) {
    if let Some(subs) = cp.sub_checkpoints.take() {
        *doc_sub_bytes = doc_sub_bytes.saturating_sub(sub_checkpoints_bytes(&subs));
    }
}

#[inline]
fn align_clip_range(line: &str, raw_start: usize, raw_end: usize) -> (usize, usize) {
    let limit = line.len();
    let mut s = raw_start.min(limit);
    while s > 0 && !line.is_char_boundary(s) {
        s -= 1;
    }
    let mut e = raw_end.min(limit);
    while e < limit && !line.is_char_boundary(e) {
        e += 1;
    }
    if s > e {
        e = s;
    }
    (s, e)
}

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
    /// Optional intra-line `(byte_offset, LexerState)` checkpoints spaced by at
    /// least [`SUBLINE_CHECKPOINT_STRIDE`] bytes for long lines. Boxed so short
    /// lines (`< 4 KiB`) pay only a single nullable pointer instead of a 24-byte `Vec`.
    #[allow(clippy::box_collection)]
    sub_checkpoints: Option<Box<Vec<(usize, LexerState)>>>,
}

/// Stateful, `#![no_std]` incremental line-checkpoint highlighter built over a
/// [`CompiledGrammar`].
///
/// Modeled on Scintillua/Vis's per-line state checkpointing and extended with
/// KK's parameterized rules (`$0`), bounded mode stacks, sub-line checkpoints
/// for minified lines, horizontal viewport clipping, and transparent-rule span
/// filtering:
/// - Stores only compact `(entry_state, exit_state, dirty)` checkpoints per line
///   (zero cached span allocations for off-screen lines, and zero sub-line
///   storage for lines shorter than [`SUBLINE_CHECKPOINT_STRIDE`]).
/// - On edits (`apply_line_edit` / `apply_intra_line_edit`), re-lexes downward
///   from the earliest dirty line or sub-line offset and terminates early the
///   moment `new_exit_state == cached_exit_state`.
/// - Emits flat `Copy` [`HighlightSpan`]s strictly for requested viewport/changed
///   lines (and optional horizontal column ranges) while honoring
///   [`GrammarOptions`] step and memory budgets.
#[derive(Debug, Clone)]
pub struct IncrementalHighlighter {
    grammar: Arc<CompiledGrammar>,
    ground_rule: RuleId,
    transitions: Vec<Option<TransitionTarget>>,
    has_transitions: bool,
    /// User-configured transparent rules whose highlight spans are suppressed.
    transparent_rules: Vec<u64>,
    /// Transparent rules that do NOT trigger lexer state transitions and can be
    /// skipped directly inside the VM before charging `span_trail`.
    effective_transparent: Vec<u64>,
    /// Bitset with every non-transition rule marked transparent, used during
    /// off-screen or pre-clip lexing when transitions exist.
    non_transition_mask: Vec<u64>,
    has_transparent: bool,
    options: GrammarOptions,
    checkpoints: Vec<Option<LineCheckpoint>>,
    doc_subline_cp_bytes: usize,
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
        let words = rule_count.div_ceil(64).max(1);
        IncrementalHighlighter {
            grammar,
            ground_rule,
            transitions: vec![None; rule_count],
            has_transitions: false,
            transparent_rules: vec![0u64; words],
            effective_transparent: vec![0u64; words],
            non_transition_mask: vec![u64::MAX; words],
            has_transparent: false,
            options,
            checkpoints: Vec::new(),
            doc_subline_cp_bytes: 0,
            vm_scratch: VmScratch::default(),
        }
    }

    #[inline]
    fn set_checkpoint(&mut self, line_index: usize, new_cp: Option<LineCheckpoint>) {
        let old_bytes = line_cp_sub_bytes(&self.checkpoints[line_index]);
        let new_bytes = line_cp_sub_bytes(&new_cp);
        self.doc_subline_cp_bytes = self
            .doc_subline_cp_bytes
            .saturating_sub(old_bytes)
            .saturating_add(new_bytes);
        self.checkpoints[line_index] = new_cp;
    }

    #[cfg(test)]
    pub(crate) fn doc_subline_checkpoint_bytes(&self) -> usize {
        self.doc_subline_cp_bytes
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
            let word = idx >> 6;
            let bit = 1u64 << (idx & 63);
            if let Some(w) = self.non_transition_mask.get_mut(word) {
                *w &= !bit;
            }
            if let Some(w) = self.effective_transparent.get_mut(word) {
                *w &= !bit;
            }
        }
    }

    /// Configures transparent rules (e.g., outer dispatcher `tok` or whitespace
    /// `ws` rules) whose highlight spans are suppressed before allocation
    /// billing while still honoring any registered state transitions.
    pub fn with_transparent_rules(mut self, rules: &[RuleId]) -> Self {
        self.set_transparent_rules(rules);
        self
    }

    /// Replaces the set of transparent rules in place.
    pub fn set_transparent_rules(&mut self, rules: &[RuleId]) {
        self.transparent_rules.fill(0);
        self.effective_transparent.fill(0);
        self.has_transparent = false;
        for &rid in rules {
            self.add_transparent_rule(rid);
        }
    }

    /// Marks a single rule transparent in place.
    pub fn add_transparent_rule(&mut self, rule: RuleId) {
        let idx = rule.0 as usize;
        if idx < self.transitions.len() {
            let word = idx >> 6;
            let bit = 1u64 << (idx & 63);
            if let Some(w) = self.transparent_rules.get_mut(word) {
                *w |= bit;
            }
            if self.transitions[idx].is_none() {
                if let Some(w) = self.effective_transparent.get_mut(word) {
                    *w |= bit;
                }
            }
            self.has_transparent = true;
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

    /// Returns the number of intra-line sub-checkpoints currently cached for
    /// `line_index` (`0` for short or uncomputed lines).
    pub fn subline_checkpoint_count(&self, line_index: usize) -> usize {
        self.checkpoints
            .get(line_index)
            .and_then(|opt| opt.as_ref())
            .and_then(|cp| cp.sub_checkpoints.as_deref())
            .map_or(0, Vec::len)
    }

    /// Synchronizes the checkpoint vector length with `total_lines`, marking any
    /// newly appended lines dirty (`None`).
    pub fn sync_line_count(&mut self, total_lines: usize) {
        if total_lines < self.checkpoints.len() {
            for slot in &self.checkpoints[total_lines..] {
                self.doc_subline_cp_bytes = self
                    .doc_subline_cp_bytes
                    .saturating_sub(line_cp_sub_bytes(slot));
            }
            self.checkpoints.truncate(total_lines);
        } else if total_lines > self.checkpoints.len() {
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
                    clear_sub_cps(&mut self.doc_subline_cp_bytes, cp);
                }
            }
            if old_line_count == 0 && clamped_start < len {
                if let Some(cp) = self.checkpoints[clamped_start].as_mut() {
                    cp.dirty = true;
                    clear_sub_cps(&mut self.doc_subline_cp_bytes, cp);
                }
            }
            return;
        }

        for slot in &self.checkpoints[clamped_start..clamped_end] {
            self.doc_subline_cp_bytes = self
                .doc_subline_cp_bytes
                .saturating_sub(line_cp_sub_bytes(slot));
        }
        let replacement = (0..new_line_count).map(|_| None);
        self.checkpoints
            .splice(clamped_start..clamped_end, replacement);
        if clamped_start < self.checkpoints.len() {
            if let Some(cp) = self.checkpoints[clamped_start].as_mut() {
                cp.dirty = true;
                clear_sub_cps(&mut self.doc_subline_cp_bytes, cp);
            }
        }
    }

    /// Records an intra-line edit inside `line_index` beginning at UTF-8 byte
    /// offset `edit_byte_offset`, marking the line dirty while retaining any
    /// cached sub-line checkpoints strictly preceding `edit_byte_offset`.
    ///
    /// # Preconditions
    ///
    /// Sub-line checkpoints are recorded at token boundaries spaced by at least
    /// [`SUBLINE_CHECKPOINT_STRIDE`] bytes. Retaining checkpoints before
    /// `edit_byte_offset` requires that no token ending at or before a retained
    /// checkpoint depends on bytes at or after `edit_byte_offset` (for example,
    /// via a lookahead `<?before ...>` / `<!before ...>` inspecting past the
    /// checkpoint into the edited region, or an edit inside a token that started
    /// before the checkpoint). When a grammar uses lookaheads spanning beyond
    /// the preceding token boundary, pass the earliest potentially affected byte
    /// offset or call [`IncrementalHighlighter::apply_line_edit`] to invalidate
    /// all sub-line checkpoints on the line.
    pub fn apply_intra_line_edit(&mut self, line_index: usize, edit_byte_offset: usize) {
        if let Some(Some(cp)) = self.checkpoints.get_mut(line_index) {
            cp.dirty = true;
            if let Some(subs) = cp.sub_checkpoints.as_mut() {
                let old_bytes = sub_checkpoints_bytes(subs);
                subs.retain(|(off, _)| *off < edit_byte_offset);
                if subs.is_empty() {
                    cp.sub_checkpoints = None;
                    self.doc_subline_cp_bytes = self.doc_subline_cp_bytes.saturating_sub(old_bytes);
                } else {
                    subs.shrink_to_fit();
                    let new_bytes = sub_checkpoints_bytes(subs);
                    self.doc_subline_cp_bytes = self
                        .doc_subline_cp_bytes
                        .saturating_sub(old_bytes)
                        .saturating_add(new_bytes);
                }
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
            let (lh, new_cp) = self.lex_single_line(
                line_idx,
                line_text,
                cur_state,
                slice_ctx,
                emit_spans,
                None,
                step_budget,
            )?;
            lines_lexed += 1;
            let hit_limit = lh.truncated_by.is_some();
            if hit_limit {
                truncated = true;
            }
            let next_state = lh.exit_state.clone();
            self.set_checkpoint(line_idx, Some(new_cp));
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
                            clear_sub_cps(&mut self.doc_subline_cp_bytes, next_cp);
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
        get_line: F,
        step_budget: &mut usize,
    ) -> Result<ViewportHighlights, RegexRuntimeError>
    where
        F: FnMut(usize) -> &'a str,
    {
        self.highlight_viewport_clipped(total_lines, top_line, bot_line, None, get_line, step_budget)
    }

    /// Same as [`IncrementalHighlighter::highlight_viewport`], optionally
    /// clipping emitted spans and skipped ranges on each visible line to the
    /// horizontal UTF-8 byte range `col_byte_range` (widened outward to valid
    /// UTF-8 scalar boundaries when needed) while resuming from cached sub-line
    /// checkpoints on long lines.
    pub fn highlight_viewport_clipped<'a, F>(
        &mut self,
        total_lines: usize,
        top_line: usize,
        bot_line: usize,
        col_byte_range: Option<(usize, usize)>,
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
                let (lh, new_cp) = self.lex_single_line(
                    idx,
                    line_text,
                    cur_state,
                    slice_ctx,
                    false,
                    None,
                    step_budget,
                )?;
                lines_lexed += 1;
                let hit_limit = lh.truncated_by.is_some();
                if hit_limit {
                    truncated = true;
                }
                let next_state = lh.exit_state;
                self.set_checkpoint(idx, Some(new_cp));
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
                            clear_sub_cps(&mut self.doc_subline_cp_bytes, next_cp);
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

        let mut viewport_lines = Vec::with_capacity(if *step_budget == 0 {
            0
        } else {
            (bot - top).min(64)
        });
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
            let (lh, new_cp) = self.lex_single_line(
                line_idx,
                line_text,
                cur_state,
                slice_ctx,
                true,
                col_byte_range,
                step_budget,
            )?;
            lines_lexed += 1;
            let hit_limit = lh.truncated_by.is_some();
            if hit_limit {
                truncated = true;
            }
            let next_state = lh.exit_state.clone();
            self.set_checkpoint(line_idx, Some(new_cp));
            viewport_lines.push(lh);
            cur_state = next_state;
            if !hit_limit && line_idx + 1 < total_lines {
                if let Some(next_cp) = self.checkpoints[line_idx + 1].as_mut() {
                    if next_cp.entry != cur_state {
                        next_cp.dirty = true;
                        clear_sub_cps(&mut self.doc_subline_cp_bytes, next_cp);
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
                    clear_sub_cps(&mut self.doc_subline_cp_bytes, after_cp);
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

    /// Convenience wrapper highlighting a single line `line_index` clipped to
    /// horizontal UTF-8 byte range `col_byte_range`, returning `Ok(None)` if
    /// `line_index >= total_lines` or prefix repair truncated before reaching
    /// `line_index`.
    pub fn highlight_line_range<'a, F>(
        &mut self,
        total_lines: usize,
        line_index: usize,
        col_byte_range: (usize, usize),
        get_line: F,
        step_budget: &mut usize,
    ) -> Result<Option<LineHighlight>, RegexRuntimeError>
    where
        F: FnMut(usize) -> &'a str,
    {
        if line_index >= total_lines {
            return Ok(None);
        }
        let vp = self.highlight_viewport_clipped(
            total_lines,
            line_index,
            line_index + 1,
            Some(col_byte_range),
            get_line,
            step_budget,
        )?;
        Ok(vp.lines.into_iter().next())
    }

    #[allow(clippy::too_many_arguments)]
    fn lex_single_line(
        &mut self,
        line_index: usize,
        line: &str,
        entry_state: LexerState,
        slice_ctx: SliceContext,
        emit_spans: bool,
        col_byte_range: Option<(usize, usize)>,
        step_budget: &mut usize,
    ) -> Result<(LineHighlight, LineCheckpoint), RegexRuntimeError> {
        if line.len() > self.options.max_bytes {
            return Err(RegexRuntimeError::InputTooLarge(self.options.max_bytes));
        }

        let limit = line.len();
        let (clip_start, clip_end) = match col_byte_range {
            Some((rs, re)) => align_clip_range(line, rs, re),
            None => (0, limit),
        };
        let is_clipped = col_byte_range.is_some();

        // Inspect existing checkpoint for sub-line resume / clean early stop.
        let existing_cp = self
            .checkpoints
            .get_mut(line_index)
            .and_then(Option::take);
        self.doc_subline_cp_bytes = self
            .doc_subline_cp_bytes
            .saturating_sub(line_cp_sub_bytes(&existing_cp));
        let existing_matches_entry = existing_cp
            .as_ref()
            .is_some_and(|cp| cp.entry == entry_state);
        let existing_clean = existing_cp
            .as_ref()
            .is_some_and(|cp| !cp.dirty && cp.entry == entry_state);

        // Fast return on clean line with an empty horizontal window.
        if emit_spans && is_clipped && clip_start == clip_end && existing_clean {
            let cp = existing_cp.unwrap();
            let exit_state = cp.exit.clone();
            return Ok((
                LineHighlight {
                    line_index,
                    entry_state,
                    exit_state,
                    spans: Vec::new(),
                    skipped: Vec::new(),
                    truncated_by: None,
                },
                cp,
            ));
        }

        // Determine whether we can stop early at `clip_end` (preserving clean
        // exit state and sub-checkpoints) and which sub-checkpoint to resume from.
        let stop_at_clip_end = emit_spans && is_clipped && existing_clean && clip_end < limit;

        let mut preserved_clean_cp: Option<LineCheckpoint> = None;
        let mut sub_cps: Vec<(usize, LexerState)> = Vec::new();
        let mut tail_valid_subs: Vec<(usize, LexerState)> = Vec::new();
        let mut pos = 0usize;
        let mut mutated_state: Option<LexerState> = None;

        if stop_at_clip_end {
            let cp = existing_cp.unwrap();
            if let Some(subs) = cp.sub_checkpoints.as_deref() {
                let k = subs.partition_point(|(off, _)| *off <= clip_start);
                if k > 0 {
                    let (off, ref st) = subs[k - 1];
                    if off <= limit && line.is_char_boundary(off) {
                        pos = off;
                        mutated_state = Some(st.clone());
                    }
                }
            }
            preserved_clean_cp = Some(cp);
        } else if existing_matches_entry {
            if let Some(cp) = existing_cp {
                if let Some(mut subs_box) = cp.sub_checkpoints {
                    if !emit_spans {
                        // Off-screen repair: resume from the last valid prefix checkpoint.
                        while let Some(&(off, _)) = subs_box.last() {
                            if off < limit && line.is_char_boundary(off) {
                                break;
                            }
                            subs_box.pop();
                        }
                        if let Some((off, st)) = subs_box.last().cloned() {
                            pos = off;
                            mutated_state = Some(st);
                            sub_cps = *subs_box;
                        }
                    } else if is_clipped {
                        // Clipped highlight on a dirty line: resume from the largest
                        // valid prefix checkpoint <= clip_start, and retain any later
                        // untouched prefix checkpoints for a post-clip skip jump.
                        subs_box.retain(|(off, _)| *off < limit && line.is_char_boundary(*off));
                        let k = subs_box.partition_point(|(off, _)| *off <= clip_start);
                        if k > 0 {
                            let (off, st) = subs_box[k - 1].clone();
                            pos = off;
                            mutated_state = Some(st);
                        }
                        tail_valid_subs = subs_box.split_off(k);
                        sub_cps = *subs_box;
                    }
                }
            }
        }

        let cur_init_state = mutated_state.as_ref().unwrap_or(&entry_state);
        let mut active_rule = cur_init_state.rule;
        if self.grammar.get_rule(active_rule).is_none() {
            if let Some(cp) = preserved_clean_cp {
                if line_index < self.checkpoints.len() {
                    self.set_checkpoint(line_index, Some(cp));
                }
            }
            return Err(RegexRuntimeError::MissingRule(alloc::format!(
                "RuleId({})",
                active_rule.0
            )));
        }
        let mut cached_params: Option<Arc<[String]>> = if cur_init_state.params.is_empty() {
            None
        } else {
            Some(Arc::from(cur_init_state.params.clone().into_boxed_slice()))
        };

        let record_sub_cps = !stop_at_clip_end && limit >= SUBLINE_CHECKPOINT_STRIDE;
        let (sub_cp_budget, max_sub_entries, effective_stride) = if record_sub_cps {
            let doc_sub_cap = self
                .options
                .max_alloc_bytes
                .min(MAX_DOC_SUBLINE_CHECKPOINT_BYTES);
            let doc_sub_rem = doc_sub_cap.saturating_sub(self.doc_subline_cp_bytes);
            let sub_cp_budget = (self.options.max_alloc_bytes / 2)
                .min(MAX_SUBLINE_CHECKPOINT_BYTES)
                .min(doc_sub_rem);
            let min_entry_bytes = core::mem::size_of::<(usize, LexerState)>().max(1);
            let max_sub_entries =
                (sub_cp_budget / min_entry_bytes).min(MAX_SUBLINE_CHECKPOINT_ENTRIES);
            let effective_stride = if max_sub_entries == 0 {
                usize::MAX
            } else {
                SUBLINE_CHECKPOINT_STRIDE.max(limit.div_ceil(max_sub_entries))
            };
            (sub_cp_budget, max_sub_entries, effective_stride)
        } else {
            (0, 0, usize::MAX)
        };
        let mut sub_cp_bytes: usize = if sub_cps.is_empty() {
            0
        } else {
            sub_checkpoints_bytes(&sub_cps)
        };
        let mut last_sub_cp_pos = sub_cps.last().map_or(0, |(off, _)| *off);

        let initial_outer = *step_budget;
        let effective_budget = initial_outer.min(self.options.max_steps);
        let mut skipped: Vec<(usize, usize)> = Vec::new();
        let mut truncated_by: Option<RegexRuntimeError> = None;
        let mut fatal_err: Option<RegexRuntimeError> = None;

        let raw_transparent = self.has_transparent.then_some(self.transparent_rules.as_slice());
        let eff_transparent = self
            .has_transparent
            .then_some(self.effective_transparent.as_slice());
        let non_trans_mask = Some(self.non_transition_mask.as_slice());

        let scratch = core::mem::take(&mut self.vm_scratch);
        let mut vm = self.grammar.bytecode.line_highlighter_vm(
            line,
            active_rule,
            slice_ctx,
            self.options,
            effective_budget,
            scratch,
        );

        let loop_end = if stop_at_clip_end { clip_end } else { limit };

        while pos < loop_end {
            // Once past `clip_end` on a dirty line with untouched later prefix
            // sub-checkpoints (e.g. an edit occurred far to the right of the
            // current horizontal window), jump straight to the last valid
            // untouched checkpoint before lexing the dirty tail.
            if emit_spans && is_clipped && pos >= clip_end && !tail_valid_subs.is_empty() {
                if let Some(&(last_off, _)) = tail_valid_subs.last() {
                    if last_off > pos && last_off < limit && line.is_char_boundary(last_off) {
                        let (final_off, final_st) = tail_valid_subs.pop().unwrap();
                        for (off, st) in tail_valid_subs.drain(..) {
                            if record_sub_cps && off > last_sub_cp_pos && sub_cps.len() < max_sub_entries {
                                let est = lexer_state_bytes(&st);
                                if sub_cp_bytes.saturating_add(est) <= sub_cp_budget {
                                    sub_cp_bytes = sub_cp_bytes.saturating_add(est);
                                    last_sub_cp_pos = off;
                                    sub_cps.push((off, st));
                                }
                            }
                        }
                        if record_sub_cps && final_off > last_sub_cp_pos && sub_cps.len() < max_sub_entries {
                            let est = lexer_state_bytes(&final_st);
                            if sub_cp_bytes.saturating_add(est) <= sub_cp_budget {
                                sub_cp_bytes = sub_cp_bytes.saturating_add(est);
                                last_sub_cp_pos = final_off;
                                sub_cps.push((final_off, final_st.clone()));
                            }
                        }
                        pos = final_off;
                        active_rule = final_st.rule;
                        if self.grammar.get_rule(active_rule).is_none() {
                            fatal_err = Some(RegexRuntimeError::MissingRule(
                                alloc::format!("RuleId({})", active_rule.0),
                            ));
                            break;
                        }
                        cached_params = if final_st.params.is_empty() {
                            None
                        } else {
                            Some(Arc::from(final_st.params.clone().into_boxed_slice()))
                        };
                        mutated_state = Some(final_st);
                        continue;
                    }
                }
                tail_valid_subs.clear();
            }

            let in_visible_window = emit_spans && pos >= clip_start && pos < clip_end;
            let pre_clip_zone = emit_spans && pos < clip_start;

            if in_visible_window {
                vm.set_record_spans(true);
                vm.set_transparent_mask(eff_transparent);
            } else if !self.has_transitions {
                vm.set_record_spans(false);
                vm.set_transparent_mask(None);
            } else {
                vm.set_record_spans(true);
                vm.set_transparent_mask(non_trans_mask);
            }

            let mark_len = vm.mark_span_len();
            match vm.match_active_rule_at(active_rule, cached_params.as_ref(), pos) {
                Ok(Some((mut end, mut m_start, mut m_end))) => {
                    // Rare case (at most once per line): a token that started before
                    // `clip_start` straddles into `[clip_start, clip_end)`. Re-match
                    // that single token in visible mode to recover its exact spans.
                    let mut straddled_into_window = false;
                    if pre_clip_zone && end > clip_start && clip_start < clip_end {
                        vm.truncate_spans_and_refund(mark_len);
                        vm.set_record_spans(true);
                        vm.set_transparent_mask(eff_transparent);
                        match vm.match_active_rule_at(active_rule, cached_params.as_ref(), pos) {
                            Ok(Some((re_end, re_ms, re_me))) => {
                                end = re_end;
                                m_start = re_ms;
                                m_end = re_me;
                                straddled_into_window = true;
                            }
                            Ok(None) => {
                                vm.truncate_spans_and_refund(mark_len);
                                pos = end;
                                continue;
                            }
                            Err(err) => {
                                vm.truncate_spans_and_refund(mark_len);
                                truncated_by = Some(err);
                                break;
                            }
                        }
                    }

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

                    let keep_spans = in_visible_window || straddled_into_window;
                    if keep_spans {
                        if m_end > m_start {
                            if let Err(err) = vm.push_outer_span(active_rule, m_start, m_end) {
                                vm.truncate_spans_and_refund(mark_len);
                                truncated_by = Some(err);
                                break;
                            }
                        }
                        if is_clipped || (self.has_transparent && self.has_transitions) {
                            vm.retain_clipped_and_visible_since(
                                mark_len,
                                clip_start,
                                clip_end,
                                raw_transparent,
                            );
                        }
                    } else {
                        vm.truncate_spans_and_refund(mark_len);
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
                    vm.truncate_spans_and_refund(mark_len);
                    let ch_len = line[pos..].chars().next().map_or(1, char::len_utf8);
                    let next_pos = (pos + ch_len).min(limit);
                    if emit_spans {
                        let sk_s = pos.max(clip_start);
                        let sk_e = next_pos.min(clip_end);
                        if sk_s < sk_e {
                            let coalesce = skipped.last_mut().is_some_and(|last| {
                                if last.1 == sk_s {
                                    last.1 = sk_e;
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
                                skipped.push((sk_s, sk_e));
                            }
                        }
                    }
                    pos = next_pos;
                }
                Err(err) => {
                    vm.truncate_spans_and_refund(mark_len);
                    truncated_by = Some(err);
                    break;
                }
            }

            if record_sub_cps
                && pos < limit
                && pos.saturating_sub(last_sub_cp_pos) >= effective_stride
                && sub_cps.len() < max_sub_entries
            {
                let st_ref = mutated_state.as_ref().unwrap_or(&entry_state);
                let est = lexer_state_bytes(st_ref);
                if sub_cp_bytes.saturating_add(est) <= sub_cp_budget {
                    sub_cps.push((pos, st_ref.clone()));
                    sub_cp_bytes = sub_cp_bytes.saturating_add(est);
                    last_sub_cp_pos = pos;
                }
            }

            // Reconcile transient per-token VM allocations back to live retained memory
            // only when live usage approaches the allocation budget (or span_trail grew
            // oversized) so normal short lines avoid per-token scratch-capacity scans.
            if vm.should_reconcile_alloc() {
                let extra_retained = skipped
                    .capacity()
                    .saturating_mul(core::mem::size_of::<(usize, usize)>())
                    .saturating_add(sub_cp_bytes)
                    .saturating_add(
                        sub_cps
                            .capacity()
                            .saturating_sub(sub_cps.len())
                            .saturating_mul(core::mem::size_of::<(usize, LexerState)>()),
                    );
                vm.reconcile_live_alloc(extra_retained);
            }
        }

        let spans = if emit_spans {
            vm.take_spans()
        } else {
            Vec::new()
        };
        let remaining_budget = vm.remaining_budget();
        self.vm_scratch = vm.into_scratch();
        let consumed = effective_budget.saturating_sub(remaining_budget);
        *step_budget = initial_outer.saturating_sub(consumed);

        if let Some(err) = fatal_err {
            if let Some(cp) = preserved_clean_cp {
                if line_index < self.checkpoints.len() {
                    self.set_checkpoint(line_index, Some(cp));
                }
            }
            return Err(err);
        }

        let hit_limit = truncated_by.is_some();
        let (exit_state, new_cp) = if let Some(clean_cp) = preserved_clean_cp {
            let exit = clean_cp.exit.clone();
            (exit, clean_cp)
        } else {
            let exit = mutated_state.unwrap_or_else(|| entry_state.clone());
            let subs_opt = if sub_cps.is_empty() {
                None
            } else {
                sub_cps.shrink_to_fit();
                Some(Box::new(sub_cps))
            };
            let cp = LineCheckpoint {
                entry: entry_state.clone(),
                exit: exit.clone(),
                dirty: hit_limit,
                sub_checkpoints: subs_opt,
            };
            (exit, cp)
        };

        Ok((
            LineHighlight {
                line_index,
                entry_state,
                exit_state,
                spans,
                skipped,
                truncated_by,
            },
            new_cp,
        ))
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

    #[test]
    fn wave12c_phase1a_p1_p2_highlight_budgets_doc_subcp_cap_take_spans_and_tail_move() {
        use super::SUBLINE_CHECKPOINT_STRIDE;

        let toka = RegexFlags { ratchet: true, ascii: true, ..RegexFlags::default() };
        let mut g = BTreeMap::new();
        g.insert("kw".to_string(), Arc::new(RegexProgram::compile("'let' | 'return'", toka).unwrap()));
        g.insert("id".to_string(), Arc::new(RegexProgram::compile("<alpha> [ <alnum> | '_' ]*", toka).unwrap()));
        g.insert("num".to_string(), Arc::new(RegexProgram::compile("<digit>+", toka).unwrap()));
        g.insert("ws".to_string(), Arc::new(RegexProgram::compile(r"\s+", toka).unwrap()));
        g.insert("punct".to_string(), Arc::new(RegexProgram::compile("<[=;,(){}+-]>", toka).unwrap()));
        g.insert("tok".to_string(), Arc::new(RegexProgram::compile("<kw> | <id> | <num> | <ws> | <punct>", toka).unwrap()));
        let cg = Arc::new(CompiledGrammar::compile(g).unwrap());
        let tok_id = cg.rule_id("tok").unwrap();
        let ws_id = cg.rule_id("ws").unwrap();

        // P1.7: Huge viewport with zero or tiny step budget caps upfront `viewport_lines` capacity.
        let mut hl_cap = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, GrammarOptions::default());
        let mut b_zero = 0usize;
        let vp_zero = hl_cap
            .highlight_viewport(100_000, 0, 100_000, |_| "let x = 1;", &mut b_zero)
            .expect("zero-budget huge viewport must return truncated cleanly");
        assert!(vp_zero.truncated && vp_zero.lines.is_empty());
        assert_eq!(vp_zero.lines.capacity(), 0);
        let mut b_tiny = 1usize;
        let vp_tiny = hl_cap
            .highlight_viewport(100_000, 0, 100_000, |_| "let x = 1;", &mut b_tiny)
            .expect("tiny-budget huge viewport must return truncated cleanly");
        assert!(vp_tiny.truncated && vp_tiny.lines.capacity() <= 64);

        // P1.8: Document-wide sub-checkpoint byte cap across many long lines + exact reclamation
        // on `apply_intra_line_edit`, `apply_line_edit`, and `sync_line_count(0)`, plus `take_spans`.
        let chunk = "let alpha = 12345; return beta; ";
        let long_line = chunk.repeat((SUBLINE_CHECKPOINT_STRIDE * 4) / chunk.len() + 2);
        assert!(long_line.len() > SUBLINE_CHECKPOINT_STRIDE * 4);
        let doc_cap = 2_048usize;
        let opts_doc = GrammarOptions {
            max_steps: 20_000_000,
            max_alloc_bytes: doc_cap,
            ..GrammarOptions::default()
        };
        // Off-screen highlighting of 40 long lines populates sub-line checkpoints up to `doc_cap`.
        let mut hl_doc = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, opts_doc);
        let mut b_doc = 20_000_000usize;
        let vp_doc = hl_doc
            .highlight_viewport(41, 40, 41, |i| if i < 40 { long_line.as_str() } else { "let z = 1;" }, &mut b_doc)
            .expect("offscreen long lines must respect doc sub-checkpoint cap");
        assert!(!vp_doc.truncated);
        assert!(hl_doc.doc_subline_checkpoint_bytes() > 0);
        assert!(
            hl_doc.doc_subline_checkpoint_bytes() <= doc_cap,
            "doc subline checkpoint bytes {} exceeded cap {}",
            hl_doc.doc_subline_checkpoint_bytes(),
            doc_cap
        );
        // `apply_intra_line_edit` and `apply_line_edit` and `sync_line_count(0)` reclaim accurately.
        let before_intra = hl_doc.doc_subline_checkpoint_bytes();
        hl_doc.apply_intra_line_edit(0, SUBLINE_CHECKPOINT_STRIDE);
        assert!(hl_doc.doc_subline_checkpoint_bytes() <= before_intra);
        hl_doc.apply_line_edit(0, 10, 10);
        hl_doc.sync_line_count(0);
        assert_eq!(hl_doc.doc_subline_checkpoint_bytes(), 0);

        // `take_spans` hands ownership of `span_trail` directly to `LineHighlight.spans` (no 2x copy).
        let opts_wide = GrammarOptions {
            max_steps: 10_000_000,
            max_alloc_bytes: 4 * 1024 * 1024,
            ..GrammarOptions::default()
        };
        let mut hl_own = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, opts_wide);
        let mut b_own = 10_000_000usize;
        let vp_own = hl_own
            .highlight_viewport(1, 0, 1, |_| long_line.as_str(), &mut b_own)
            .expect("long line highlight must succeed");
        assert!(!vp_own.truncated && vp_own.lines[0].spans.len() > 200);
        assert!(
            hl_own.vm_scratch.retained_capacity_bytes() < vp_own.lines[0].spans.len() * core::mem::size_of::<crate::regex::HighlightSpan>(),
            "vm_scratch must not retain a duplicate copy of emitted span_trail"
        );

        // P2.14: Moving `tail_valid_subs` without cloning preserves exact spans & exit state
        // when editing far to the right of a clipped horizontal window.
        let edit_at = (long_line.len() * 3) / 4;
        let aligned_edit = (edit_at / chunk.len()) * chunk.len();
        hl_own.apply_intra_line_edit(0, aligned_edit);
        assert!(hl_own.subline_checkpoint_count(0) >= 3);
        let mut edited_long = long_line.clone();
        edited_long.replace_range(aligned_edit..aligned_edit + 3, "ret");
        let mut b_tail = 10_000_000usize;
        let lh_tail = hl_own
            .highlight_line_range(1, 0, (0, 128), |_| edited_long.as_str(), &mut b_tail)
            .unwrap()
            .expect("clipped highlight with tail_valid_subs jump must succeed");
        let mut hl_ref = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, opts_wide);
        let mut b_ref = 10_000_000usize;
        let lh_ref = hl_ref
            .highlight_line_range(1, 0, (0, 128), |_| edited_long.as_str(), &mut b_ref)
            .unwrap()
            .expect("reference clipped highlight must succeed");
        assert_eq!(lh_tail.spans, lh_ref.spans);
        assert_eq!(lh_tail.exit_state, lh_ref.exit_state);

        // P1.10c: `scan_highlights_filtered` subtracts `mask_bytes` from forwarded `max_alloc_bytes`.
        let tiny_mask_opts = GrammarOptions {
            max_alloc_bytes: core::mem::size_of::<u64>(),
            max_steps: 100_000,
            ..GrammarOptions::default()
        };
        let mut b_filt = 100_000usize;
        let res_filt = cg
            .scan_highlights_filtered(
                tok_id,
                &[],
                &[ws_id],
                "let x = 1;",
                0,
                10,
                crate::regex::SliceContext::full_document(),
                tiny_mask_opts,
                &mut b_filt,
            )
            .expect("scan_highlights_filtered must return truncated result when mask exhausts budget");
        assert!(
            matches!(res_filt.truncated_by, Some(RegexRuntimeError::OutputLimitExceeded(0))),
            "expected forwarded max_alloc_bytes == 0 after subtracting mask_bytes, got {:?}",
            res_filt.truncated_by
        );

        // Short lines (`<= 64` spans) retain `VmScratch.span_trail`'s warm backing buffer across
        // repeated 1-line edits while returning an exact-capacity `LineHighlight.spans`.
        let mut hl_short = IncrementalHighlighter::new(Arc::clone(&cg), tok_id, opts_wide);
        let short_v1 = "let alpha = 123; return beta;";
        let short_v2 = "let gamma = 456; return delta;";
        let mut bs1 = 500_000usize;
        let vps1 = hl_short
            .highlight_viewport(1, 0, 1, |_| short_v1, &mut bs1)
            .expect("short line warmup must succeed");
        assert!(!vps1.truncated && vps1.lines[0].spans.len() <= 64 && !vps1.lines[0].spans.is_empty());
        assert_eq!(vps1.lines[0].spans.capacity(), vps1.lines[0].spans.len());
        let span_id_before = hl_short.vm_scratch.span_trail_identity();
        assert!(span_id_before.1 > 0, "short line must retain warm span_trail capacity");

        hl_short.apply_line_edit(0, 1, 1);
        let mut bs2 = 500_000usize;
        let vps2 = hl_short
            .update_from_edit(1, 0, 1, |_| short_v2, &mut bs2)
            .expect("short line 1-line edit must succeed");
        assert!(!vps2.truncated && vps2.lines.len() == 1);
        assert_eq!(vps2.lines[0].spans.capacity(), vps2.lines[0].spans.len());
        assert_eq!(
            hl_short.vm_scratch.span_trail_identity(),
            span_id_before,
            "short line 1-line edit must reuse warm span_trail without reallocation"
        );
    }
}
