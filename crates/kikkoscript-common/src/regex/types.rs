use alloc::{
    collections::{BTreeMap, BinaryHeap},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

/// Default maximum grammar subrule call nesting depth.
pub const DEFAULT_MAX_RULE_DEPTH: usize = 96;

/// Default maximum grammar input length in bytes (16 MiB).
pub const DEFAULT_MAX_GRAMMAR_BYTES: usize = 16 * 1024 * 1024;

/// Match result for a single regex match (`regex-match` / `regex-find-all`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegexMatch {
    pub text: String,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, String>,
    /// Raku S05 static positional captures: trailing unset optional slots are
    /// trimmed while interior unset optional slots remain `None` (distinct from
    /// a matched empty string `Some("")`).
    pub pos: Vec<Option<String>>,
}

/// Zero-copy span-only parse tree node produced internally and returned by
/// `grammar-parse-spans`. Stores byte offsets `(start, end)` with zero
/// substring allocation during parsing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpanNode {
    pub rule: String,
    pub alias: Option<String>,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, (usize, usize)>,
    pub captures_all: BTreeMap<String, Vec<(usize, usize)>>,
    pub children: Vec<SpanNode>,
}

impl Drop for SpanNode {
    fn drop(&mut self) {
        if self.children.is_empty() {
            return;
        }
        let mut stack = core::mem::take(&mut self.children);
        while let Some(mut node) = stack.pop() {
            stack.extend(core::mem::take(&mut node.children));
        }
    }
}

impl SpanNode {
    /// Iterative post-order materialization of string slices from `input`
    /// (zero Rust stack recursion, safe on deep CSTs).
    pub fn materialize(self, input: &str) -> ParseNode {
        struct Frame {
            rule: String,
            alias: Option<String>,
            start: usize,
            end: usize,
            captures: BTreeMap<String, (usize, usize)>,
            captures_all: BTreeMap<String, Vec<(usize, usize)>>,
            pending: Vec<SpanNode>,
            built: Vec<ParseNode>,
        }
        let make_frame = |mut node: SpanNode| {
            let mut kids = core::mem::take(&mut node.children);
            kids.reverse();
            Frame {
                rule: core::mem::take(&mut node.rule),
                alias: node.alias.take(),
                start: node.start,
                end: node.end,
                captures: core::mem::take(&mut node.captures),
                captures_all: core::mem::take(&mut node.captures_all),
                pending: kids,
                built: Vec::new(),
            }
        };
        let mut stack = vec![make_frame(self)];
        while let Some(top) = stack.last_mut() {
            if let Some(child) = top.pending.pop() {
                stack.push(make_frame(child));
                continue;
            }
            let frame = stack.pop().unwrap();
            let text = input
                .get(frame.start..frame.end)
                .unwrap_or("")
                .to_string();
            let captures = frame
                .captures
                .into_iter()
                .map(|(k, (s, e))| (k, input.get(s..e).unwrap_or("").to_string()))
                .collect();
            let captures_all = frame
                .captures_all
                .into_iter()
                .map(|(k, spans)| {
                    (
                        k,
                        spans
                            .into_iter()
                            .map(|(s, e)| input.get(s..e).unwrap_or("").to_string())
                            .collect(),
                    )
                })
                .collect();
            let built = ParseNode {
                rule: frame.rule,
                alias: frame.alias,
                text,
                start: frame.start,
                end: frame.end,
                captures,
                captures_all,
                children: frame.built,
            };
            if let Some(parent) = stack.last_mut() {
                parent.built.push(built);
            } else {
                return built;
            }
        }
        unreachable!("SpanNode::materialize stack starts with root")
    }
}

/// Structured parse tree node produced by `grammar-parse` / `grammar-parse-tree`
/// / `grammar-parse-result`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseNode {
    pub rule: String,
    pub alias: Option<String>,
    pub text: String,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, String>,
    pub captures_all: BTreeMap<String, Vec<String>>,
    pub children: Vec<ParseNode>,
}

impl Drop for ParseNode {
    fn drop(&mut self) {
        if self.children.is_empty() {
            return;
        }
        let mut stack = core::mem::take(&mut self.children);
        while let Some(mut node) = stack.pop() {
            stack.extend(core::mem::take(&mut node.children));
        }
    }
}

/// Dense 0-based identifier for a rule inside a compiled grammar or scope map.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(pub u32);

/// Compact, zero-allocation `Copy` highlight span emitted directly by flat-span
/// grammar matching (24 bytes on 64-bit targets).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HighlightSpan {
    pub rule_id: RuleId,
    pub depth: u16,
    pub start: usize,
    pub end: usize,
}

const _: () = assert!(core::mem::size_of::<HighlightSpan>() <= 24);

/// Result of flat, zero-`SpanNode` highlight scanning over a live-edited buffer
/// or viewport slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatScanResult {
    /// Raw matched highlight spans (potentially nested when subrules capture inner tokens).
    pub spans: Vec<HighlightSpan>,
    /// Coalesced unmatched/error byte ranges `(start, end)` skipped during resynchronization.
    pub skipped: Vec<(usize, usize)>,
    /// Byte offset in `input` where scanning stopped.
    pub end_offset: usize,
    /// Non-`None` when scanning halted early due to a resource cap while preserving
    /// all spans already collected up to `end_offset`.
    pub truncated_by: Option<RegexRuntimeError>,
}

/// Flattens potentially nested or overlapping [`HighlightSpan`]s into a strictly
/// sorted, non-overlapping sequence of `(scope_id, start..end)` ranges ready
/// for editor overlay renderers such as Helix's `OverlayHighlights::Heterogenous`.
///
/// Spans whose `rule_id` maps to `None` via `resolve_scope` act as transparent
/// containers (their nested children still render). When multiple mapped spans
/// overlap, the deepest span (highest `depth`, breaking ties by narrower width,
/// then later emission order) wins, splitting enclosing parent spans cleanly
/// around nested tokens such as escape sequences or string interpolations.
/// Adjacent output ranges with the same `scope_id` are coalesced.
pub fn flatten_non_overlapping<F>(
    spans: &[HighlightSpan],
    mut resolve_scope: F,
) -> Vec<(u32, core::ops::Range<usize>)>
where
    F: FnMut(RuleId) -> Option<u32>,
{
    const INLINE_MAPPED: usize = 64;
    const INLINE_NEST: usize = 16;

    #[derive(Clone, Copy)]
    struct MappedSpan {
        start: usize,
        end: usize,
        scope: u32,
        depth: u16,
    }

    const EMPTY_MAPPED: MappedSpan = MappedSpan {
        start: 0,
        end: 0,
        scope: 0,
        depth: 0,
    };

    #[inline]
    fn emit_rev(
        out: &mut Vec<(u32, core::ops::Range<usize>)>,
        scope: u32,
        start: usize,
        end: usize,
    ) {
        if let Some(last) = out.last_mut() {
            if last.0 == scope && last.1.start == end {
                last.1.start = start;
                return;
            }
        }
        out.push((scope, start..end));
    }

    // Pass 1: resolve each non-empty span at most once in exact forward order,
    // collapsing consecutive identical ranges via shadow deduplication.
    let mut inline_buf = [EMPTY_MAPPED; INLINE_MAPPED];
    let mut inline_len = 0usize;
    let mut heap_buf: Vec<MappedSpan> = Vec::new();
    let mut spilled = false;
    let mut strictly_disjoint = true;

    for sp in spans {
        if sp.start >= sp.end {
            continue;
        }
        let Some(scope) = resolve_scope(sp.rule_id) else {
            continue;
        };
        let prev = if spilled {
            heap_buf.last_mut()
        } else if inline_len > 0 {
            Some(&mut inline_buf[inline_len - 1])
        } else {
            None
        };
        if let Some(p) = prev {
            if p.start == sp.start && p.end == sp.end {
                if sp.depth >= p.depth {
                    p.scope = scope;
                    p.depth = sp.depth;
                }
                continue;
            }
            if sp.start < p.end {
                strictly_disjoint = false;
            }
        }
        let item = MappedSpan {
            start: sp.start,
            end: sp.end,
            scope,
            depth: sp.depth,
        };
        if spilled {
            heap_buf.push(item);
        } else if inline_len < INLINE_MAPPED {
            inline_buf[inline_len] = item;
            inline_len += 1;
        } else {
            heap_buf = Vec::with_capacity(spans.len().max(INLINE_MAPPED + 1));
            heap_buf.extend_from_slice(&inline_buf);
            heap_buf.push(item);
            spilled = true;
        }
    }

    let mapped: &[MappedSpan] = if spilled {
        &heap_buf
    } else {
        &inline_buf[..inline_len]
    };
    if mapped.is_empty() {
        return Vec::new();
    }

    // Tier 1: strictly disjoint ascending spans -> single forward pass with coalescing.
    let mut out: Vec<(u32, core::ops::Range<usize>)> = Vec::with_capacity(mapped.len());
    if strictly_disjoint {
        for &m in mapped {
            if let Some(last) = out.last_mut() {
                if last.0 == m.scope && last.1.end == m.start {
                    last.1.end = m.end;
                    continue;
                }
            }
            out.push((m.scope, m.start..m.end));
        }
        return out;
    }

    // Tier 2: O(N) reverse pre-order stack for post-order properly nested spans.
    let mut nest_inline = [EMPTY_MAPPED; INLINE_NEST];
    let mut nest_len = 0usize;
    let mut nest_heap: Vec<MappedSpan> = Vec::new();
    let mut nest_spilled = false;
    let mut cursor = usize::MAX;
    let mut tier2_ok = true;

    for &cur in mapped.iter().rev() {
        if cur.end > cursor {
            tier2_ok = false;
            break;
        }
        loop {
            let top = if nest_spilled {
                nest_heap.last().copied()
            } else if nest_len > 0 {
                Some(nest_inline[nest_len - 1])
            } else {
                None
            };
            let Some(t) = top else { break };
            if cur.end > t.start {
                break;
            }
            if t.start < cursor {
                emit_rev(&mut out, t.scope, t.start, cursor);
                cursor = t.start;
            }
            if nest_spilled {
                nest_heap.pop();
            } else {
                nest_len -= 1;
            }
        }
        let top = if nest_spilled {
            nest_heap.last().copied()
        } else if nest_len > 0 {
            Some(nest_inline[nest_len - 1])
        } else {
            None
        };
        if let Some(t) = top {
            let cur_beats_top = cur.depth > t.depth
                || (cur.depth == t.depth && (cur.end - cur.start) < (t.end - t.start));
            if cur.start < t.start || !cur_beats_top {
                tier2_ok = false;
                break;
            }
            if cur.end < cursor {
                emit_rev(&mut out, t.scope, cur.end, cursor);
            }
        }
        cursor = cur.end;
        if nest_spilled {
            nest_heap.push(cur);
        } else if nest_len < INLINE_NEST {
            nest_inline[nest_len] = cur;
            nest_len += 1;
        } else {
            nest_heap = Vec::with_capacity(INLINE_NEST * 2);
            nest_heap.extend_from_slice(&nest_inline);
            nest_heap.push(cur);
            nest_spilled = true;
        }
    }

    if tier2_ok {
        loop {
            let top = if nest_spilled {
                nest_heap.pop()
            } else if nest_len > 0 {
                nest_len -= 1;
                Some(nest_inline[nest_len])
            } else {
                None
            };
            let Some(t) = top else { break };
            if t.start < cursor {
                emit_rev(&mut out, t.scope, t.start, cursor);
                cursor = t.start;
            }
        }
        out.reverse();
        return out;
    }

    // Tier 3: O(N log N) lazy-deletion BinaryHeap event-sweep fallback reusing
    // already-resolved `mapped`.
    const END_SENTINEL: usize = usize::MAX;

    #[derive(Clone, Copy)]
    struct ActiveSpan {
        depth: u16,
        width: usize,
        idx: usize,
        end: usize,
    }

    impl PartialEq for ActiveSpan {
        #[inline]
        fn eq(&self, other: &Self) -> bool {
            self.depth == other.depth && self.width == other.width && self.idx == other.idx
        }
    }

    impl Eq for ActiveSpan {}

    impl Ord for ActiveSpan {
        #[inline]
        fn cmp(&self, other: &Self) -> core::cmp::Ordering {
            self.depth
                .cmp(&other.depth)
                .then_with(|| other.width.cmp(&self.width))
                .then_with(|| self.idx.cmp(&other.idx))
        }
    }

    impl PartialOrd for ActiveSpan {
        #[inline]
        fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
            Some(self.cmp(other))
        }
    }

    out.clear();
    let mut events: Vec<(usize, usize)> = Vec::with_capacity(mapped.len().saturating_mul(2));
    for (idx, m) in mapped.iter().enumerate() {
        events.push((m.start, idx));
        events.push((m.end, END_SENTINEL));
    }
    events.sort_unstable_by_key(|&(pos, _)| pos);

    let mut heap: BinaryHeap<ActiveSpan> = BinaryHeap::with_capacity(mapped.len().min(1024));
    let mut prev_pos = events[0].0;
    let mut ev_idx = 0usize;

    while ev_idx < events.len() {
        let cur_pos = events[ev_idx].0;
        if cur_pos > prev_pos {
            while let Some(top) = heap.peek() {
                if top.end <= prev_pos {
                    heap.pop();
                } else {
                    break;
                }
            }
            if let Some(best) = heap.peek() {
                let scope = mapped[best.idx].scope;
                if let Some(last) = out.last_mut() {
                    if last.0 == scope && last.1.end == prev_pos {
                        last.1.end = cur_pos;
                    } else {
                        out.push((scope, prev_pos..cur_pos));
                    }
                } else {
                    out.push((scope, prev_pos..cur_pos));
                }
            }
        }

        while ev_idx < events.len() && events[ev_idx].0 == cur_pos {
            let idx = events[ev_idx].1;
            if idx != END_SENTINEL {
                let m = &mapped[idx];
                heap.push(ActiveSpan {
                    depth: m.depth,
                    width: m.end - m.start,
                    idx,
                    end: m.end,
                });
            }
            ev_idx += 1;
        }
        prev_pos = cur_pos;
    }

    out
}

/// Boundary metadata describing how an input `&str` slice sits inside a larger
/// host buffer (such as a Helix `ropey::Rope`), preserving exact anchor (`^`,
/// `$`, `^^`, `$$`, `\b`, `<<`, `>>`) and `<ws>` word-boundary semantics
/// without copying the entire document.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SliceContext {
    /// Byte offset of byte `0` of `input` inside the full document.
    /// Returned matcher spans remain slice-relative (0-based into `input`);
    /// hosts add `doc_byte_offset` when mapping back to document coordinates.
    pub doc_byte_offset: usize,
    /// `true` if byte `0` of `input` is byte `0` of the full document (`^` matches at 0).
    pub at_doc_start: bool,
    /// `true` if `input.len()` is the end of the full document (`$` matches at `input.len()`).
    pub at_doc_end: bool,
    /// Optional Unicode scalar immediately preceding `input[0]` in the full document.
    pub prev_char: Option<char>,
    /// Optional Unicode scalar immediately following `input[input.len()]` in the full document.
    pub next_char: Option<char>,
}

impl Default for SliceContext {
    fn default() -> Self {
        SliceContext {
            doc_byte_offset: 0,
            at_doc_start: true,
            at_doc_end: true,
            prev_char: None,
            next_char: None,
        }
    }
}

impl SliceContext {
    /// Full standalone document starting at byte 0 and ending at EOF.
    pub const fn full_document() -> Self {
        SliceContext {
            doc_byte_offset: 0,
            at_doc_start: true,
            at_doc_end: true,
            prev_char: None,
            next_char: None,
        }
    }

    /// Sub-slice of a larger document with optional surrounding boundary chars.
    pub const fn subslice(
        doc_byte_offset: usize,
        at_doc_start: bool,
        at_doc_end: bool,
        prev_char: Option<char>,
        next_char: Option<char>,
    ) -> Self {
        SliceContext {
            doc_byte_offset,
            at_doc_start,
            at_doc_end,
            prev_char,
            next_char,
        }
    }
}

/// Result of best-effort / resynchronizing grammar scanning over a live-edited
/// buffer or viewport slice (`scan_grammar_spans`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartialScanResult {
    /// Matched token/rule span trees in document-ascending order (slice-relative offsets).
    pub nodes: Vec<SpanNode>,
    /// Coalesced unmatched/error byte ranges `(start, end)` skipped during resynchronization.
    pub skipped: Vec<(usize, usize)>,
    /// Byte offset in `input` where scanning stopped (equals `end_offset` unless
    /// truncated early by a resource cap).
    pub end_offset: usize,
    /// Non-`None` when scanning halted early due to a resource cap while preserving
    /// all spans already collected up to `end_offset`.
    pub truncated_by: Option<RegexRuntimeError>,
}

/// Resource limits for [`parse_grammar_spans`] / [`parse_grammar_result`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrammarOptions {
    /// Maximum rule call nesting depth (default `96`).
    pub max_depth: usize,
    /// Maximum matcher step budget (default `5_000_000`).
    pub max_steps: usize,
    /// Maximum input length in bytes (default `16 MiB`, matching `std.grammar.default-opts`).
    pub max_bytes: usize,
    /// Maximum internal matcher trail & CST allocation budget in bytes (default `64 MiB`).
    pub max_alloc_bytes: usize,
    /// Optional byte window capping how far backward `<?after ...>` / `<!after ...>`
    /// lookbehind scans before `pos` (`None` = unbounded, default). Setting e.g.
    /// `Some(256)` prevents O(N) lookbehind scans in large editor buffers.
    pub max_lookbehind_bytes: Option<usize>,
}

impl GrammarOptions {
    /// Returns a copy of these options with an explicit lookbehind byte cap.
    pub const fn with_max_lookbehind_bytes(mut self, max_lookbehind_bytes: Option<usize>) -> Self {
        self.max_lookbehind_bytes = max_lookbehind_bytes;
        self
    }
}

impl Default for GrammarOptions {
    fn default() -> Self {
        GrammarOptions {
            max_depth: DEFAULT_MAX_RULE_DEPTH,
            max_steps: 5_000_000,
            max_bytes: DEFAULT_MAX_GRAMMAR_BYTES,
            max_alloc_bytes: 64 * 1024 * 1024,
            max_lookbehind_bytes: None,
        }
    }
}

/// Machine-readable category of a grammar [`ParseError`].
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ParseErrorKind {
    ParseError,
    StepBudget,
    OutputLimit,
    MaxDepth,
    InputTooLarge,
    MissingRule,
    LeftRecursion,
}

impl ParseErrorKind {
    /// Returns the canonical KikkoScript diagnostic kind string.
    pub const fn as_str(self) -> &'static str {
        match self {
            ParseErrorKind::ParseError => "Parse-Error",
            ParseErrorKind::StepBudget => "Step-Budget",
            ParseErrorKind::OutputLimit => "Output-Limit",
            ParseErrorKind::MaxDepth => "Max-Depth",
            ParseErrorKind::InputTooLarge => "Input-Too-Large",
            ParseErrorKind::MissingRule => "Missing-Rule",
            ParseErrorKind::LeftRecursion => "Left-Recursion",
        }
    }
}

impl fmt::Display for ParseErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Structured diagnostic returned on grammar parse failure or resource limit hit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    /// Machine-readable error category.
    pub kind: ParseErrorKind,
    /// 0-based byte offset of the deepest (or committed) failure.
    pub offset: usize,
    /// 1-based line number at `offset`.
    pub line: usize,
    /// 1-based column (UTF-8 scalar count) at `offset`.
    pub col: usize,
    /// Innermost grammar rule active at `offset`.
    pub rule: String,
    /// Expected tokens/classes collected at `offset`.
    pub expected: Vec<String>,
    /// Concise description of what was found at `offset` (highlighting control/BiDi chars).
    pub found: String,
    /// `true` when failure occurred after a `::` or `:::` cut/commit point.
    pub committed: bool,
    /// Human-readable single-line error message.
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl core::error::Error for ParseError {}

/// Event category recorded in a grammar [`TraceEvent`].
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TraceEventKind {
    Enter,
    Match,
    Fail,
    Backtrack,
    Ltm,
    Conj,
    Goal,
    Cut,
}

impl TraceEventKind {
    /// Returns the canonical KikkoScript trace kind string.
    pub const fn as_str(self) -> &'static str {
        match self {
            TraceEventKind::Enter => "enter",
            TraceEventKind::Match => "match",
            TraceEventKind::Fail => "fail",
            TraceEventKind::Backtrack => "backtrack",
            TraceEventKind::Ltm => "ltm",
            TraceEventKind::Conj => "conj",
            TraceEventKind::Goal => "goal",
            TraceEventKind::Cut => "cut",
        }
    }
}

impl fmt::Display for TraceEventKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Sentinel value for [`FlatCstNode::alias_id`] indicating no named capture alias.
pub const FLAT_ALIAS_NONE: u32 = u32::MAX;

/// Compact 32-byte `Copy` CST node stored in a contiguous [`FlatCst`] arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FlatCstNode {
    pub rule_id: u32,
    pub alias_id: u32,
    pub start: u32,
    pub end: u32,
    pub first_child: u32,
    pub child_count: u32,
    pub first_cap: u32,
    pub cap_count: u32,
}

const _: () = assert!(core::mem::size_of::<FlatCstNode>() == 32);

/// Compact 12-byte `Copy` named capture entry stored in [`FlatCst::caps`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FlatCap {
    pub name_id: u32,
    pub start: u32,
    pub end: u32,
}

const _: () = assert!(core::mem::size_of::<FlatCap>() == 12);

/// Flat, arena-allocated concrete syntax tree where every node's children occupy
/// contiguous `nodes[first_child .. first_child + child_count]` and every node's
/// named captures occupy contiguous `caps[first_cap .. first_cap + cap_count]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatCst {
    pub nodes: Vec<FlatCstNode>,
    pub caps: Vec<FlatCap>,
    pub root: u32,
}

impl FlatCst {
    /// Returns the root [`FlatCstNode`], if present.
    #[inline]
    pub fn root_node(&self) -> Option<&FlatCstNode> {
        self.nodes.get(self.root as usize)
    }

    /// Returns the contiguous child slice of `node`.
    #[inline]
    pub fn children(&self, node: &FlatCstNode) -> &[FlatCstNode] {
        let start = node.first_child as usize;
        let end = start.saturating_add(node.child_count as usize);
        self.nodes.get(start..end).unwrap_or(&[])
    }

    /// Returns the contiguous named-capture slice of `node`.
    #[inline]
    pub fn caps(&self, node: &FlatCstNode) -> &[FlatCap] {
        let start = node.first_cap as usize;
        let end = start.saturating_add(node.cap_count as usize);
        self.caps.get(start..end).unwrap_or(&[])
    }

    /// Iteratively converts this compact [`FlatCst`] arena into a heap-backed
    /// [`SpanNode`] tree while validating strict tree reachability, bounds, and
    /// `max_alloc_bytes` before allocating output nodes.
    pub(super) fn to_span_node(
        &self,
        module: &super::vm::BytecodeModule,
        max_alloc_bytes: usize,
    ) -> Result<SpanNode, RegexRuntimeError> {
        Ok(self.to_span_node_with_cost(module, max_alloc_bytes)?.0)
    }

    /// Same as [`FlatCst::to_span_node`], also returning the exact Pass 1
    /// retained [`SpanNode`] heap estimate in bytes (including the root node
    /// and excluding temporary `visited` tracking bytes).
    pub(crate) fn to_span_node_with_cost(
        &self,
        module: &super::vm::BytecodeModule,
        max_alloc_bytes: usize,
    ) -> Result<(SpanNode, usize), RegexRuntimeError> {
        let root_idx = self.root as usize;
        if root_idx >= self.nodes.len() {
            return Err(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes));
        }

        let charge = |est: &mut usize, add: usize| -> Result<(), RegexRuntimeError> {
            let next = est
                .checked_add(add)
                .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
            if next > max_alloc_bytes {
                return Err(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes));
            }
            *est = next;
            Ok(())
        };

        // Pre-charge the `visited` tracking table and root `SpanNode` before
        // allocating so malformed arenas fail closed within `max_alloc_bytes`.
        let mut total_est = 0usize;
        let visited_bytes = self
            .nodes
            .len()
            .checked_mul(core::mem::size_of::<bool>())
            .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
        charge(&mut total_est, visited_bytes)?;

        let per_child = core::mem::size_of::<SpanNode>()
            .checked_add(32)
            .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
        charge(&mut total_est, per_child)?;

        let mut visited = vec![false; self.nodes.len()];
        visited[root_idx] = true;
        let mut work = vec![root_idx];

        // Pass 1: validate strict tree reachability (no cycles or shared DAG
        // edges), bounds-check every reachable `rule_id`, `alias_id`,
        // `cap.name_id`, child range, and capture range, and meter total output
        // allocation against `max_alloc_bytes`.
        while let Some(node_idx) = work.pop() {
            let node = self.nodes[node_idx];
            let rule_meta = module
                .get_rule(RuleId(node.rule_id))
                .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
            let rule_len = module
                .get_str(rule_meta.name_id)
                .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?
                .len();
            let alias_len = if node.alias_id == FLAT_ALIAS_NONE {
                0
            } else {
                module
                    .get_str(node.alias_id)
                    .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?
                    .len()
            };
            charge(&mut total_est, rule_len)?;
            charge(&mut total_est, alias_len)?;

            let cap_start = node.first_cap as usize;
            let cap_end = cap_start
                .checked_add(node.cap_count as usize)
                .filter(|&end| end <= self.caps.len())
                .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
            for cap in &self.caps[cap_start..cap_end] {
                let klen = module
                    .get_str(cap.name_id)
                    .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?
                    .len();
                let cap_est = klen
                    .checked_mul(2)
                    .and_then(|n| n.checked_add(96))
                    .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
                charge(&mut total_est, cap_est)?;
            }

            let child_start = node.first_child as usize;
            let child_end = child_start
                .checked_add(node.child_count as usize)
                .filter(|&end| end <= self.nodes.len())
                .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
            for (offset, seen) in visited[child_start..child_end].iter_mut().enumerate() {
                if *seen {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes));
                }
                *seen = true;
                charge(&mut total_est, per_child)?;
                work.push(child_start + offset);
            }
        }
        let retained_bytes = total_est.saturating_sub(visited_bytes);
        drop(work);
        drop(visited);

        struct BuildFrame {
            node_idx: usize,
            next_child: usize,
            end_child: usize,
            children: Vec<SpanNode>,
        }

        let root = self.nodes[root_idx];
        let first_c = root.first_child as usize;
        let end_c = first_c
            .checked_add(root.child_count as usize)
            .filter(|&end| end <= self.nodes.len())
            .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
        let mut stack = vec![BuildFrame {
            node_idx: root_idx,
            next_child: first_c,
            end_child: end_c,
            children: Vec::with_capacity(end_c - first_c),
        }];
        while let Some(top) = stack.last_mut() {
            if top.next_child < top.end_child {
                let child_idx = top.next_child;
                top.next_child += 1;
                let cnode = self.nodes[child_idx];
                let cf = cnode.first_child as usize;
                let ce = cf
                    .checked_add(cnode.child_count as usize)
                    .filter(|&end| end <= self.nodes.len())
                    .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
                stack.push(BuildFrame {
                    node_idx: child_idx,
                    next_child: cf,
                    end_child: ce,
                    children: Vec::with_capacity(ce - cf),
                });
                continue;
            }
            let frame = stack.pop().unwrap();
            let n = self.nodes[frame.node_idx];
            let rule_meta = module
                .get_rule(RuleId(n.rule_id))
                .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
            let rule = module
                .get_str(rule_meta.name_id)
                .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?
                .to_string();
            let alias = if n.alias_id == FLAT_ALIAS_NONE {
                None
            } else {
                Some(
                    module
                        .get_str(n.alias_id)
                        .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?
                        .to_string(),
                )
            };
            let cap_start = n.first_cap as usize;
            let cap_end = cap_start
                .checked_add(n.cap_count as usize)
                .filter(|&end| end <= self.caps.len())
                .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?;
            let mut captures = BTreeMap::new();
            let mut captures_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
            for cap in &self.caps[cap_start..cap_end] {
                let k = module
                    .get_str(cap.name_id)
                    .ok_or(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes))?
                    .to_string();
                let span = (cap.start as usize, cap.end as usize);
                captures_all.entry(k.clone()).or_default().push(span);
                captures.insert(k, span);
            }
            let built = SpanNode {
                rule,
                alias,
                start: n.start as usize,
                end: n.end as usize,
                captures,
                captures_all,
                children: frame.children,
            };
            if let Some(parent) = stack.last_mut() {
                parent.children.push(built);
            } else {
                return Ok((built, retained_bytes));
            }
        }
        unreachable!("FlatCst::to_span_node_with_cost stack starts with root")
    }
}

/// Dispatch site category inspected by [`CompiledGrammar::inspect`](super::CompiledGrammar::inspect)
/// and [`DfaTelemetry`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DfaSiteInspectKind {
    ProtoDispatch,
    AltLongest,
}

impl DfaSiteInspectKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            DfaSiteInspectKind::ProtoDispatch => "proto",
            DfaSiteInspectKind::AltLongest => "alt-longest",
        }
    }
}

impl fmt::Display for DfaSiteInspectKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Structured reason explaining why an LTM-DFA table was not compiled or enabled
/// for a particular `ProtoDispatch` or `AltLongest` dispatch site.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DfaRejectReason {
    BranchCountOutOfRange { count: usize },
    HasCut,
    ParameterizedCandidate { rule: String },
    UnsupportedNode { kind: &'static str },
    AmbiguousNonTail { detail: &'static str },
    NfaStateLimit { limit: usize },
    DfaStateLimit { limit: usize },
    DfaByteBudget { needed: usize, limit: usize },
    WorkStepLimit { limit: usize },
    QuantUnrollLimit { limit: usize },
    InlineDepthOrCycle,
    FirstSetUnavailable,
    Disabled,
}

impl fmt::Display for DfaRejectReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DfaRejectReason::BranchCountOutOfRange { count } => {
                write!(f, "branch count {} out of LTM-DFA range", count)
            }
            DfaRejectReason::HasCut => write!(f, "alternation contains a cut barrier"),
            DfaRejectReason::ParameterizedCandidate { rule } => {
                write!(f, "proto candidate `{}` takes runtime parameters", rule)
            }
            DfaRejectReason::UnsupportedNode { kind } => {
                write!(f, "unsupported construct in DFA prefix ({})", kind)
            }
            DfaRejectReason::AmbiguousNonTail { detail } => {
                write!(f, "ambiguous non-tail prefix ({})", detail)
            }
            DfaRejectReason::NfaStateLimit { limit } => {
                write!(f, "exceeded NFA state limit ({})", limit)
            }
            DfaRejectReason::DfaStateLimit { limit } => {
                write!(f, "exceeded DFA state limit ({})", limit)
            }
            DfaRejectReason::DfaByteBudget { needed, limit } => {
                write!(f, "exceeded DFA byte budget (needed {}, limit {})", needed, limit)
            }
            DfaRejectReason::WorkStepLimit { limit } => {
                write!(f, "exceeded per-site DFA compilation work limit ({})", limit)
            }
            DfaRejectReason::QuantUnrollLimit { limit } => {
                write!(f, "quantifier bound exceeds DFA unroll limit ({})", limit)
            }
            DfaRejectReason::InlineDepthOrCycle => {
                write!(f, "subrule inline depth exceeded or cycle encountered")
            }
            DfaRejectReason::FirstSetUnavailable => {
                write!(f, "FirstSet analysis disabled for grammar")
            }
            DfaRejectReason::Disabled => write!(f, "LTM-DFA disabled on compiled grammar"),
        }
    }
}

/// Per-branch metadata reported inside [`DfaTableInspection`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DfaBranchInspection {
    pub branch_idx: u16,
    pub flags: u8,
    pub pure_flat: bool,
    pub pure_cst: bool,
    pub infallible: bool,
    pub single_rule_span: bool,
    pub emit_rule: Option<String>,
    pub guard_mask: u16,
}

/// Compiled LTM-DFA table metrics reported inside [`DfaSiteInspection`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DfaTableInspection {
    pub dfa_id: u32,
    pub state_count: usize,
    pub num_classes: u16,
    pub heap_bytes: usize,
    pub all_ascii_mode: bool,
    pub max_call_depth: u8,
    pub uses_sub_vm: bool,
    pub branches: Vec<DfaBranchInspection>,
}

/// Inspection record for a single `ProtoDispatch` or `AltLongest` site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DfaSiteInspection {
    pub owner_rule: String,
    pub site_kind: DfaSiteInspectKind,
    pub site_pc: u32,
    pub branch_count: usize,
    pub table: Option<DfaTableInspection>,
    pub reject_reason: Option<DfaRejectReason>,
}

/// Inspection record for a single compiled grammar rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleInspection {
    pub id: RuleId,
    pub name: String,
    pub entry_pc: u32,
    pub op_count: usize,
    pub flags: super::ast::RegexFlags,
    pub sym_literal: Option<String>,
    pub params: Vec<String>,
    pub first_set: super::compiled::FirstSet,
    pub proto_candidates: Vec<(RuleId, String)>,
}

/// Full structural and LTM-DFA inspection snapshot returned by
/// [`CompiledGrammar::inspect`](super::CompiledGrammar::inspect).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrammarInspection {
    pub rules: Vec<RuleInspection>,
    pub dfa_sites: Vec<DfaSiteInspection>,
    pub dfa_heap_bytes: usize,
    pub bytecode_ops: usize,
}

/// Maximum number of fallback samples retained in [`DfaTelemetry::fallback_samples`].
pub const MAX_DFA_TELEMETRY_SAMPLES: usize = 256;

/// Runtime reason why a dispatch site fell back from an LTM-DFA to the bytecode VM prober.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DfaFallbackReason {
    RuleDepthLimit,
    SubVmDepthLimit,
    SliceNotAtEof,
    DfaFallbackTransition,
    CombiningMarkAfterDead,
    WordGuardNonAscii,
    GuardMismatch,
    DfaDisabled,
    TraceMode,
    NoDfaForSite,
}

impl DfaFallbackReason {
    pub const fn as_str(self) -> &'static str {
        match self {
            DfaFallbackReason::RuleDepthLimit => "rule-depth-limit",
            DfaFallbackReason::SubVmDepthLimit => "sub-vm-depth-limit",
            DfaFallbackReason::SliceNotAtEof => "slice-not-at-eof",
            DfaFallbackReason::DfaFallbackTransition => "dfa-fallback-transition",
            DfaFallbackReason::CombiningMarkAfterDead => "combining-mark-after-dead",
            DfaFallbackReason::WordGuardNonAscii => "word-guard-non-ascii",
            DfaFallbackReason::GuardMismatch => "guard-mismatch",
            DfaFallbackReason::DfaDisabled => "dfa-disabled",
            DfaFallbackReason::TraceMode => "trace-mode",
            DfaFallbackReason::NoDfaForSite => "no-dfa-for-site",
        }
    }
}

impl fmt::Display for DfaFallbackReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Bounded diagnostic sample recording a single runtime LTM-DFA fallback event.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DfaFallbackSample {
    pub rule: String,
    pub site_kind: DfaSiteInspectKind,
    pub offset: usize,
    pub reason: DfaFallbackReason,
}

/// Opt-in runtime LTM-DFA dispatch and fallback counters returned by
/// [`CompiledGrammar::parse_spans_with_telemetry`](super::CompiledGrammar::parse_spans_with_telemetry).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DfaTelemetry {
    pub dfa_attempts: usize,
    pub dfa_fast_single: usize,
    pub dfa_fast_pure: usize,
    pub dfa_ranked_multi: usize,
    pub dfa_no_match: usize,
    pub vm_fallbacks: usize,
    pub fallback_by_reason: BTreeMap<&'static str, usize>,
    pub fallback_samples: Vec<DfaFallbackSample>,
}

impl DfaTelemetry {
    pub(super) fn record_fallback(
        &mut self,
        rule: &str,
        site_kind: DfaSiteInspectKind,
        offset: usize,
        reason: DfaFallbackReason,
    ) {
        self.vm_fallbacks = self.vm_fallbacks.saturating_add(1);
        *self.fallback_by_reason.entry(reason.as_str()).or_insert(0) += 1;
        if self.fallback_samples.len() < MAX_DFA_TELEMETRY_SAMPLES {
            self.fallback_samples.push(DfaFallbackSample {
                rule: rule.to_string(),
                site_kind,
                offset,
                reason,
            });
        }
    }
}

/// Single trace event recorded by `grammar-trace` (backing `@jnthn`-style TUI
/// step-through debugging in `kk debug-grammar`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEvent {
    pub kind: TraceEventKind,
    pub rule: String,
    pub depth: usize,
    pub offset: usize,
    pub end: usize,
    pub detail: String,
    pub captures: BTreeMap<String, String>,
    pub steps_used: usize,
    pub alloc_bytes: usize,
}

/// Runtime failure while executing a regex or grammar.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegexRuntimeError {
    StepBudgetExceeded,
    OutputLimitExceeded(usize),
    MaxDepthExceeded,
    InputTooLarge(usize),
    MissingRule(String),
    LeftRecursion(Vec<String>),
    /// Value supplied to [`CompiledGrammar::from_data`](super::CompiledGrammar::from_data)
    /// was not a grammar Record of `Regex` rules.
    InvalidGrammar(String),
}

impl core::error::Error for RegexRuntimeError {}

impl fmt::Display for RegexRuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RegexRuntimeError::StepBudgetExceeded => {
                write!(f, "Regex matching exceeded execution step budget")
            }
            RegexRuntimeError::OutputLimitExceeded(limit) => {
                write!(
                    f,
                    "Regex output exceeded maximum memory limit ({} bytes)",
                    limit
                )
            }
            RegexRuntimeError::MaxDepthExceeded => {
                write!(f, "Grammar recursion exceeded maximum rule call depth")
            }
            RegexRuntimeError::InputTooLarge(limit) => {
                write!(
                    f,
                    "Grammar input exceeded maximum byte limit ({} bytes)",
                    limit
                )
            }
            RegexRuntimeError::MissingRule(r) => {
                write!(f, "Grammar has no rule named `{}`", r)
            }
            RegexRuntimeError::LeftRecursion(cycle) => write!(
                f,
                "Left-recursive grammar cycle detected: {}",
                cycle.join(" -> ")
            ),
            RegexRuntimeError::InvalidGrammar(msg) => write!(f, "Invalid grammar value: {}", msg),
        }
    }
}


/// Computes 1-based `(line, col)` (counting UTF-8 scalars) at byte `offset` in `input`.
pub fn line_col_at(input: &str, offset: usize) -> (usize, usize) {
    let mut clamped = offset.min(input.len());
    while clamped > 0 && !input.is_char_boundary(clamped) {
        clamped -= 1;
    }
    let mut line = 1usize;
    let mut col = 1usize;
    for ch in input[..clamped].chars() {
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

#[inline]
pub(super) fn is_invisible_or_bidi(ch: char) -> bool {
    ch.is_control()
        || matches!(
            ch,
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

/// Formats a concise preview of what appears at byte `offset` in `input`,
/// escaping control, invisible, and Unicode BiDi override characters.
pub fn format_found_at(input: &str, offset: usize) -> String {
    if offset >= input.len() {
        return "end of input".to_string();
    }
    let mut safe_offset = offset;
    while safe_offset > 0 && !input.is_char_boundary(safe_offset) {
        safe_offset -= 1;
    }
    let rest = &input[safe_offset..];
    let Some(first) = rest.chars().next() else {
        return "end of input".to_string();
    };
    match first {
        '\r' => "'\\r' (U+000D)".to_string(),
        '\n' => "'\\n'".to_string(),
        '\0' => "'\\0' (U+0000)".to_string(),
        '\u{00A0}' => "NBSP (U+00A0)".to_string(),
        '\u{200B}' => "ZWSP (U+200B)".to_string(),
        '\u{2028}' => "LS (U+2028)".to_string(),
        '\u{2029}' => "PS (U+2029)".to_string(),
        '\u{FEFF}' => "BOM (U+FEFF)".to_string(),
        c if matches!(
            c,
            '\u{061C}' | '\u{200E}' | '\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}'
        ) =>
        {
            format!("BiDi override (U+{:04X})", c as u32)
        }
        c if c.is_control() => format!("control char (U+{:04X})", c as u32),
        _ => {
            let mut snippet = String::new();
            for ch in rest.chars().take(16) {
                if is_invisible_or_bidi(ch) {
                    break;
                }
                snippet.push(ch);
            }
            format!("'{}'", snippet)
        }
    }
}

pub(super) fn runtime_err_to_parse_error(
    err: &RegexRuntimeError,
    start_rule: &str,
    input: &str,
    offset: usize,
) -> ParseError {
    let (line, col) = line_col_at(input, offset);
    let kind = match err {
        RegexRuntimeError::StepBudgetExceeded => ParseErrorKind::StepBudget,
        RegexRuntimeError::OutputLimitExceeded(_) => ParseErrorKind::OutputLimit,
        RegexRuntimeError::MaxDepthExceeded => ParseErrorKind::MaxDepth,
        RegexRuntimeError::InputTooLarge(_) => ParseErrorKind::InputTooLarge,
        RegexRuntimeError::MissingRule(_) => ParseErrorKind::MissingRule,
        RegexRuntimeError::LeftRecursion(_) => ParseErrorKind::LeftRecursion,
        RegexRuntimeError::InvalidGrammar(_) => ParseErrorKind::ParseError,
    };
    let rule = match err {
        RegexRuntimeError::MissingRule(r) => r.clone(),
        _ => start_rule.to_string(),
    };
    ParseError {
        kind,
        offset,
        line,
        col,
        rule,
        expected: Vec::new(),
        found: format_found_at(input, offset),
        committed: false,
        message: err.to_string(),
    }
}
