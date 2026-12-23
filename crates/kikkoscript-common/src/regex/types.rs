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
            max_bytes: 16 * 1024 * 1024,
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


pub(super) fn line_col_at(input: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(input.len());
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

pub(super) fn format_found_at(input: &str, offset: usize) -> String {
    if offset >= input.len() {
        return "end of input".to_string();
    }
    let rest = &input[offset..];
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
