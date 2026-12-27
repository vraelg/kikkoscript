use alloc::{
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};
use core::{
    fmt::{self, Debug, Display, Formatter},
    ops::Add,
};

use crate::source::Source;

/// Maximum macro provenance chain depth reported by [`Span::macro_trace`].
const MAX_MACRO_TRACE_DEPTH: usize = 32;

/// Records a single macro invocation frame that produced a synthesized or
/// transformed [`Span`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MacroOrigin {
    pub macro_name: String,
    pub call_site: Span,
}

/// Collision-free typed span identity key distinguishing spans across separate
/// [`Source`] buffers (e.g. `<prelude>` vs user code) and distinct macro-expanded
/// syntax nodes that share a call-site source span.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SpanKey(usize, usize, usize, u32);

/// A `Span` refers to a section of a source,
/// much like a `&str`, but with a reference to a `Source`
/// rather than a `String`. A `Span` is  meant to be paired
/// with other datastructures, to be used during error
/// reporting.
#[derive(Clone)]
pub struct Span {
    source: Arc<Source>,
    offset: usize,
    length: usize,
    macro_origin: Option<Arc<MacroOrigin>>,
    /// Deterministic per-expansion node discriminator (`0` for direct source tokens)
    /// preventing `SpanKey` collisions when a macro synthesizes multiple nodes
    /// (e.g. multiple trait-method calls or float literals) with the same call-site span.
    synthetic_id: u32,
}

impl PartialEq for Span {
    fn eq(&self, other: &Self) -> bool {
        self.offset == other.offset
            && self.length == other.length
            && (Arc::ptr_eq(&self.source, &other.source) || self.source == other.source)
    }
}

impl Eq for Span {}

impl Span {
    /// Create a new `Span` from an offset with a length.
    /// All `Span`s have access to the `Source` from whence
    /// they came, So they can't be misinterpreted or
    /// miscombined.
    pub fn new(source: &Arc<Source>, offset: usize, length: usize) -> Span {
        Span {
            source: Arc::clone(source),
            offset,
            length,
            macro_origin: None,
            synthetic_id: 0,
        }
    }

    /// A `Span` that points at a specific point in the
    /// source. Has a length of `0`.
    pub fn point(source: &Arc<Source>, offset: usize) -> Span {
        Span {
            source: Arc::clone(source),
            offset,
            length: 0,
            macro_origin: None,
            synthetic_id: 0,
        }
    }

    /// Returns the starting byte offset of this `Span` within its [`Source`].
    pub fn start(&self) -> usize {
        self.offset
    }

    /// Returns a reference to the originating [`Source`].
    pub fn source(&self) -> &Arc<Source> {
        &self.source
    }

    /// Return the index of the end of the `Span`.
    pub fn end(&self) -> usize {
        self.offset + self.length
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.length
    }

    /// Returns `true` when this span has zero byte length.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.length == 0
    }

    /// Attaches a shared [`MacroOrigin`] provenance frame to a copy of this
    /// `Span`, avoiding duplicate chain links when an inner macro expands
    /// within an outer macro's call site while preserving nested inner-first
    /// provenance chains.
    pub fn with_shared_macro_origin(&self, origin: &Arc<MacroOrigin>) -> Span {
        let next_origin = match &self.macro_origin {
            None => Some(Arc::clone(origin)),
            Some(existing) => {
                if chain_contains_arc(origin, existing) {
                    Some(Arc::clone(origin))
                } else {
                    Some(append_outer_origin(existing, origin, 0))
                }
            }
        };
        Span {
            source: Arc::clone(&self.source),
            offset: self.offset,
            length: self.length,
            macro_origin: next_origin,
            synthetic_id: self.synthetic_id,
        }
    }

    /// Returns a copy of this `Span` tagged with a deterministic macro-node
    /// discriminator so distinct synthesized nodes never collide in `SpanKey` maps.
    #[inline]
    pub fn with_synthetic_id(&self, synthetic_id: u32) -> Span {
        Span {
            source: Arc::clone(&self.source),
            offset: self.offset,
            length: self.length,
            macro_origin: self.macro_origin.clone(),
            synthetic_id,
        }
    }

    /// Returns the innermost macro expansion frame that produced this `Span`,
    /// if any.
    pub fn macro_origin(&self) -> Option<&MacroOrigin> {
        self.macro_origin.as_deref()
    }

    /// Returns the chain of macro expansion frames `(macro_name, call_site)`
    /// from innermost expansion to outermost, capped at [`MAX_MACRO_TRACE_DEPTH`].
    pub fn macro_trace(&self) -> Vec<(String, Span)> {
        let mut trace = Vec::new();
        let mut cur = self.macro_origin.as_deref();
        while let Some(origin) = cur {
            if trace.len() >= MAX_MACRO_TRACE_DEPTH {
                break;
            }
            trace.push((origin.macro_name.clone(), origin.call_site.clone()));
            cur = origin.call_site.macro_origin.as_deref();
        }
        trace
    }

    /// Returns a collision-free typed identity key distinguishing spans across
    /// separate sources (e.g. `<prelude>` vs user code).
    #[inline]
    pub fn key(&self) -> SpanKey {
        SpanKey(
            Arc::as_ptr(&self.source) as usize,
            self.offset,
            self.length,
            self.synthetic_id,
        )
    }

    /// Returns `true` if both spans originate from the same [`Source`].
    #[inline]
    pub fn same_source(&self, other: &Span) -> bool {
        Arc::ptr_eq(&self.source, &other.source) || self.source == other.source
    }

    /// Fallibly combines two `Span`s originating from the same [`Source`],
    /// returning `None` if their sources differ.
    pub fn try_combine(a: &Span, b: &Span) -> Option<Span> {
        if !a.same_source(b) {
            return None;
        }

        let offset = a.offset.min(b.offset);
        let end = a.end().max(b.end());
        let length = end - offset;
        let macro_origin = match (&a.macro_origin, &b.macro_origin) {
            (Some(ao), Some(bo)) => {
                if chain_depth(bo) > chain_depth(ao) {
                    Some(Arc::clone(bo))
                } else {
                    Some(Arc::clone(ao))
                }
            }
            (Some(ao), None) => Some(Arc::clone(ao)),
            (None, Some(bo)) => Some(Arc::clone(bo)),
            (None, None) => None,
        };

        let synthetic_id = if a.synthetic_id == 0 && b.synthetic_id == 0 {
            0
        } else {
            let mixed = a
                .synthetic_id
                .wrapping_mul(0x9E37_79B1)
                ^ b.synthetic_id.wrapping_add(1);
            if mixed == 0 { 1 } else { mixed }
        };

        Some(Span {
            source: Arc::clone(&a.source),
            offset,
            length,
            macro_origin,
            synthetic_id,
        })
    }

    /// Creates a new `Span` which spans the space of the
    /// previous two. ```plain
    /// hello this is cool
    /// ^^^^^              | Span a
    ///            ^^      | Span b
    /// ^^^^^^^^^^^^^      | combined
    /// ```
    pub fn combine(a: &Span, b: &Span) -> Span {
        Self::try_combine(a, b)
            .expect("Can't combine two Spans with separate sources")
    }

    /// Combines a set of `Span`s (fold over [`Span::combine`]), returning
    /// `None` if `spans` is empty.
    pub fn join(mut spans: Vec<Span>) -> Option<Span> {
        let mut combined = spans.pop()?;

        while let Some(span) = spans.pop() {
            combined = Span::combine(&combined, &span)
        }

        Some(combined)
    }

    /// Returns the borrowed source slice covered by this `Span`, or `None` if
    /// its offsets are out of bounds or not on UTF-8 character boundaries.
    #[inline]
    pub fn as_str(&self) -> Option<&str> {
        self.source.contents.get(self.offset..self.end())
    }

    /// Returns the contents of a `Span` as an owned `String` (empty string if
    /// the span offsets are invalid).
    pub fn contents(&self) -> String {
        self.as_str().unwrap_or("").to_string()
    }

    pub fn lines(&self) -> Vec<String> {
        let full_source = &self.source.as_ref().contents;
        let lines: Vec<_> = full_source.split('\n').collect();
        let start_line = self.line(self.offset);
        let end_line = self.line(self.end());
        lines[start_line..=end_line]
            .iter()
            .map(|s| s.to_string())
            .collect()
    }

    pub fn path(&self) -> String {
        self.source.path_display()
    }

    fn clamp_index(&self, index: usize) -> usize {
        let mut idx = index.min(self.source.contents.len());
        while idx > 0 && !self.source.contents.is_char_boundary(idx) {
            idx -= 1;
        }
        idx
    }

    pub fn line(&self, index: usize) -> usize {
        let idx = self.clamp_index(index);
        let lines = self.source.contents[..idx].split('\n').count();
        lines.saturating_sub(1)
    }

    pub fn col(&self, index: usize) -> usize {
        let idx = self.clamp_index(index);
        self.source.contents[..idx]
            .split('\n')
            .next_back()
            .unwrap_or("")
            .chars()
            .count()
    }

    pub fn format(&self) -> FormattedSpan {
        FormattedSpan {
            path: self.path(),
            start: self.line(self.offset),
            lines: self.lines(),
            start_col: self.col(self.offset),
            end_col: self.col(self.end()),
        }
    }
}

impl Debug for Span {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Span")
            .field("contents", &self.as_str().unwrap_or("<invalid span>"))
            .field("start", &self.offset)
            .field("end", &self.end())
            .finish()
    }
}

fn chain_depth(origin: &Arc<MacroOrigin>) -> usize {
    let mut depth = 0usize;
    let mut cur = Some(origin);
    while let Some(o) = cur {
        depth += 1;
        if depth >= MAX_MACRO_TRACE_DEPTH {
            break;
        }
        cur = o.call_site.macro_origin.as_ref();
    }
    depth
}

fn chain_contains_arc(head: &Arc<MacroOrigin>, needle: &Arc<MacroOrigin>) -> bool {
    let mut depth = 0usize;
    let mut cur = Some(head);
    while let Some(o) = cur {
        if Arc::ptr_eq(o, needle) {
            return true;
        }
        depth += 1;
        if depth >= MAX_MACRO_TRACE_DEPTH {
            break;
        }
        cur = o.call_site.macro_origin.as_ref();
    }
    false
}

fn append_outer_origin(
    inner: &Arc<MacroOrigin>,
    outer: &Arc<MacroOrigin>,
    depth: usize,
) -> Arc<MacroOrigin> {
    if depth + 1 >= MAX_MACRO_TRACE_DEPTH {
        return Arc::clone(inner);
    }
    let next_call_site = match &inner.call_site.macro_origin {
        None => Span {
            source: Arc::clone(&inner.call_site.source),
            offset: inner.call_site.offset,
            length: inner.call_site.length,
            macro_origin: Some(Arc::clone(outer)),
            synthetic_id: inner.call_site.synthetic_id,
        },
        Some(next) => {
            if chain_contains_arc(outer, next) {
                Span {
                    source: Arc::clone(&inner.call_site.source),
                    offset: inner.call_site.offset,
                    length: inner.call_site.length,
                    macro_origin: Some(Arc::clone(outer)),
                    synthetic_id: inner.call_site.synthetic_id,
                }
            } else {
                let appended = append_outer_origin(next, outer, depth + 1);
                Span {
                    source: Arc::clone(&inner.call_site.source),
                    offset: inner.call_site.offset,
                    length: inner.call_site.length,
                    macro_origin: Some(appended),
                    synthetic_id: inner.call_site.synthetic_id,
                }
            }
        }
    };
    Arc::new(MacroOrigin {
        macro_name: inner.macro_name.clone(),
        call_site: next_call_site,
    })
}

impl Display for Span {
    /// Given a `Span`, `fmt` will print out where the
    /// `Span` occurs in its source. Single-line
    /// `Span`s:
    /// ```ignore
    /// 12 | x = blatant { error }
    ///    |     ^^^^^^^^^^^^^^^^^
    /// ```
    /// Multi-line `Span`s:
    /// ```ignore
    /// 12 > x -> {
    /// 13 >    y = x + 1
    /// 14 >    another { error }
    /// 15 > }
    /// ```
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.format())
    }
}

/// Represents a formatted span, ready to be displayed.
/// Contains information about where the span is from,
/// and where in the text it starts and ends
/// relative to the lines in the source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormattedSpan {
    pub path: String,
    pub start: usize,
    pub lines: Vec<String>,
    pub start_col: usize,
    pub end_col: usize,
}

impl FormattedSpan {
    pub fn is_multiline(&self) -> bool {
        self.lines.len() != 1
    }

    /// 1-indexed ending line number of this formatted span.
    pub fn end(&self) -> usize {
        self.start.saturating_add(self.lines.len().max(1))
    }

    pub fn gutter_padding(&self) -> usize {
        self.end().max(self.start.add(1)).to_string().len()
    }

    /// If a single line span, returns the number of carets
    /// between cols.
    pub fn carrots(&self) -> Option<usize> {
        if self.lines.len() == 1 {
            Some(self.end_col.saturating_sub(self.start_col))
        } else {
            None
        }
    }
}

impl Display for FormattedSpan {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "In {}:{}:{}",
            self.path,
            self.start + 1,
            self.start_col + 1
        )?;
        writeln!(f, "{} |", " ".repeat(self.gutter_padding()))?;

        if !self.is_multiline() {
            let line_no = (self.start + 1).to_string();
            let padding = " ".repeat(self.gutter_padding().saturating_sub(line_no.len()));
            writeln!(f, "{}{} | {}", padding, line_no, self.lines[0])?;
            writeln!(
                f,
                "{} | {}{}",
                " ".repeat(self.gutter_padding()),
                " ".repeat(self.start_col),
                "^".repeat(self.carrots().unwrap_or(1).max(1)),
            )?;
        } else {
            let width = self.gutter_padding();
            for (index, line) in self.lines.iter().enumerate() {
                let line_no = (self.start + index + 1).to_string();
                let padding = " ".repeat(width.saturating_sub(line_no.len()));
                writeln!(f, "{}{} > {}", line_no, padding, line)?;
            }
        }

        Ok(())
    }
}

/// A wrapper for spanning types.
/// For example, a token, such as
/// ```
/// pub enum Token {
///     Number(f64),
///     Open,
///     Close,
/// }
/// ```
/// or the like, can be spanned to indicate where it was
/// parsed from (a `Spanned<Token>`).
#[derive(Clone, Eq, PartialEq)]
pub struct Spanned<T> {
    pub item: T,
    pub span: Span,
}

impl<T> Spanned<T> {
    /// Takes a generic item, and wraps in in a `Span` to
    /// make it `Spanned`.
    pub fn new(item: T, span: Span) -> Spanned<T> {
        Spanned { item, span }
    }

    /// Joins a slice of spanned items into a single span in one zero-allocation
    /// pass matching [`Span::join`] bit-for-bit.
    pub fn build(spanneds: &[Spanned<T>]) -> Option<Span> {
        let (last, rest) = spanneds.split_last()?;
        let first = &last.span;
        let mut offset = first.offset;
        let mut end = first.end();
        let mut best_origin = first.macro_origin.as_ref();
        let mut best_depth: Option<usize> = None;
        let mut synthetic_id = first.synthetic_id;

        for item in rest.iter().rev() {
            let b = &item.span;
            assert!(
                first.same_source(b),
                "Can't combine two Spans with separate sources"
            );
            offset = offset.min(b.offset);
            end = end.max(b.end());

            if let Some(bo) = &b.macro_origin {
                match best_origin {
                    None => {
                        best_origin = Some(bo);
                        best_depth = None;
                    }
                    Some(ao) => {
                        let ao_depth = *best_depth.get_or_insert_with(|| chain_depth(ao));
                        let bo_depth = chain_depth(bo);
                        if bo_depth > ao_depth {
                            best_origin = Some(bo);
                            best_depth = Some(bo_depth);
                        }
                    }
                }
            }

            if synthetic_id != 0 || b.synthetic_id != 0 {
                let mixed = synthetic_id
                    .wrapping_mul(0x9E37_79B1)
                    ^ b.synthetic_id.wrapping_add(1);
                synthetic_id = if mixed == 0 { 1 } else { mixed };
            }
        }

        Some(Span {
            source: Arc::clone(&first.source),
            offset,
            length: end - offset,
            macro_origin: best_origin.map(Arc::clone),
            synthetic_id,
        })
    }

    pub fn map<B>(self, f: fn(T) -> B) -> Spanned<B> {
        Spanned::new(f(self.item), self.span)
    }
}

impl<T: Debug> Debug for Spanned<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.item, f)?;
        write!(
            f,
            " @ {}:{}",
            self.span.line(self.span.offset) + 1,
            self.span.col(self.span.offset) + 1,
        )
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use alloc::{format, vec};

    #[test]
    fn combination() {
        let source = Source::source("heck, that's awesome");
        let a = Span::new(&source, 0, 5);
        let b = Span::new(&source, 11, 2);

        assert_eq!(Span::combine(&a, &b), Span::new(&source, 0, 13));
    }

    #[test]
    fn span_and_contents() {
        let source = Source::source("hello, this is some text!");
        let spans = vec![
            Span::new(&source, 0, 8),
            Span::new(&source, 7, 5),
            Span::new(&source, 12, 4),
        ];
        let result = Span::new(&source, 0, 16);

        assert_eq!(Span::join(spans).unwrap().contents(), result.contents());
    }

    #[test]
    fn empty() {
        let source = Source::source("");
        let span = Span::point(&source, 0);
        let formatted = format!("{}", span);
        assert!(!formatted.is_empty());
    }

    #[test]
    fn display_single_and_multiline_spans() {
        let source = Source::source("let x = 1\nlet y = 2");
        let single = Span::new(&source, 4, 5);
        let single_out = format!("{}", single);
        assert!(single_out.contains("1 | let x = 1"));
        assert!(single_out.contains("^^^^^"));

        let multi = Span::new(&source, 4, 15);
        let multi_out = format!("{}", multi);
        assert!(multi_out.contains("1 > let x = 1"));
        assert!(multi_out.contains("2 > let y = 2"));
    }

    fn assert_span_bit_equal(a: &Span, b: &Span) {
        assert!(Arc::ptr_eq(&a.source, &b.source));
        assert_eq!(a.offset, b.offset);
        assert_eq!(a.length, b.length);
        assert_eq!(a.synthetic_id, b.synthetic_id);
        assert_eq!(a.key(), b.key());
        assert_eq!(a.macro_origin, b.macro_origin);
        match (&a.macro_origin, &b.macro_origin) {
            (Some(ao), Some(bo)) => assert!(Arc::ptr_eq(ao, bo)),
            (None, None) => {}
            _ => panic!("macro_origin presence mismatch"),
        }
    }

    #[test]
    fn spanned_build_matches_span_join_bit_for_bit() {
        let source = Source::source("alpha beta gamma delta epsilon");

        // Empty slice.
        let empty: Vec<Spanned<u8>> = vec![];
        assert!(Spanned::build(&empty).is_none());
        assert!(Span::join(vec![]).is_none());

        // Single span (plain and synthetic + macro origin).
        let o1 = Arc::new(MacroOrigin {
            macro_name: "m1".to_string(),
            call_site: Span::new(&source, 0, 5),
        });
        let s_single = Span::new(&source, 6, 4)
            .with_shared_macro_origin(&o1)
            .with_synthetic_id(7);
        let built_single = Spanned::build(&[Spanned::new(0u8, s_single.clone())]).unwrap();
        let joined_single = Span::join(vec![s_single]).unwrap();
        assert_span_bit_equal(&built_single, &joined_single);

        // Multi-span with mixed synthetic_ids (including 0, non-zero, and zero-mix wrap).
        let spans_mixed = vec![
            Span::new(&source, 11, 5),
            Span::new(&source, 0, 5).with_synthetic_id(3),
            Span::new(&source, 17, 5).with_synthetic_id(0),
            Span::new(&source, 6, 4).with_synthetic_id(42),
            Span::new(&source, 23, 7).with_synthetic_id(0),
        ];
        let spanneds_mixed: Vec<_> = spans_mixed
            .iter()
            .cloned()
            .enumerate()
            .map(|(i, sp)| Spanned::new(i, sp))
            .collect();
        let built_mixed = Spanned::build(&spanneds_mixed).unwrap();
        let joined_mixed = Span::join(spans_mixed).unwrap();
        assert_span_bit_equal(&built_mixed, &joined_mixed);

        // Nested MacroOrigin chains covering deeper-left, deeper-right, tie-breaking, and None.
        let o2 = Arc::new(MacroOrigin {
            macro_name: "m2".to_string(),
            call_site: Span::new(&source, 6, 4).with_shared_macro_origin(&o1),
        });
        let o2_tie = Arc::new(MacroOrigin {
            macro_name: "m2_tie".to_string(),
            call_site: Span::new(&source, 11, 5).with_shared_macro_origin(&o1),
        });
        let o3 = Arc::new(MacroOrigin {
            macro_name: "m3".to_string(),
            call_site: Span::new(&source, 17, 5).with_shared_macro_origin(&o2),
        });

        let cases = vec![
            vec![
                Span::new(&source, 0, 5).with_shared_macro_origin(&o3),
                Span::new(&source, 6, 4).with_shared_macro_origin(&o1),
                Span::new(&source, 11, 5),
            ],
            vec![
                Span::new(&source, 0, 5).with_shared_macro_origin(&o2),
                Span::new(&source, 6, 4).with_shared_macro_origin(&o2_tie),
            ],
            vec![
                Span::new(&source, 0, 5),
                Span::new(&source, 6, 4).with_shared_macro_origin(&o1),
                Span::new(&source, 11, 5).with_shared_macro_origin(&o3),
                Span::new(&source, 17, 5).with_shared_macro_origin(&o2),
            ],
            vec![
                Span::new(&source, 0, 5).with_synthetic_id(0x9E37_79B1u32.wrapping_sub(1)),
                Span::new(&source, 6, 4).with_synthetic_id(1),
            ],
        ];
        for case in cases {
            let spanneds: Vec<_> = case
                .iter()
                .cloned()
                .map(|sp| Spanned::new((), sp))
                .collect();
            let built = Spanned::build(&spanneds).unwrap();
            let joined = Span::join(case).unwrap();
            assert_span_bit_equal(&built, &joined);
        }
    }

    #[test]
    #[should_panic(expected = "Can't combine two Spans with separate sources")]
    fn spanned_build_panics_on_separate_sources() {
        let s1 = Source::source("abc");
        let s2 = Source::source("def");
        let items = vec![
            Spanned::new(1u8, Span::new(&s1, 0, 3)),
            Spanned::new(2u8, Span::new(&s2, 0, 3)),
        ];
        let _ = Spanned::build(&items);
    }
}
