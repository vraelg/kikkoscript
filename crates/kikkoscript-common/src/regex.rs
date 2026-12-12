//! Zero-dependency, `#![no_std]`, `#![forbid(unsafe_code)]` Raku-inspired regex
//! and composable grammar engine for KikkoScript.
//!
//! Design choices informed by MoarVM / QRegex and `mutsu`:
//! - **Insignificant whitespace & `#` comments by default**, `:s` (sigspace),
//!   `:r` (ratchet / non-backtracking PEG tokens), `:i` (case-insensitive).
//! - **Quoted literals (`'foo'`, `"bar"`)**, built-in Raku character classes
//!   (`<alpha>`, `<digit>`, `<ws>`, `<ident>`, ...), custom character classes
//!   (`<[a..z _]>`, `<-[\n]>`), separator quantifiers (`%`, `%%`), named
//!   captures (`$<key>=...`), subrule calls (`<rule-name>`), and longest-match
//!   `|` vs. strictly-ordered `||`.
//! - **Compiled once at lex time** into an immutable [`RegexProgram`] (zero
//!   hot-loop recompilation).
//! - **Strictly step-budgeted** on every matching operation so pathological
//!   patterns cannot hang `Host::sandbox` (ReDoS-safe by construction).
//! - **Static left-call-graph validation** catches left-recursive grammar cycles
//!   before execution instead of overflowing the stack.

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::fmt;

/// Adverbs controlling matching behavior (`Qr:i:r:s{...}`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct RegexFlags {
    /// `:i` — ASCII/Unicode case-insensitive matching.
    pub ignore_case: bool,
    /// `:r` — ratchet mode (disable quantifier/group backtracking, like Raku `token`).
    pub ratchet: bool,
    /// `:s` — sigspace mode (significant whitespace inserts `<ws>`, like Raku `rule`).
    pub sigspace: bool,
}

impl RegexFlags {
    pub fn parse_adverbs(adverbs: &str) -> Result<Self, String> {
        let mut flags = RegexFlags::default();
        for part in adverbs.split(':').filter(|s| !s.is_empty()) {
            match part {
                "i" | "ignorecase" => flags.ignore_case = true,
                "r" | "ratchet" => flags.ratchet = true,
                "s" | "sigspace" => flags.sigspace = true,
                other => {
                    return Err(format!(
                        "Unknown regex adverb `:{}` (expected `:i`, `:r`, or `:s`)",
                        other
                    ))
                }
            }
        }
        Ok(flags)
    }

    pub fn format_adverbs(self) -> String {
        let mut out = String::new();
        if self.ignore_case {
            out.push_str(":i");
        }
        if self.ratchet {
            out.push_str(":r");
        }
        if self.sigspace {
            out.push_str(":s");
        }
        out
    }
}

/// Built-in Raku character/assertion classes (`<digit>`, `<ws>`, `<ident>`, ...).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BuiltinClass {
    Alpha,
    Digit,
    Alnum,
    XDigit,
    Space,
    HSpace,
    VSpace,
    Blank,
    Upper,
    Lower,
    Word,
    Print,
    Graph,
    Punct,
    Cntrl,
    /// Raku smart word-boundary whitespace (`\s+` between word chars, `\s*` otherwise).
    Ws,
    /// Raku identifier (`<[a..z A..Z _]><[a..z A..Z 0..9 _]>*`).
    Ident,
}

impl BuiltinClass {
    fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "alpha" => BuiltinClass::Alpha,
            "digit" => BuiltinClass::Digit,
            "alnum" => BuiltinClass::Alnum,
            "xdigit" => BuiltinClass::XDigit,
            "space" => BuiltinClass::Space,
            "hspace" => BuiltinClass::HSpace,
            "vspace" => BuiltinClass::VSpace,
            "blank" => BuiltinClass::Blank,
            "upper" => BuiltinClass::Upper,
            "lower" => BuiltinClass::Lower,
            "word" => BuiltinClass::Word,
            "print" => BuiltinClass::Print,
            "graph" => BuiltinClass::Graph,
            "punct" => BuiltinClass::Punct,
            "cntrl" => BuiltinClass::Cntrl,
            "ws" => BuiltinClass::Ws,
            "ident" => BuiltinClass::Ident,
            _ => return None,
        })
    }

    fn matches_char(self, ch: char) -> bool {
        match self {
            BuiltinClass::Alpha => ch.is_alphabetic(),
            BuiltinClass::Digit => ch.is_ascii_digit(),
            BuiltinClass::Alnum => ch.is_alphanumeric(),
            BuiltinClass::XDigit => ch.is_ascii_hexdigit(),
            BuiltinClass::Space => ch.is_whitespace(),
            BuiltinClass::HSpace => {
                ch.is_whitespace()
                    && !matches!(
                        ch,
                        '\n' | '\r' | '\u{000B}' | '\u{000C}' | '\u{0085}' | '\u{2028}' | '\u{2029}'
                    )
            }
            BuiltinClass::VSpace => matches!(
                ch,
                '\n' | '\r' | '\u{000B}' | '\u{000C}' | '\u{0085}' | '\u{2028}' | '\u{2029}'
            ),
            BuiltinClass::Blank => ch == ' ' || ch == '\t',
            BuiltinClass::Upper => ch.is_uppercase(),
            BuiltinClass::Lower => ch.is_lowercase(),
            BuiltinClass::Word => ch.is_alphanumeric() || ch == '_',
            BuiltinClass::Print => !ch.is_control(),
            BuiltinClass::Graph => !ch.is_control() && !ch.is_whitespace(),
            BuiltinClass::Punct => ch.is_ascii_punctuation(),
            BuiltinClass::Cntrl => ch.is_control(),
            BuiltinClass::Ws | BuiltinClass::Ident => false,
        }
    }
}

/// Custom Raku character class `<[a..z _]>` or negated `<-[\n]>`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CharSet {
    pub negated: bool,
    pub chars: Vec<char>,
    pub ranges: Vec<(char, char)>,
}

impl CharSet {
    fn matches(&self, ch: char, ignore_case: bool) -> bool {
        let mut hit = self.chars.iter().any(|&c| eq_char(ch, c, ignore_case));
        if !hit {
            hit = self.ranges.iter().any(|&(lo, hi)| {
                if ignore_case {
                    (ch >= lo && ch <= hi)
                        || ch.to_lowercase().any(|c| c >= lo && c <= hi)
                        || ch.to_uppercase().any(|c| c >= lo && c <= hi)
                } else {
                    ch >= lo && ch <= hi
                }
            });
        }
        if self.negated {
            !hit
        } else {
            hit
        }
    }
}

/// Anchor assertions (`^`, `$`, `^^`, `$$`, `\b`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Anchor {
    StartOfString,
    EndOfString,
    StartOfLine,
    EndOfLine,
    WordBoundary,
}

/// Quantifier greediness / backtracking mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum QuantMode {
    Greedy,
    Lazy,
    Ratchet,
}

/// Compiled Raku regex node.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RxNode {
    Empty,
    Literal(String),
    AnyChar,
    Anchor(Anchor),
    Builtin(BuiltinClass),
    NegBuiltin(BuiltinClass),
    Class(CharSet),
    Seq(Vec<RxNode>),
    /// Strictly ordered alternation (`||`): first succeeding branch wins.
    AltOrdered(Vec<RxNode>),
    /// Raku S05 Longest-Token Matching alternation (`|`): ranks branches by
    /// declarative prefix length, then exact literal prefix specificity, then
    /// declaration order, with full CPS backtracking (or ratchet cut under `:r`).
    AltLongest(Vec<RxNode>),
    Quant {
        body: Box<RxNode>,
        min: usize,
        max: Option<usize>,
        mode: QuantMode,
        /// Optional Raku separator (`%` / `%%`).
        sep: Option<Box<RxNode>>,
        trailing_sep: bool,
    },
    PosCapture(Box<RxNode>),
    NamedCapture(String, Box<RxNode>),
    /// Named subrule call `<rule-name>` (resolved against a grammar map).
    Subrule(String),
}

/// Immutable compiled Raku-style regular expression (`Data::Regex`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RegexProgram {
    pub source: String,
    pub flags: RegexFlags,
    pub root: RxNode,
}

impl fmt::Display for RegexProgram {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Qr{}{{{}}}", self.flags.format_adverbs(), self.source)
    }
}

#[cfg(feature = "proptest")]
impl proptest::arbitrary::Arbitrary for RegexProgram {
    type Parameters = ();
    type Strategy = proptest::strategy::BoxedStrategy<Self>;

    fn arbitrary_with(_args: Self::Parameters) -> Self::Strategy {
        use proptest::prelude::*;
        prop_oneof![
            Just(RegexProgram::compile("<digit>+", RegexFlags::default()).unwrap()),
            Just(RegexProgram::compile("<ident>", RegexFlags::default()).unwrap()),
            Just(RegexProgram::compile("'abc'", RegexFlags::default()).unwrap()),
        ]
        .boxed()
    }
}

/// Match result for a single regex match (`regex-match` / `regex-find-all`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegexMatch {
    pub text: String,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, String>,
    pub pos: Vec<String>,
}

/// Structured parse tree node produced by `grammar-parse` / `grammar-parse-tree`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseNode {
    pub rule: String,
    pub text: String,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, String>,
    pub children: Vec<ParseNode>,
}

/// Single trace event recorded by `grammar-trace` (backing `@jnthn`-style TUI
/// step-through debugging in `kk debug-grammar`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEvent {
    pub kind: &'static str,
    pub rule: String,
    pub depth: usize,
    pub offset: usize,
    pub end: usize,
    pub detail: String,
    pub captures: BTreeMap<String, String>,
}

/// Runtime failure while executing a regex or grammar.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegexRuntimeError {
    StepBudgetExceeded,
    OutputLimitExceeded(usize),
    MaxDepthExceeded,
    MissingRule(String),
    LeftRecursion(Vec<String>),
}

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
            RegexRuntimeError::MissingRule(r) => {
                write!(f, "Grammar has no rule named `{}`", r)
            }
            RegexRuntimeError::LeftRecursion(cycle) => write!(
                f,
                "Left-recursive grammar cycle detected: {}",
                cycle.join(" -> ")
            ),
        }
    }
}

#[inline]
fn eq_char(a: char, b: char, ignore_case: bool) -> bool {
    if a == b {
        true
    } else if ignore_case {
        a.to_lowercase().eq(b.to_lowercase())
    } else {
        false
    }
}

#[inline]
fn is_word_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

// -----------------------------------------------------------------------------
// Compiler: Raku Regex Surface Syntax -> `RxNode`
// -----------------------------------------------------------------------------

impl RegexProgram {
    /// Parses and compiles a Raku-style regex pattern with optional adverbs.
    pub fn compile(pattern: &str, flags: RegexFlags) -> Result<Self, String> {
        let mut parser = RxParser {
            src: pattern,
            pos: 0,
            flags,
            depth: 0,
        };
        let root = parser.parse_alt(None)?;
        parser.skip_ws_and_comments();
        if parser.pos < parser.src.len() {
            return Err(format!(
                "Unexpected token `{}` at byte {} in regex",
                &parser.src[parser.pos..],
                parser.pos
            ));
        }
        Ok(RegexProgram {
            source: pattern.to_string(),
            flags,
            root,
        })
    }

    /// Searches `input` from the beginning for the first match.
    pub fn find_first(
        &self,
        input: &str,
        step_budget: &mut usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut pos = 0usize;
        loop {
            let mut engine = Matcher::new(input, &empty, self.flags, step_budget, false);
            if let Some(st) = engine.match_node(&self.root, MatchState::at(pos), 0)? {
                return Ok(Some(RegexMatch {
                    text: input[pos..st.pos].to_string(),
                    start: pos,
                    end: st.pos,
                    captures: st.captures,
                    pos: st.pos_caps,
                }));
            }
            if pos >= input.len() {
                return Ok(None);
            }
            pos += input[pos..].chars().next().unwrap().len_utf8();
        }
    }

    /// Finds all non-overlapping matches in `input`.
    pub fn find_all(
        &self,
        input: &str,
        step_budget: &mut usize,
    ) -> Result<Vec<RegexMatch>, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut out = Vec::new();
        let mut pos = 0usize;
        while pos <= input.len() {
            let mut engine = Matcher::new(input, &empty, self.flags, step_budget, false);
            if let Some(st) = engine.match_node(&self.root, MatchState::at(pos), 0)? {
                let end = st.pos;
                out.push(RegexMatch {
                    text: input[pos..end].to_string(),
                    start: pos,
                    end,
                    captures: st.captures,
                    pos: st.pos_caps,
                });
                if end > pos {
                    pos = end;
                } else if pos < input.len() {
                    pos += input[pos..].chars().next().unwrap().len_utf8();
                } else {
                    break;
                }
            } else if pos < input.len() {
                pos += input[pos..].chars().next().unwrap().len_utf8();
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// Replaces all non-overlapping matches in `input` with `replacement`.
    pub fn replace_all(
        &self,
        input: &str,
        replacement: &str,
        step_budget: &mut usize,
    ) -> Result<String, RegexRuntimeError> {
        self.replace_all_bounded(input, replacement, step_budget, usize::MAX)
    }

    /// Replaces all non-overlapping matches in `input` with `replacement`,
    /// failing before allocating past `max_output_bytes`.
    pub fn replace_all_bounded(
        &self,
        input: &str,
        replacement: &str,
        step_budget: &mut usize,
        max_output_bytes: usize,
    ) -> Result<String, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut out = String::with_capacity(input.len().min(max_output_bytes).min(4096));
        let mut cursor = 0usize;
        let mut pos = 0usize;
        while pos <= input.len() {
            let mut engine = Matcher::new(input, &empty, self.flags, step_budget, false);
            if let Some(st) = engine.match_node(&self.root, MatchState::at(pos), 0)? {
                let end = st.pos;
                let prefix_len = pos.saturating_sub(cursor);
                let next_len = out
                    .len()
                    .saturating_add(prefix_len)
                    .saturating_add(replacement.len());
                if next_len > max_output_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
                }
                out.push_str(&input[cursor..pos]);
                out.push_str(replacement);
                cursor = end;
                if end > pos {
                    pos = end;
                } else if pos < input.len() {
                    pos += input[pos..].chars().next().unwrap().len_utf8();
                } else {
                    break;
                }
            } else if pos < input.len() {
                pos += input[pos..].chars().next().unwrap().len_utf8();
            } else {
                break;
            }
        }
        let tail_len = input.len().saturating_sub(cursor);
        if out.len().saturating_add(tail_len) > max_output_bytes {
            return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
        }
        out.push_str(&input[cursor..]);
        Ok(out)
    }
}

/// Checks the grammar's static left-call graph for zero-consumption left-recursion
/// cycles iteratively (safe against deep rule chains with zero stack recursion).
pub fn check_grammar_left_recursion(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
) -> Result<(), RegexRuntimeError> {
    let mut nullable: BTreeSet<String> = BTreeSet::new();
    // Bounded fixed-point nullability over grammar rules.
    for _ in 0..=grammar.len() {
        let mut changed = false;
        for (name, prog) in grammar {
            if !nullable.contains(name) && node_nullable(&prog.root, &nullable) {
                nullable.insert(name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (name, prog) in grammar {
        let mut targets = BTreeSet::new();
        collect_left_calls(&prog.root, &nullable, &mut targets);
        edges.insert(name.clone(), targets.into_iter().collect());
    }

    // Iterative DFS cycle check over the left-call graph.
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut on_stack: BTreeSet<&str> = BTreeSet::new();
    let mut path: Vec<&str> = Vec::new();
    let mut frames: Vec<(&str, usize)> = Vec::new();

    for rule in grammar.keys() {
        let start = rule.as_str();
        if visited.contains(start) {
            continue;
        }
        visited.insert(start);
        on_stack.insert(start);
        path.push(start);
        frames.push((start, 0));

        while let Some((node, next_idx)) = frames.last_mut() {
            let cur_node = *node;
            let idx = *next_idx;
            let nexts = edges.get(cur_node);
            if let Some(target) = nexts.and_then(|v| v.get(idx)) {
                *next_idx += 1;
                let t = target.as_str();
                if on_stack.contains(t) {
                    let pos = path.iter().position(|x| *x == t).unwrap_or(0);
                    let mut cycle: Vec<String> = path[pos..].iter().map(|s| (*s).to_string()).collect();
                    cycle.push(t.to_string());
                    return Err(RegexRuntimeError::LeftRecursion(cycle));
                }
                if !visited.contains(t) && edges.contains_key(t) {
                    visited.insert(t);
                    on_stack.insert(t);
                    path.push(t);
                    frames.push((t, 0));
                }
            } else {
                frames.pop();
                path.pop();
                on_stack.remove(cur_node);
            }
        }
    }
    Ok(())
}

fn node_nullable(node: &RxNode, nullable_rules: &BTreeSet<String>) -> bool {
    match node {
        RxNode::Empty | RxNode::Anchor(_) => true,
        RxNode::Literal(s) => s.is_empty(),
        RxNode::Builtin(BuiltinClass::Ws) => true,
        RxNode::AnyChar | RxNode::Builtin(_) | RxNode::NegBuiltin(_) | RxNode::Class(_) => false,
        RxNode::Seq(xs) => xs.iter().all(|x| node_nullable(x, nullable_rules)),
        RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => {
            xs.iter().any(|x| node_nullable(x, nullable_rules))
        }
        RxNode::Quant { body, min, .. } => *min == 0 || node_nullable(body, nullable_rules),
        RxNode::PosCapture(inner) | RxNode::NamedCapture(_, inner) => {
            node_nullable(inner, nullable_rules)
        }
        RxNode::Subrule(name) => nullable_rules.contains(name),
    }
}

fn collect_left_calls(
    node: &RxNode,
    nullable_rules: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match node {
        RxNode::Subrule(name) => {
            out.insert(name.clone());
        }
        RxNode::Seq(xs) => {
            for x in xs {
                collect_left_calls(x, nullable_rules, out);
                if !node_nullable(x, nullable_rules) {
                    break;
                }
            }
        }
        RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => {
            for x in xs {
                collect_left_calls(x, nullable_rules, out);
            }
        }
        RxNode::Quant { body, sep, .. } => {
            collect_left_calls(body, nullable_rules, out);
            if node_nullable(body, nullable_rules) {
                if let Some(s) = sep {
                    collect_left_calls(s, nullable_rules, out);
                }
            }
        }
        RxNode::PosCapture(inner) | RxNode::NamedCapture(_, inner) => {
            collect_left_calls(inner, nullable_rules, out);
        }
        _ => {}
    }
}

/// Parses `input` against a composable record grammar starting at `start_rule`
/// (anchored at offset 0), returning the structured [`ParseNode`] tree and
/// optional [`TraceEvent`] log.
pub fn parse_grammar(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    step_budget: &mut usize,
    record_trace: bool,
) -> Result<(Option<ParseNode>, Vec<TraceEvent>), RegexRuntimeError> {
    check_grammar_left_recursion(grammar)?;
    let Some(root_prog) = grammar.get(start_rule) else {
        return Err(RegexRuntimeError::MissingRule(start_rule.to_string()));
    };

    let mut matcher = Matcher::new(input, grammar, root_prog.flags, step_budget, record_trace);
    if record_trace {
        matcher.trace.push(TraceEvent {
            kind: "enter",
            rule: start_rule.to_string(),
            depth: 0,
            offset: 0,
            end: 0,
            detail: root_prog.source.clone(),
            captures: BTreeMap::new(),
        });
    }
    let res = matcher.match_node(&root_prog.root, MatchState::at(0), 0)?;
    match res {
        Some(st) => {
            if record_trace {
                matcher.trace.push(TraceEvent {
                    kind: "match",
                    rule: start_rule.to_string(),
                    depth: 0,
                    offset: 0,
                    end: st.pos,
                    detail: input[0..st.pos].to_string(),
                    captures: st.captures.clone(),
                });
            }
            let node = ParseNode {
                rule: start_rule.to_string(),
                text: input[0..st.pos].to_string(),
                start: 0,
                end: st.pos,
                captures: st.captures,
                children: st.children,
            };
            Ok((Some(node), matcher.trace))
        }
        None => {
            if record_trace {
                let fail_end = matcher.furthest_pos;
                let detail = matcher.format_furthest_detail();
                matcher.trace.push(TraceEvent {
                    kind: "fail",
                    rule: start_rule.to_string(),
                    depth: 0,
                    offset: 0,
                    end: fail_end,
                    detail,
                    captures: BTreeMap::new(),
                });
            }
            Ok((None, matcher.trace))
        }
    }
}

// -----------------------------------------------------------------------------
// Parser
// -----------------------------------------------------------------------------

const MAX_RX_PARSE_DEPTH: usize = 64;

struct RxParser<'a> {
    src: &'a str,
    pos: usize,
    flags: RegexFlags,
    depth: usize,
}

impl<'a> RxParser<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    fn skip_ws_and_comments(&mut self) -> bool {
        let start = self.pos;
        loop {
            while let Some(c) = self.peek() {
                if c.is_whitespace() {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.peek() == Some('#') {
                while let Some(c) = self.bump() {
                    if c == '\n' {
                        break;
                    }
                }
                continue;
            }
            break;
        }
        self.pos > start
    }

    fn parse_alt(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.depth += 1;
        let res = (|| {
            // Parse `||` (lowest precedence, ordered) over `|` (longest-match).
            let mut ordered = vec![self.parse_ltm_alt(stop)?];
            while self.rest().starts_with("||") {
                self.pos += 2;
                ordered.push(self.parse_ltm_alt(stop)?);
            }
            if ordered.len() == 1 {
                Ok(ordered.pop().unwrap())
            } else {
                Ok(RxNode::AltOrdered(ordered))
            }
        })();
        self.depth -= 1;
        res
    }

    fn parse_ltm_alt(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        let mut branches = vec![self.parse_seq(stop)?];
        loop {
            self.skip_ws_and_comments();
            if self.rest().starts_with('|') && !self.rest().starts_with("||") {
                self.pos += 1;
                branches.push(self.parse_seq(stop)?);
            } else {
                break;
            }
        }
        if branches.len() == 1 {
            Ok(branches.pop().unwrap())
        } else {
            Ok(RxNode::AltLongest(branches))
        }
    }

    fn parse_seq(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        let mut items: Vec<RxNode> = Vec::new();
        let mut had_leading_ws = self.skip_ws_and_comments();

        loop {
            let Some(ch) = self.peek() else {
                break;
            };
            if Some(ch) == stop || ch == '|' {
                break;
            }
            // In `:s` (sigspace) mode, whitespace between items inserts `<ws>`.
            if self.flags.sigspace && had_leading_ws && !items.is_empty() {
                items.push(RxNode::Builtin(BuiltinClass::Ws));
            }
            let atom = self.parse_quantified()?;
            items.push(atom);
            had_leading_ws = self.skip_ws_and_comments();
        }

        // In `:s` (sigspace) mode, trailing whitespace after an atom inside a
        // rule or group also inserts `<ws>` (matching Raku `rule` semantics so
        // `<pair>+` automatically skips inter-item whitespace and newlines).
        if self.flags.sigspace && had_leading_ws && !items.is_empty() {
            items.push(RxNode::Builtin(BuiltinClass::Ws));
        }

        match items.len() {
            0 => Ok(RxNode::Empty),
            1 => Ok(items.pop().unwrap()),
            _ => Ok(RxNode::Seq(items)),
        }
    }

    fn parse_quantified(&mut self) -> Result<RxNode, String> {
        let atom = self.parse_atom()?;
        // Quantifiers attach directly (or after whitespace only for `**`, `%`, `%%`).
        let saved = self.pos;
        self.skip_ws_and_comments();
        let (min, max) = if self.rest().starts_with("**") {
            self.pos += 2;
            self.skip_ws_and_comments();
            self.parse_range_quant()?
        } else {
            self.pos = saved;
            match self.peek() {
                Some('+') => {
                    self.bump();
                    (1, None)
                }
                Some('*') => {
                    self.bump();
                    (0, None)
                }
                Some('?') => {
                    self.bump();
                    (0, Some(1))
                }
                _ => return Ok(atom),
            }
        };

        let mode = match self.peek() {
            Some('?') => {
                self.bump();
                QuantMode::Lazy
            }
            Some(':') => {
                self.bump();
                QuantMode::Ratchet
            }
            _ if self.flags.ratchet => QuantMode::Ratchet,
            _ => QuantMode::Greedy,
        };

        // Optional Raku separator `%` or `%%`
        let sep_saved = self.pos;
        self.skip_ws_and_comments();
        let (sep, trailing_sep) = if self.rest().starts_with("%%") {
            self.pos += 2;
            self.skip_ws_and_comments();
            let raw_sep = self.parse_atom()?;
            let s = if self.flags.sigspace {
                RxNode::Seq(vec![
                    RxNode::Builtin(BuiltinClass::Ws),
                    raw_sep,
                    RxNode::Builtin(BuiltinClass::Ws),
                ])
            } else {
                raw_sep
            };
            (Some(Box::new(s)), true)
        } else if self.rest().starts_with('%') {
            self.pos += 1;
            self.skip_ws_and_comments();
            let raw_sep = self.parse_atom()?;
            let s = if self.flags.sigspace {
                RxNode::Seq(vec![
                    RxNode::Builtin(BuiltinClass::Ws),
                    raw_sep,
                    RxNode::Builtin(BuiltinClass::Ws),
                ])
            } else {
                raw_sep
            };
            (Some(Box::new(s)), false)
        } else {
            self.pos = sep_saved;
            (None, false)
        };

        Ok(RxNode::Quant {
            body: Box::new(atom),
            min,
            max,
            mode,
            sep,
            trailing_sep,
        })
    }

    fn parse_range_quant(&mut self) -> Result<(usize, Option<usize>), String> {
        let min = self.parse_usize()?;
        self.skip_ws_and_comments();
        if self.rest().starts_with("..") {
            self.pos += 2;
            self.skip_ws_and_comments();
            if self.peek() == Some('*') {
                self.bump();
                Ok((min, None))
            } else {
                let max = self.parse_usize()?;
                if max < min {
                    return Err(format!("Quantifier range `{}..{}` has max < min", min, max));
                }
                Ok((min, Some(max)))
            }
        } else {
            Ok((min, Some(min)))
        }
    }

    fn parse_usize(&mut self) -> Result<usize, String> {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                self.bump();
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(format!(
                "Expected integer count after `**` at byte {}",
                self.pos
            ));
        }
        self.src[start..self.pos]
            .parse::<usize>()
            .map_err(|_| "Quantifier count overflow".to_string())
    }

    fn parse_atom(&mut self) -> Result<RxNode, String> {
        let Some(ch) = self.peek() else {
            return Err("Unexpected end of regex".to_string());
        };
        match ch {
            '\'' | '"' => self.parse_quoted_literal(ch),
            '.' => {
                self.bump();
                Ok(RxNode::AnyChar)
            }
            '^' => {
                self.bump();
                if self.peek() == Some('^') {
                    self.bump();
                    Ok(RxNode::Anchor(Anchor::StartOfLine))
                } else {
                    Ok(RxNode::Anchor(Anchor::StartOfString))
                }
            }
            '$' => {
                if self.rest().starts_with("$<") {
                    self.parse_named_capture()
                } else {
                    self.bump();
                    if self.peek() == Some('$') {
                        self.bump();
                        Ok(RxNode::Anchor(Anchor::EndOfLine))
                    } else {
                        Ok(RxNode::Anchor(Anchor::EndOfString))
                    }
                }
            }
            '\\' => self.parse_escape_atom(),
            '[' => {
                self.bump();
                let inner = self.parse_alt(Some(']'))?;
                if self.bump() != Some(']') {
                    return Err("Unclosed `[` group in regex".to_string());
                }
                Ok(inner)
            }
            '(' => {
                self.bump();
                let inner = self.parse_alt(Some(')'))?;
                if self.bump() != Some(')') {
                    return Err("Unclosed `(` capture group in regex".to_string());
                }
                Ok(RxNode::PosCapture(Box::new(inner)))
            }
            '<' => self.parse_angle_assertion(),
            c if c.is_alphanumeric() || c == '_' => {
                let mut lit = String::new();
                while let Some(nc) = self.peek() {
                    if nc.is_alphanumeric() || nc == '_' {
                        // Stop before a quantified last character so `ab+` quantifies only `b`.
                        let next_pos = self.pos + nc.len_utf8();
                        let next_ch = self.src[next_pos..].chars().next();
                        if !lit.is_empty() && matches!(next_ch, Some('+' | '*' | '?')) {
                            break;
                        }
                        self.bump();
                        lit.push(nc);
                    } else {
                        break;
                    }
                }
                Ok(RxNode::Literal(lit))
            }
            other => Err(format!(
                "Unexpected character `{}` in regex (quote literal punctuation with `'{}'`)",
                other, other
            )),
        }
    }

    fn parse_quoted_literal(&mut self, quote: char) -> Result<RxNode, String> {
        self.bump(); // opening quote
        let mut out = String::new();
        while let Some(c) = self.bump() {
            if c == quote {
                return Ok(RxNode::Literal(out));
            }
            if c == '\\' {
                let Some(esc) = self.bump() else {
                    return Err("Unterminated escape inside quoted regex literal".to_string());
                };
                match esc {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '\\' => out.push('\\'),
                    '\'' => out.push('\''),
                    '"' => out.push('"'),
                    other => out.push(other),
                }
            } else {
                out.push(c);
            }
        }
        Err(format!("Unterminated `{}` literal in regex", quote))
    }

    fn parse_escape_atom(&mut self) -> Result<RxNode, String> {
        self.bump(); // '\'
        let Some(c) = self.bump() else {
            return Err("Trailing backslash in regex".to_string());
        };
        Ok(match c {
            'd' => RxNode::Builtin(BuiltinClass::Digit),
            'D' => RxNode::NegBuiltin(BuiltinClass::Digit),
            'w' => RxNode::Builtin(BuiltinClass::Word),
            'W' => RxNode::NegBuiltin(BuiltinClass::Word),
            's' => RxNode::Builtin(BuiltinClass::Space),
            'S' => RxNode::NegBuiltin(BuiltinClass::Space),
            'h' => RxNode::Builtin(BuiltinClass::HSpace),
            'H' => RxNode::NegBuiltin(BuiltinClass::HSpace),
            'v' => RxNode::Builtin(BuiltinClass::VSpace),
            'V' => RxNode::NegBuiltin(BuiltinClass::VSpace),
            'b' => RxNode::Anchor(Anchor::WordBoundary),
            'n' => RxNode::Literal("\n".to_string()),
            'r' => RxNode::Literal("\r".to_string()),
            't' => RxNode::Literal("\t".to_string()),
            other => RxNode::Literal(other.to_string()),
        })
    }

    fn parse_named_capture(&mut self) -> Result<RxNode, String> {
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.depth += 1;
        let res = (|| {
            self.pos += 2; // "$<"
            let start = self.pos;
            while let Some(c) = self.peek() {
                if c == '>' {
                    break;
                }
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    self.bump();
                } else {
                    return Err(format!("Invalid character `{}` in `$<name>` capture", c));
                }
            }
            let name = self.src[start..self.pos].to_string();
            if name.is_empty() {
                return Err("Empty capture name in `$<>`".to_string());
            }
            if self.bump() != Some('>') {
                return Err("Expected `>` closing `$<name>` capture".to_string());
            }
            self.skip_ws_and_comments();
            if self.bump() != Some('=') {
                return Err(format!("Expected `=` after `$<{}>` capture", name));
            }
            self.skip_ws_and_comments();
            let body = self.parse_quantified()?;
            Ok(RxNode::NamedCapture(name, Box::new(body)))
        })();
        self.depth -= 1;
        res
    }

    fn parse_angle_assertion(&mut self) -> Result<RxNode, String> {
        self.bump(); // '<'
        self.skip_ws_and_comments();
        let negated = if self.peek() == Some('-') {
            self.bump();
            self.skip_ws_and_comments();
            true
        } else if self.peek() == Some('+') {
            self.bump();
            self.skip_ws_and_comments();
            false
        } else {
            false
        };

        // Custom character class `<[a..z _]>` or `<-[\n]>`
        if self.peek() == Some('[') {
            return self.parse_char_class(negated);
        }

        // Named built-in class or grammar subrule `<ident>`, `<digit>`, `<entry>`
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c == '>' {
                break;
            }
            if c.is_alphanumeric() || c == '_' || c == '-' {
                self.bump();
            } else {
                return Err(format!("Unexpected character `{}` inside `<...>`", c));
            }
        }
        let name = &self.src[start..self.pos];
        if name.is_empty() {
            return Err("Empty `<...>` assertion in regex".to_string());
        }
        if self.bump() != Some('>') {
            return Err(format!("Expected closing `>` after `<{}`", name));
        }

        if let Some(cls) = BuiltinClass::from_name(name) {
            if negated {
                if matches!(cls, BuiltinClass::Ws | BuiltinClass::Ident) {
                    return Err(format!("Cannot negate multi-character class `<-{}>`", name));
                }
                Ok(RxNode::NegBuiltin(cls))
            } else {
                Ok(RxNode::Builtin(cls))
            }
        } else {
            if negated {
                return Err(format!("Negated subrule `<-{}>` is not supported", name));
            }
            Ok(RxNode::Subrule(name.to_string()))
        }
    }

    fn parse_char_class(&mut self, negated: bool) -> Result<RxNode, String> {
        self.bump(); // '['
        let mut chars = Vec::new();
        let mut ranges = Vec::new();

        loop {
            // In Raku `<[ ... ]>`, unescaped spaces/tabs/newlines are ignored.
            while let Some(c) = self.peek() {
                if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
                    self.bump();
                } else {
                    break;
                }
            }
            let Some(ch) = self.peek() else {
                return Err("Unterminated `<[...]` character class in regex".to_string());
            };
            if ch == ']' {
                self.bump();
                break;
            }
            let first = self.parse_class_char()?;
            if self.rest().starts_with("..") {
                self.pos += 2;
                let end = self.parse_class_char()?;
                if end < first {
                    return Err(format!(
                        "Character range `{}..{}` is reversed in character class",
                        first, end
                    ));
                }
                ranges.push((first, end));
            } else {
                chars.push(first);
            }
        }

        self.skip_ws_and_comments();
        if self.bump() != Some('>') {
            return Err("Expected `>` after `]` in `<[...]>` character class".to_string());
        }
        Ok(RxNode::Class(CharSet {
            negated,
            chars,
            ranges,
        }))
    }

    fn parse_class_char(&mut self) -> Result<char, String> {
        let Some(c) = self.bump() else {
            return Err("Unexpected end inside character class".to_string());
        };
        if c == '\\' {
            let Some(esc) = self.bump() else {
                return Err("Trailing backslash inside character class".to_string());
            };
            Ok(match esc {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                's' => ' ',
                other => other,
            })
        } else {
            Ok(c)
        }
    }
}

// -----------------------------------------------------------------------------
// Step-Budgeted Backtracking / Ratchet / LTM-Lite Matcher Engine
// -----------------------------------------------------------------------------

const MAX_RULE_DEPTH: usize = 96;

#[derive(Debug, Clone)]
struct MatchState {
    pos: usize,
    captures: BTreeMap<String, String>,
    pos_caps: Vec<String>,
    children: Vec<ParseNode>,
}

impl MatchState {
    fn at(pos: usize) -> Self {
        MatchState {
            pos,
            captures: BTreeMap::new(),
            pos_caps: Vec::new(),
            children: Vec::new(),
        }
    }
}

/// Declarative prefix score for Raku S05 Longest-Token Matching (`|`).
///
/// Branches are ranked by:
/// 1. Longest declarative prefix (`decl_len`, stopping before any frugal/lazy
///    quantifier boundary).
/// 2. Longest exact literal prefix (`lit_prefix`, so `'ifdef'` beats `<ident>`
///    or `'if' <alpha>+` on equal-length matches).
/// 3. Earlier branch declaration order on exact ties.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LtmScore {
    decl_len: usize,
    lit_prefix: usize,
    still_lit: bool,
}

impl LtmScore {
    const fn zero() -> Self {
        LtmScore {
            decl_len: 0,
            lit_prefix: 0,
            still_lit: true,
        }
    }

    fn key(self) -> (usize, usize) {
        (self.decl_len, self.lit_prefix)
    }
}

fn describe_expected_atom(node: &RxNode) -> Option<String> {
    match node {
        RxNode::Literal(s) => Some(format!("'{}'", s)),
        RxNode::AnyChar => Some(".".to_string()),
        RxNode::Anchor(a) => Some(
            match a {
                Anchor::StartOfString => "^",
                Anchor::EndOfString => "$",
                Anchor::StartOfLine => "^^",
                Anchor::EndOfLine => "$$",
                Anchor::WordBoundary => "\\b",
            }
            .to_string(),
        ),
        RxNode::Builtin(c) => Some(format!("<{}>", builtin_class_name(*c))),
        RxNode::NegBuiltin(c) => Some(format!("<-{}>", builtin_class_name(*c))),
        RxNode::Class(cs) => {
            if cs.negated {
                Some("<-[...]>".to_string())
            } else {
                Some("<[...]>".to_string())
            }
        }
        _ => None,
    }
}

fn builtin_class_name(cls: BuiltinClass) -> &'static str {
    match cls {
        BuiltinClass::Alpha => "alpha",
        BuiltinClass::Digit => "digit",
        BuiltinClass::Alnum => "alnum",
        BuiltinClass::XDigit => "xdigit",
        BuiltinClass::Space => "space",
        BuiltinClass::HSpace => "hspace",
        BuiltinClass::VSpace => "vspace",
        BuiltinClass::Blank => "blank",
        BuiltinClass::Upper => "upper",
        BuiltinClass::Lower => "lower",
        BuiltinClass::Word => "word",
        BuiltinClass::Print => "print",
        BuiltinClass::Graph => "graph",
        BuiltinClass::Punct => "punct",
        BuiltinClass::Cntrl => "cntrl",
        BuiltinClass::Ws => "ws",
        BuiltinClass::Ident => "ident",
    }
}

struct Matcher<'a> {
    input: &'a str,
    grammar: &'a BTreeMap<String, Arc<RegexProgram>>,
    flags: RegexFlags,
    step_budget: &'a mut usize,
    record_trace: bool,
    trace: Vec<TraceEvent>,
    furthest_pos: usize,
    furthest_expected: Vec<String>,
}

impl<'a> Matcher<'a> {
    fn new(
        input: &'a str,
        grammar: &'a BTreeMap<String, Arc<RegexProgram>>,
        flags: RegexFlags,
        step_budget: &'a mut usize,
        record_trace: bool,
    ) -> Self {
        Matcher {
            input,
            grammar,
            flags,
            step_budget,
            record_trace,
            trace: Vec::new(),
            furthest_pos: 0,
            furthest_expected: Vec::new(),
        }
    }

    fn note_failure(&mut self, pos: usize, node: &RxNode) {
        if !self.record_trace {
            return;
        }
        let Some(desc) = describe_expected_atom(node) else {
            return;
        };
        if pos > self.furthest_pos {
            self.furthest_pos = pos;
            self.furthest_expected.clear();
            self.furthest_expected.push(desc);
        } else if pos == self.furthest_pos
            && self.furthest_expected.len() < 12
            && !self.furthest_expected.contains(&desc)
        {
            self.furthest_expected.push(desc);
        }
    }

    fn format_furthest_detail(&self) -> String {
        if self.furthest_expected.is_empty() {
            String::new()
        } else {
            format!("expected {}", self.furthest_expected.join(" or "))
        }
    }

    #[inline]
    fn tick(&mut self) -> Result<(), RegexRuntimeError> {
        if *self.step_budget == 0 {
            return Err(RegexRuntimeError::StepBudgetExceeded);
        }
        *self.step_budget -= 1;
        Ok(())
    }

    fn match_node(
        &mut self,
        node: &RxNode,
        state: MatchState,
        depth: usize,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::Empty => Ok(Some(state)),
            RxNode::Literal(lit) => {
                let pos = state.pos;
                let res = self.match_literal(lit, state)?;
                if res.is_none() {
                    self.note_failure(pos, node);
                }
                Ok(res)
            }
            RxNode::AnyChar => {
                let rest = &self.input[state.pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(state.pos, node);
                    return Ok(None);
                };
                if ch == '\n' {
                    self.note_failure(state.pos, node);
                    return Ok(None);
                }
                let mut next = state;
                next.pos += ch.len_utf8();
                Ok(Some(next))
            }
            RxNode::Anchor(anchor) => {
                if self.check_anchor(*anchor, state.pos) {
                    Ok(Some(state))
                } else {
                    self.note_failure(state.pos, node);
                    Ok(None)
                }
            }
            RxNode::Builtin(cls) => {
                let pos = state.pos;
                let res = self.match_builtin(*cls, state)?;
                if res.is_none() {
                    self.note_failure(pos, node);
                }
                Ok(res)
            }
            RxNode::NegBuiltin(cls) => {
                let rest = &self.input[state.pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(state.pos, node);
                    return Ok(None);
                };
                if !cls.matches_char(ch) {
                    let mut next = state;
                    next.pos += ch.len_utf8();
                    Ok(Some(next))
                } else {
                    self.note_failure(state.pos, node);
                    Ok(None)
                }
            }
            RxNode::Class(set) => {
                let rest = &self.input[state.pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(state.pos, node);
                    return Ok(None);
                };
                if set.matches(ch, self.flags.ignore_case) {
                    let mut next = state;
                    next.pos += ch.len_utf8();
                    Ok(Some(next))
                } else {
                    self.note_failure(state.pos, node);
                    Ok(None)
                }
            }
            RxNode::Seq(items) => {
                self.match_seq_with_k(items, 0, state, depth, &mut |_, st| Ok(Some(st)))
            }
            RxNode::AltOrdered(_) | RxNode::AltLongest(_) => {
                self.match_with_k(node, state, depth, &mut |_, st| Ok(Some(st)))
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
            } => self.match_quant_with_k(
                body,
                *min,
                *max,
                *mode,
                sep.as_deref(),
                *trailing_sep,
                state,
                depth,
                &mut |_, st| Ok(Some(st)),
            ),
            RxNode::PosCapture(inner) => {
                let start = state.pos;
                let Some(mut next) = self.match_node(inner, state, depth)? else {
                    return Ok(None);
                };
                next.pos_caps.push(self.input[start..next.pos].to_string());
                Ok(Some(next))
            }
            RxNode::NamedCapture(name, inner) => {
                let start = state.pos;
                let Some(mut next) = self.match_node(inner, state, depth)? else {
                    return Ok(None);
                };
                next.captures
                    .insert(name.clone(), self.input[start..next.pos].to_string());
                Ok(Some(next))
            }
            RxNode::Subrule(rule_name) => {
                if depth >= MAX_RULE_DEPTH {
                    return Err(RegexRuntimeError::MaxDepthExceeded);
                }
                let Some(prog) = self.grammar.get(rule_name).cloned() else {
                    return Err(RegexRuntimeError::MissingRule(rule_name.clone()));
                };
                let start = state.pos;
                if self.record_trace {
                    self.trace.push(TraceEvent {
                        kind: "enter",
                        rule: rule_name.clone(),
                        depth: depth + 1,
                        offset: start,
                        end: start,
                        detail: prog.source.clone(),
                        captures: BTreeMap::new(),
                    });
                }
                let prev_flags = self.flags;
                let outer_furthest_pos = self.furthest_pos;
                let outer_furthest_expected = core::mem::take(&mut self.furthest_expected);
                self.furthest_pos = start;
                self.flags = prog.flags;
                let sub_res = self.match_node(&prog.root, MatchState::at(start), depth + 1);
                self.flags = prev_flags;
                let sub_furthest_pos = self.furthest_pos;
                let sub_furthest_expected = core::mem::take(&mut self.furthest_expected);

                // Merge subrule high-water mark back into the enclosing matcher.
                if sub_furthest_pos > outer_furthest_pos {
                    self.furthest_pos = sub_furthest_pos;
                    self.furthest_expected = sub_furthest_expected.clone();
                } else if sub_furthest_pos == outer_furthest_pos {
                    self.furthest_pos = outer_furthest_pos;
                    self.furthest_expected = outer_furthest_expected;
                    for item in &sub_furthest_expected {
                        if self.furthest_expected.len() < 12
                            && !self.furthest_expected.contains(item)
                        {
                            self.furthest_expected.push(item.clone());
                        }
                    }
                } else {
                    self.furthest_pos = outer_furthest_pos;
                    self.furthest_expected = outer_furthest_expected;
                }

                let sub_opt = sub_res?;

                match sub_opt {
                    Some(sub_st) => {
                        let matched_text = self.input[start..sub_st.pos].to_string();
                        if self.record_trace {
                            self.trace.push(TraceEvent {
                                kind: "match",
                                rule: rule_name.clone(),
                                depth: depth + 1,
                                offset: start,
                                end: sub_st.pos,
                                detail: matched_text.clone(),
                                captures: sub_st.captures.clone(),
                            });
                        }
                        let mut next = state;
                        next.pos = sub_st.pos;
                        next.captures
                            .insert(rule_name.clone(), matched_text.clone());
                        next.children.push(ParseNode {
                            rule: rule_name.clone(),
                            text: matched_text,
                            start,
                            end: sub_st.pos,
                            captures: sub_st.captures,
                            children: sub_st.children,
                        });
                        Ok(Some(next))
                    }
                    None => {
                        if self.record_trace {
                            let detail = if sub_furthest_expected.is_empty() {
                                String::new()
                            } else {
                                format!("expected {}", sub_furthest_expected.join(" or "))
                            };
                            self.trace.push(TraceEvent {
                                kind: "fail",
                                rule: rule_name.clone(),
                                depth: depth + 1,
                                offset: start,
                                end: sub_furthest_pos.max(start),
                                detail,
                                captures: BTreeMap::new(),
                            });
                        }
                        Ok(None)
                    }
                }
            }
        }
    }

    /// Continuation-passing matcher that threads `k` through sequences,
    /// positional/named captures, alternations, and quantified groups so
    /// backtracking crosses capture boundaries (`$<stem>=<alpha>+ 's'`) and
    /// quantified groups (`('ab' | 'a')+ 'b'`) cleanly.
    fn match_with_k(
        &mut self,
        node: &RxNode,
        state: MatchState,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, MatchState) -> Result<Option<MatchState>, RegexRuntimeError>,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::Seq(items) => self.match_seq_with_k(items, 0, state, depth, k),
            RxNode::PosCapture(inner) => {
                let start = state.pos;
                self.match_with_k(inner, state, depth, &mut |eng, mut mid| {
                    mid.pos_caps.push(eng.input[start..mid.pos].to_string());
                    k(eng, mid)
                })
            }
            RxNode::NamedCapture(name, inner) => {
                let start = state.pos;
                let name = name.clone();
                self.match_with_k(inner, state, depth, &mut |eng, mut mid| {
                    mid.captures
                        .insert(name.clone(), eng.input[start..mid.pos].to_string());
                    k(eng, mid)
                })
            }
            RxNode::AltOrdered(branches) => {
                for b in branches {
                    if let Some(done) = self.match_with_k(b, state.clone(), depth, k)? {
                        return Ok(Some(done));
                    }
                }
                Ok(None)
            }
            RxNode::AltLongest(branches) => {
                // True Raku S05 Longest-Token Matching (`|`):
                // 1. Probe each branch's declarative prefix without emitting
                //    speculative trace events, computing `(decl_len, lit_prefix)`.
                // 2. Rank surviving branches by:
                //      (decl_len DESC, lit_prefix DESC, declaration_order ASC).
                // 3. Execute ranked branches via CPS `k` (honoring `:r` ratchet
                //    cuts once the highest-ranked branch matches its body).
                let prev_trace = self.record_trace;
                let saved_furthest_pos = self.furthest_pos;
                let saved_furthest_expected = self.furthest_expected.clone();
                self.record_trace = false;

                let mut ranked: Vec<(usize, usize, usize)> = Vec::with_capacity(branches.len());
                let probe_res: Result<(), RegexRuntimeError> = (|| {
                    for (bi, b) in branches.iter().enumerate() {
                        if let Some((_, score)) =
                            self.probe_declarative_prefix(b, state.pos, depth, LtmScore::zero())?
                        {
                            ranked.push((score.decl_len, score.lit_prefix, bi));
                        }
                    }
                    Ok(())
                })();

                self.record_trace = prev_trace;
                self.furthest_pos = saved_furthest_pos;
                self.furthest_expected = saved_furthest_expected;
                probe_res?;

                if ranked.is_empty() {
                    return Ok(None);
                }
                ranked.sort_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then_with(|| b.1.cmp(&a.1))
                        .then_with(|| a.2.cmp(&b.2))
                });

                if self.record_trace && ranked.len() > 1 {
                    let (w_decl, w_lit, w_idx) = ranked[0];
                    self.trace.push(TraceEvent {
                        kind: "ltm",
                        rule: "<ltm>".to_string(),
                        depth,
                        offset: state.pos,
                        end: state.pos + w_decl,
                        detail: format!(
                            "branch #{} won (decl={}, lit={}) over {} alt(s)",
                            w_idx,
                            w_decl,
                            w_lit,
                            ranked.len() - 1
                        ),
                        captures: state.captures.clone(),
                    });
                }

                for (rank_pos, &(_, _, bi)) in ranked.iter().enumerate() {
                    if rank_pos > 0 && self.record_trace {
                        self.trace.push(TraceEvent {
                            kind: "backtrack",
                            rule: "<ltm>".to_string(),
                            depth,
                            offset: state.pos,
                            end: state.pos,
                            detail: format!("try branch #{}", bi),
                            captures: state.captures.clone(),
                        });
                    }
                    let mut body_matched = false;
                    let done = self.match_with_k(
                        &branches[bi],
                        state.clone(),
                        depth,
                        &mut |eng, mid| {
                            body_matched = true;
                            k(eng, mid)
                        },
                    )?;
                    if let Some(res) = done {
                        return Ok(Some(res));
                    }
                    if self.flags.ratchet && body_matched {
                        return Ok(None);
                    }
                }
                Ok(None)
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
            } => self.match_quant_with_k(
                body,
                *min,
                *max,
                *mode,
                sep.as_deref(),
                *trailing_sep,
                state,
                depth,
                k,
            ),
            other => {
                let Some(mid) = self.match_node(other, state, depth)? else {
                    return Ok(None);
                };
                k(self, mid)
            }
        }
    }

    /// Probes the Raku S05 declarative prefix of `node` starting at `pos`
    /// without recording trace events, returning the best reachable
    /// `(end_pos, LtmScore)` before any frugal/lazy quantifier boundary.
    fn probe_declarative_prefix(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        score: LtmScore,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::Empty => Ok(Some((pos, score))),
            RxNode::Anchor(anchor) => {
                if self.check_anchor(*anchor, pos) {
                    Ok(Some((pos, score)))
                } else {
                    Ok(None)
                }
            }
            RxNode::Literal(lit) => match self.match_literal(lit, MatchState::at(pos))? {
                Some(next) => {
                    let consumed = next.pos - pos;
                    let mut next_score = score;
                    next_score.decl_len += consumed;
                    if next_score.still_lit {
                        next_score.lit_prefix += consumed;
                    }
                    Ok(Some((next.pos, next_score)))
                }
                None => Ok(None),
            },
            RxNode::AnyChar | RxNode::Builtin(_) | RxNode::NegBuiltin(_) | RxNode::Class(_) => {
                match self.match_node(node, MatchState::at(pos), depth)? {
                    Some(next) => {
                        let consumed = next.pos - pos;
                        Ok(Some((
                            next.pos,
                            LtmScore {
                                decl_len: score.decl_len + consumed,
                                lit_prefix: score.lit_prefix,
                                still_lit: false,
                            },
                        )))
                    }
                    None => Ok(None),
                }
            }
            RxNode::PosCapture(inner) | RxNode::NamedCapture(_, inner) => {
                self.probe_declarative_prefix(inner, pos, depth, score)
            }
            RxNode::Seq(items) => self.probe_seq_declarative(items, 0, pos, depth, score),
            RxNode::AltLongest(branches) | RxNode::AltOrdered(branches) => {
                let mut best: Option<(usize, LtmScore)> = None;
                for b in branches {
                    if let Some(cand) = self.probe_declarative_prefix(b, pos, depth, score)? {
                        let better = match best {
                            None => true,
                            Some((_, cur)) => cand.1.key() > cur.key(),
                        };
                        if better {
                            best = Some(cand);
                        }
                    }
                }
                Ok(best)
            }
            RxNode::Quant {
                mode: QuantMode::Lazy,
                ..
            } => {
                // Raku S05: frugal/lazy quantifiers end the declarative prefix.
                Ok(Some((pos, score)))
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
            } => {
                let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                    && sep.is_none()
                    && *max == Some(*min);
                let mut best: Option<(usize, LtmScore)> = None;
                let _ = self.match_quant_with_k(
                    body,
                    *min,
                    *max,
                    *mode,
                    sep.as_deref(),
                    *trailing_sep,
                    MatchState::at(pos),
                    depth,
                    &mut |_, mid| {
                        let consumed = mid.pos - pos;
                        let cand_score = LtmScore {
                            decl_len: score.decl_len + consumed,
                            lit_prefix: if score.still_lit && is_fixed_lit {
                                score.lit_prefix + consumed
                            } else {
                                score.lit_prefix
                            },
                            still_lit: score.still_lit && is_fixed_lit,
                        };
                        if best.is_none_or(|(_, cur)| cand_score.key() > cur.key()) {
                            best = Some((mid.pos, cand_score));
                        }
                        Ok(None)
                    },
                )?;
                Ok(best)
            }
            RxNode::Subrule(rule_name) => {
                if depth >= MAX_RULE_DEPTH {
                    return Err(RegexRuntimeError::MaxDepthExceeded);
                }
                let Some(prog) = self.grammar.get(rule_name).cloned() else {
                    return Err(RegexRuntimeError::MissingRule(rule_name.clone()));
                };
                let prev_flags = self.flags;
                self.flags = prog.flags;
                let res = self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                self.flags = prev_flags;
                res
            }
        }
    }

    fn probe_seq_declarative(
        &mut self,
        items: &[RxNode],
        idx: usize,
        pos: usize,
        depth: usize,
        score: LtmScore,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        if idx >= items.len() {
            return Ok(Some((pos, score)));
        }
        match &items[idx] {
            RxNode::Quant {
                mode: QuantMode::Lazy,
                ..
            } => Ok(Some((pos, score))),
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
            } => {
                let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                    && sep.is_none()
                    && *max == Some(*min);
                let mut best: Option<(usize, LtmScore)> = None;
                let _ = self.match_quant_with_k(
                    body,
                    *min,
                    *max,
                    *mode,
                    sep.as_deref(),
                    *trailing_sep,
                    MatchState::at(pos),
                    depth,
                    &mut |eng, mid| {
                        let consumed = mid.pos - pos;
                        let mid_score = LtmScore {
                            decl_len: score.decl_len + consumed,
                            lit_prefix: if score.still_lit && is_fixed_lit {
                                score.lit_prefix + consumed
                            } else {
                                score.lit_prefix
                            },
                            still_lit: score.still_lit && is_fixed_lit,
                        };
                        if let Some(done) =
                            eng.probe_seq_declarative(items, idx + 1, mid.pos, depth, mid_score)?
                        {
                            if best.is_none_or(|(_, cur)| done.1.key() > cur.key()) {
                                best = Some(done);
                            }
                        }
                        Ok(None)
                    },
                )?;
                Ok(best)
            }
            other => {
                let Some((mid_pos, mid_score)) =
                    self.probe_declarative_prefix(other, pos, depth, score)?
                else {
                    return Ok(None);
                };
                self.probe_seq_declarative(items, idx + 1, mid_pos, depth, mid_score)
            }
        }
    }

    fn match_seq_with_k(
        &mut self,
        items: &[RxNode],
        idx: usize,
        state: MatchState,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, MatchState) -> Result<Option<MatchState>, RegexRuntimeError>,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        if idx >= items.len() {
            return k(self, state);
        }
        self.match_with_k(&items[idx], state, depth, &mut |eng, mid| {
            eng.match_seq_with_k(items, idx + 1, mid, depth, k)
        })
    }

    fn is_simple_atomic(node: &RxNode) -> bool {
        matches!(
            node,
            RxNode::Empty
                | RxNode::Literal(_)
                | RxNode::AnyChar
                | RxNode::Anchor(_)
                | RxNode::Builtin(_)
                | RxNode::NegBuiltin(_)
                | RxNode::Class(_)
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn match_quant_with_k(
        &mut self,
        body: &RxNode,
        min: usize,
        max: Option<usize>,
        mode: QuantMode,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        state: MatchState,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, MatchState) -> Result<Option<MatchState>, RegexRuntimeError>,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        // Fast iterative path when `body` (and any `sep`) are deterministic atoms
        // (zero Rust call-stack growth even on 100k-char strings, and true O(1)
        // lazy evaluation for `.*?` / `.+?`).
        if Self::is_simple_atomic(body) && sep.is_none_or(Self::is_simple_atomic) {
            if mode == QuantMode::Lazy {
                let mut cur = state;
                let mut count = 0usize;
                loop {
                    if count >= min {
                        if let Some(done) = self.match_quant_finish_k(
                            cur.clone(),
                            count,
                            sep,
                            trailing_sep,
                            depth,
                            k,
                        )? {
                            return Ok(Some(done));
                        }
                    }
                    if max.is_some_and(|m| count >= m) {
                        return Ok(None);
                    }
                    let step_state = if count > 0 {
                        if let Some(sep_node) = sep {
                            match self.match_node(sep_node, cur, depth)? {
                                Some(after_sep) => after_sep,
                                None => return Ok(None),
                            }
                        } else {
                            cur
                        }
                    } else {
                        cur
                    };
                    let prev_pos = step_state.pos;
                    let Some(next) = self.match_node(body, step_state, depth)? else {
                        return Ok(None);
                    };
                    count += 1;
                    if next.pos == prev_pos && count >= min {
                        return self.match_quant_finish_k(
                            next,
                            count,
                            sep,
                            trailing_sep,
                            depth,
                            k,
                        );
                    }
                    cur = next;
                }
            }

            let mut states: Vec<MatchState> = vec![state];
            let mut count = 0usize;
            loop {
                if max.is_some_and(|m| count >= m) {
                    break;
                }
                let cur = states.last().unwrap().clone();
                let step_state = if count > 0 {
                    if let Some(sep_node) = sep {
                        match self.match_node(sep_node, cur, depth)? {
                            Some(after_sep) => after_sep,
                            None => break,
                        }
                    } else {
                        cur
                    }
                } else {
                    cur
                };
                let prev_pos = step_state.pos;
                let Some(next) = self.match_node(body, step_state, depth)? else {
                    break;
                };
                let progressed = next.pos > prev_pos;
                count += 1;
                states.push(next);
                if !progressed && count >= min {
                    break;
                }
            }
            if count < min {
                return Ok(None);
            }
            return match mode {
                QuantMode::Ratchet => {
                    let last = states.pop().unwrap();
                    self.match_quant_finish_k(last, count, sep, trailing_sep, depth, k)
                }
                QuantMode::Greedy => {
                    for idx in (min..states.len()).rev() {
                        if idx < states.len() - 1 && self.record_trace {
                            self.trace.push(TraceEvent {
                                kind: "backtrack",
                                rule: "<quant>".to_string(),
                                depth,
                                offset: states[idx].pos,
                                end: states[idx].pos,
                                detail: format!("count={}", idx),
                                captures: states[idx].captures.clone(),
                            });
                        }
                        if let Some(done) = self.match_quant_finish_k(
                            states[idx].clone(),
                            idx,
                            sep,
                            trailing_sep,
                            depth,
                            k,
                        )? {
                            return Ok(Some(done));
                        }
                    }
                    Ok(None)
                }
                QuantMode::Lazy => unreachable!(),
            };
        }

        // General CPS quantifier for compound bodies (alternations, captures,
        // sequences, nested quantifiers): backtracks seamlessly inside `body`.
        match mode {
            QuantMode::Ratchet => {
                let mut cur = state;
                let mut count = 0usize;
                loop {
                    if max.is_some_and(|m| count >= m) {
                        break;
                    }
                    let step_state = if count > 0 {
                        if let Some(sep_node) = sep {
                            match self.match_node(sep_node, cur.clone(), depth)? {
                                Some(after_sep) => after_sep,
                                None => break,
                            }
                        } else {
                            cur.clone()
                        }
                    } else {
                        cur.clone()
                    };
                    let prev_pos = step_state.pos;
                    let Some(next) = self.match_node(body, step_state, depth)? else {
                        break;
                    };
                    count += 1;
                    cur = next;
                    if cur.pos == prev_pos && count >= min {
                        break;
                    }
                }
                if count < min {
                    return Ok(None);
                }
                self.match_quant_finish_k(cur, count, sep, trailing_sep, depth, k)
            }
            QuantMode::Lazy => self.match_quant_compound_lazy(
                body,
                0,
                min,
                max,
                sep,
                trailing_sep,
                state,
                depth,
                k,
            ),
            QuantMode::Greedy => self.match_quant_compound_greedy(
                body,
                0,
                min,
                max,
                sep,
                trailing_sep,
                state,
                depth,
                k,
            ),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn match_quant_compound_lazy(
        &mut self,
        body: &RxNode,
        count: usize,
        min: usize,
        max: Option<usize>,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        state: MatchState,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, MatchState) -> Result<Option<MatchState>, RegexRuntimeError>,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        self.tick()?;
        if count >= min {
            if let Some(done) =
                self.match_quant_finish_k(state.clone(), count, sep, trailing_sep, depth, k)?
            {
                return Ok(Some(done));
            }
        }
        if max.is_some_and(|m| count >= m) || count >= MAX_RULE_DEPTH * 4 {
            return Ok(None);
        }
        let prev_pos = state.pos;
        if count > 0 {
            if let Some(sep_node) = sep {
                return self.match_with_k(sep_node, state, depth, &mut |eng, after_sep| {
                    eng.match_with_k(body, after_sep, depth, &mut |eng2, next| {
                        if next.pos == prev_pos && count + 1 >= min {
                            return eng2.match_quant_finish_k(
                                next,
                                count + 1,
                                sep,
                                trailing_sep,
                                depth,
                                k,
                            );
                        }
                        eng2.match_quant_compound_lazy(
                            body,
                            count + 1,
                            min,
                            max,
                            sep,
                            trailing_sep,
                            next,
                            depth,
                            k,
                        )
                    })
                });
            }
        }
        self.match_with_k(body, state, depth, &mut |eng, next| {
            if next.pos == prev_pos && count + 1 >= min {
                return eng.match_quant_finish_k(next, count + 1, sep, trailing_sep, depth, k);
            }
            eng.match_quant_compound_lazy(
                body,
                count + 1,
                min,
                max,
                sep,
                trailing_sep,
                next,
                depth,
                k,
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn match_quant_compound_greedy(
        &mut self,
        body: &RxNode,
        count: usize,
        min: usize,
        max: Option<usize>,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        state: MatchState,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, MatchState) -> Result<Option<MatchState>, RegexRuntimeError>,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        self.tick()?;
        if max.is_none_or(|m| count < m) && count < MAX_RULE_DEPTH * 4 {
            let prev_pos = state.pos;
            let extended = if count > 0 {
                if let Some(sep_node) = sep {
                    self.match_with_k(sep_node, state.clone(), depth, &mut |eng, after_sep| {
                        eng.match_with_k(body, after_sep, depth, &mut |eng2, next| {
                            if next.pos == prev_pos && count + 1 >= min {
                                return eng2.match_quant_finish_k(
                                    next,
                                    count + 1,
                                    sep,
                                    trailing_sep,
                                    depth,
                                    k,
                                );
                            }
                            eng2.match_quant_compound_greedy(
                                body,
                                count + 1,
                                min,
                                max,
                                sep,
                                trailing_sep,
                                next,
                                depth,
                                k,
                            )
                        })
                    })?
                } else {
                    self.match_with_k(body, state.clone(), depth, &mut |eng, next| {
                        if next.pos == prev_pos && count + 1 >= min {
                            return eng.match_quant_finish_k(
                                next,
                                count + 1,
                                sep,
                                trailing_sep,
                                depth,
                                k,
                            );
                        }
                        eng.match_quant_compound_greedy(
                            body,
                            count + 1,
                            min,
                            max,
                            sep,
                            trailing_sep,
                            next,
                            depth,
                            k,
                        )
                    })?
                }
            } else {
                self.match_with_k(body, state.clone(), depth, &mut |eng, next| {
                    if next.pos == prev_pos && count + 1 >= min {
                        return eng.match_quant_finish_k(
                            next,
                            count + 1,
                            sep,
                            trailing_sep,
                            depth,
                            k,
                        );
                    }
                    eng.match_quant_compound_greedy(
                        body,
                        count + 1,
                        min,
                        max,
                        sep,
                        trailing_sep,
                        next,
                        depth,
                        k,
                    )
                })?
            };
            if let Some(done) = extended {
                return Ok(Some(done));
            }
        }
        if count >= min {
            return self.match_quant_finish_k(state, count, sep, trailing_sep, depth, k);
        }
        Ok(None)
    }

    fn match_quant_finish_k(
        &mut self,
        st: MatchState,
        matched_count: usize,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, MatchState) -> Result<Option<MatchState>, RegexRuntimeError>,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        if trailing_sep && matched_count > 0 {
            if let Some(sep_node) = sep {
                if let Some(done) = self.match_with_k(sep_node, st.clone(), depth, k)? {
                    return Ok(Some(done));
                }
            }
        }
        k(self, st)
    }

    fn match_literal(
        &self,
        lit: &str,
        mut state: MatchState,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        let rest = &self.input[state.pos..];
        if !self.flags.ignore_case {
            if rest.starts_with(lit) {
                state.pos += lit.len();
                Ok(Some(state))
            } else {
                Ok(None)
            }
        } else {
            let mut r_chars = rest.chars();
            let mut consumed = 0usize;
            for lc in lit.chars() {
                let Some(rc) = r_chars.next() else {
                    return Ok(None);
                };
                if !eq_char(rc, lc, true) {
                    return Ok(None);
                }
                consumed += rc.len_utf8();
            }
            state.pos += consumed;
            Ok(Some(state))
        }
    }

    fn check_anchor(&self, anchor: Anchor, pos: usize) -> bool {
        match anchor {
            Anchor::StartOfString => pos == 0,
            Anchor::EndOfString => pos == self.input.len(),
            Anchor::StartOfLine => {
                pos == 0 || self.input.as_bytes()[pos - 1] == b'\n'
            }
            Anchor::EndOfLine => {
                pos == self.input.len() || self.input.as_bytes()[pos] == b'\n'
            }
            Anchor::WordBoundary => {
                let before = self.input[..pos].chars().next_back().is_some_and(is_word_char);
                let after = self.input[pos..].chars().next().is_some_and(is_word_char);
                before != after
            }
        }
    }

    fn match_builtin(
        &mut self,
        cls: BuiltinClass,
        mut state: MatchState,
    ) -> Result<Option<MatchState>, RegexRuntimeError> {
        let input = self.input;
        match cls {
            BuiltinClass::Ws => {
                let before_word = input[..state.pos]
                    .chars()
                    .next_back()
                    .is_some_and(is_word_char);
                let after_word = input[state.pos..]
                    .chars()
                    .next()
                    .is_some_and(is_word_char);
                // Raku `<ws>`: fails between two adjacent word characters without whitespace;
                // otherwise consumes `\s*`.
                if before_word && after_word {
                    return Ok(None);
                }
                let mut cur = state.pos;
                let mut scanned = 0usize;
                for ch in input[cur..].chars() {
                    if ch.is_whitespace() {
                        cur += ch.len_utf8();
                        scanned += 1;
                        if scanned & 63 == 0 {
                            self.tick()?;
                        }
                    } else {
                        break;
                    }
                }
                state.pos = cur;
                Ok(Some(state))
            }
            BuiltinClass::Ident => {
                let mut chars = input[state.pos..].chars();
                let Some(first) = chars.next() else {
                    return Ok(None);
                };
                if !(first.is_alphabetic() || first == '_') {
                    return Ok(None);
                }
                let mut cur = state.pos + first.len_utf8();
                let mut scanned = 1usize;
                for ch in chars {
                    if ch.is_alphanumeric() || ch == '_' {
                        cur += ch.len_utf8();
                        scanned += 1;
                        if scanned & 63 == 0 {
                            self.tick()?;
                        }
                    } else {
                        break;
                    }
                }
                state.pos = cur;
                Ok(Some(state))
            }
            other => {
                let Some(ch) = input[state.pos..].chars().next() else {
                    return Ok(None);
                };
                if other.matches_char(ch) {
                    state.pos += ch.len_utf8();
                    Ok(Some(state))
                } else {
                    Ok(None)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raku_regex_features_separators_classes_and_captures() {
        let rx = RegexProgram::compile(
            "$<key>=<ident> '=' $<nums>=[ [ <digit>+ ]+ %% ',' ]",
            RegexFlags {
                sigspace: true,
                ..Default::default()
            },
        )
        .expect("compile raku regex");
        let mut budget = 100_000;
        let m = rx
            .find_first("  ports = 80, 443, 8080,  ", &mut budget)
            .unwrap()
            .expect("should match");
        assert_eq!(m.captures.get("key").map(String::as_str), Some("ports"));
        assert_eq!(
            m.captures.get("nums").map(String::as_str),
            Some("80, 443, 8080,  ")
        );
    }

    #[test]
    fn redos_pattern_halts_cleanly_at_step_budget() {
        let evil = RegexProgram::compile(
            "'a'* 'a'* 'a'* 'a'* 'a'* 'b'",
            RegexFlags::default(),
        )
        .unwrap();
        let mut budget = 5_000;
        let err = evil
            .find_first("aaaaaaaaaaaaaaaaaaaaaaaaaaac", &mut budget)
            .expect_err("pathological backtracking must hit step budget");
        assert_eq!(err, RegexRuntimeError::StepBudgetExceeded);
    }

    #[test]
    fn static_left_recursion_check_catches_cycle() {
        let mut g = BTreeMap::new();
        g.insert(
            "expr".to_string(),
            Arc::new(RegexProgram::compile("<expr> '+' <digit>", RegexFlags::default()).unwrap()),
        );
        let err = check_grammar_left_recursion(&g).expect_err("must reject left recursion");
        assert!(matches!(err, RegexRuntimeError::LeftRecursion(_)));
    }

    #[test]
    fn round_5_regex_capture_backtracking_lazy_perf_case_range_and_depth_cap() {
        // 1. Named & positional captures backtrack across suffix `'s'` / `'0'`.
        let rx_named = RegexProgram::compile("$<stem>=<alpha>+ 's'", RegexFlags::default()).unwrap();
        let mut budget = 10_000;
        let m = rx_named.find_first("cats", &mut budget).unwrap().expect("must backtrack inside named capture");
        assert_eq!(m.captures.get("stem").map(String::as_str), Some("cat"));

        let rx_pos = RegexProgram::compile("(<digit>+) '0'", RegexFlags::default()).unwrap();
        let m2 = rx_pos.find_first("100", &mut budget).unwrap().expect("must backtrack inside pos capture");
        assert_eq!(m2.pos, vec!["10".to_string()]);

        // 2. Quantified group backtracks inside alternation (`('ab' | 'a')+ 'b'` on `"ab"`).
        let rx_grp = RegexProgram::compile("['ab' | 'a']+ 'b'", RegexFlags::default()).unwrap();
        let m3 = rx_grp.find_first("ab", &mut budget).unwrap().expect("must backtrack inside quantified group");
        assert_eq!(m3.text, "ab");

        // 3. True lazy quantifier finishes in O(1) steps on a 50k string.
        let rx_lazy = RegexProgram::compile(".*? 'x'", RegexFlags::default()).unwrap();
        let mut big = String::from("x");
        big.push_str(&"a".repeat(50_000));
        let mut tight_budget = 200;
        let m4 = rx_lazy.find_first(&big, &mut tight_budget).unwrap().expect("lazy .*? must match immediately");
        assert_eq!(m4.text, "x");

        // 4. Case-insensitive `:i` cross-case range `<[Z..a]>` and Unicode folding.
        let rx_ci = RegexProgram::compile("<[Z..a]>", RegexFlags { ignore_case: true, ..Default::default() }).unwrap();
        assert!(rx_ci.find_first("A", &mut budget).unwrap().is_some());
        assert!(rx_ci.find_first("z", &mut budget).unwrap().is_some());

        // 5. Deeply nested groups fail cleanly at compile time (no stack overflow).
        let deep = format!("{}{}", "(".repeat(100), ")".repeat(100));
        assert!(RegexProgram::compile(&deep, RegexFlags::default()).is_err());
    }

    #[test]
    fn raku_s05_ltm_longest_token_literal_specificity_declarative_prefix_and_ratchet() {
        let mut budget = 100_000;

        // 1. `|` (LTM) picks longest match `'ab'`, whereas `||` (ordered) picks `'a'`.
        let rx_ltm = RegexProgram::compile("'a' | 'ab'", RegexFlags::default()).unwrap();
        let rx_ord = RegexProgram::compile("'a' || 'ab'", RegexFlags::default()).unwrap();
        assert_eq!(rx_ltm.find_first("ab", &mut budget).unwrap().unwrap().text, "ab");
        assert_eq!(rx_ord.find_first("ab", &mut budget).unwrap().unwrap().text, "a");

        // 2. Literal specificity tie-break: exact literal `'ifdef'` beats `<ident>` and
        //    `'if' <alpha>+` on equal-length matches regardless of branch order.
        let rx_spec =
            RegexProgram::compile("$<id>=<ident> | $<kw>='ifdef'", RegexFlags::default()).unwrap();
        let m_spec = rx_spec.find_first("ifdef", &mut budget).unwrap().unwrap();
        assert_eq!(m_spec.captures.get("kw").map(String::as_str), Some("ifdef"));
        assert!(!m_spec.captures.contains_key("id"));

        let rx_partial_lit = RegexProgram::compile(
            "$<gen>=['if' <alpha>+] | $<exact>='ifdef'",
            RegexFlags::default(),
        )
        .unwrap();
        let m_part = rx_partial_lit
            .find_first("ifdef", &mut budget)
            .unwrap()
            .unwrap();
        assert_eq!(
            m_part.captures.get("exact").map(String::as_str),
            Some("ifdef")
        );

        // 3. Declarative prefix stops at frugal/lazy quantifier `.+?`:
        //    `'abcd'` (decl=4, lit=4) beats `'a' .+? 'z'` (decl=1, lit=1) on `"abcdz"`.
        let rx_decl =
            RegexProgram::compile("'a' .+? 'z' | 'abcd'", RegexFlags::default()).unwrap();
        let m_decl = rx_decl.find_first("abcdz", &mut budget).unwrap().unwrap();
        assert_eq!(m_decl.text, "abcd");

        // 4. Grammar subrule LTM specificity: `<kw>` ('return') beats `<id>` (<alpha>+)
        //    even when `<id>` is declared first.
        let mut g = BTreeMap::new();
        g.insert(
            "id".to_string(),
            Arc::new(RegexProgram::compile("<alpha>+", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "kw".to_string(),
            Arc::new(RegexProgram::compile("'return'", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("^ [ <id> | <kw> ] $", RegexFlags::default()).unwrap()),
        );
        let (node, events) = parse_grammar(&g, "top", "return", &mut budget, true).unwrap();
        let root = node.expect("grammar must match");
        assert_eq!(root.children.len(), 1);
        assert_eq!(root.children[0].rule, "kw");
        assert!(
            events.iter().any(|ev| ev.kind == "ltm"),
            "trace must record LTM decision event"
        );

        // 5. CPS continuation backtracking vs `:r` ratchet cut on LTM `|`.
        let rx_bt = RegexProgram::compile("[ 'a' | 'ab' ] 'b'", RegexFlags::default()).unwrap();
        assert_eq!(rx_bt.find_first("ab", &mut budget).unwrap().unwrap().text, "ab");

        let rx_ratchet = RegexProgram::compile(
            "[ 'a' | 'ab' ] 'b'",
            RegexFlags {
                ratchet: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(
            rx_ratchet.find_first("ab", &mut budget).unwrap().is_none(),
            ":r ratchet must not backtrack out of LTM winner `'ab'`"
        );

        // 6. Deepest-offset failure diagnostic and live trace captures.
        let mut g_fail = BTreeMap::new();
        g_fail.insert(
            "pair".to_string(),
            Arc::new(
                RegexProgram::compile(
                    "$<k>=<ident> '=' $<v>=<digit>+",
                    RegexFlags {
                        sigspace: true,
                        ..Default::default()
                    },
                )
                .unwrap(),
            ),
        );
        g_fail.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("^ <pair> $", RegexFlags::default()).unwrap()),
        );
        let (ok_node, ok_events) =
            parse_grammar(&g_fail, "top", "port = 8080", &mut budget, true).unwrap();
        assert!(ok_node.is_some());
        let pair_match = ok_events
            .iter()
            .find(|e| e.kind == "match" && e.rule == "pair")
            .expect("pair match event");
        assert_eq!(pair_match.captures.get("k").map(String::as_str), Some("port"));
        assert_eq!(pair_match.captures.get("v").map(String::as_str), Some("8080"));

        let (fail_node, fail_events) =
            parse_grammar(&g_fail, "top", "port = abc", &mut budget, true).unwrap();
        assert!(fail_node.is_none());
        let pair_fail = fail_events
            .iter()
            .find(|e| e.kind == "fail" && e.rule == "pair")
            .expect("pair fail event");
        assert_eq!(pair_fail.end, 7, "must pinpoint byte 7 where <digit> failed");
        assert!(
            pair_fail.detail.contains("<digit>"),
            "expected <digit> in failure detail, got: {}",
            pair_fail.detail
        );
    }
}
