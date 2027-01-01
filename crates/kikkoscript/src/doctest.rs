//! Built-in zero-dependency documentation testing (`doctest`) for KikkoScript.
//!
//! Extracts and executes fenced ```` ```kk ```` / ```` ```kikkoscript ````
//! code blocks from:
//! - Standalone Markdown files (e.g., `kk test docs/learn-kikkoscript-in-y-minutes.md`), and
//! - `;;;` / `;;;;` doc-comment blocks inside `.kk` source files (running each
//!   doc-test against the definitions declared in that `.kk` file; `;` and `;;`
//!   are regular non-doc comments following Lisp convention).
//!
//! Supported Rustdoc-style fence attributes (comma- or space-separated):
//! - ```` ```kk ```` — type-check and execute in a fresh prelude session.
//! - ```` ```kk,no_run ```` — statically type-check only (skip runtime execution).
//! - ```` ```kk,compile_fail ```` — expect static compilation / type-checking to fail.
//! - ```` ```kk,should_fail ```` — expect either compilation or runtime execution to fail.
//! - ```` ```kk,ignore ```` — skip this snippet cleanly (reported as `ignored`).

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt::Write as _;

use crate::{
    common::{effect::Effect as RaisedEffect, Closure, Data, Source},
    kernel::{Choice, Show, Write},
    prelude::{compile_with_prelude_checked, typecheck_with_prelude},
    vm::fiber::{Fiber, ResumeSignal, Step},
};

/// Default VM step budget per doctest to prevent runaway loops in docs.
pub const DOCTEST_STEP_BUDGET: usize = 5_000_000;
/// Default VM call-frame limit per doctest.
pub const DOCTEST_MAX_FRAMES: usize = 1024;

/// Execution & checking attributes parsed from a Markdown fence info string.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DocTestMode {
    /// Skip checking and execution (`ignore`).
    pub ignore: bool,
    /// Statically check only; do not execute (`no_run` / `no-run`).
    pub no_run: bool,
    /// Expect static type-checking / compilation to fail (`compile_fail` / `compile-fail`).
    pub compile_fail: bool,
    /// Expect either compilation or runtime execution to fail (`should_fail` / `should-fail`).
    pub should_fail: bool,
}

/// A single extracted KikkoScript documentation test snippet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocTest {
    /// 1-based line number of the opening code fence in the originating file.
    pub line: usize,
    /// Extracted KikkoScript source code inside the fenced block.
    pub code: String,
    /// Parsed fence execution/typecheck modifiers.
    pub mode: DocTestMode,
}

/// Execution status of a single documentation test.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DocTestOutcome {
    Passed,
    Ignored,
    Failed(String),
}

/// Result of running a single extracted documentation test.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocTestResult {
    /// Human-readable case label (e.g., `docs/tour.md (doctest line 42)`).
    pub name: String,
    /// 1-based line number of the opening fence.
    pub line: usize,
    /// Pass / Ignore / Fail outcome.
    pub outcome: DocTestOutcome,
}

impl DocTestResult {
    pub fn is_passed(&self) -> bool {
        matches!(self.outcome, DocTestOutcome::Passed)
    }

    pub fn is_ignored(&self) -> bool {
        matches!(self.outcome, DocTestOutcome::Ignored)
    }

    pub fn is_failed(&self) -> bool {
        matches!(self.outcome, DocTestOutcome::Failed(_))
    }

    pub fn failure_detail(&self) -> Option<&str> {
        match &self.outcome {
            DocTestOutcome::Failed(detail) => Some(detail.as_str()),
            _ => None,
        }
    }
}

/// Parses a Markdown fenced code block info string (e.g. `kk,no_run`).
/// Returns `None` if the block is not a KikkoScript (`kk` / `kikkoscript`) fence.
fn parse_fence_info(info: &str) -> Option<DocTestMode> {
    let mut parts = info
        .trim()
        .split(|c: char| c == ',' || c.is_ascii_whitespace())
        .filter(|tok| !tok.is_empty());

    let lang = parts.next()?;
    if !lang.eq_ignore_ascii_case("kk") && !lang.eq_ignore_ascii_case("kikkoscript") {
        return None;
    }

    let mut mode = DocTestMode::default();
    for attr in parts {
        match attr.to_ascii_lowercase().as_str() {
            "ignore" => mode.ignore = true,
            "no_run" | "no-run" => mode.no_run = true,
            "compile_fail" | "compile-fail" => mode.compile_fail = true,
            "should_fail" | "should-fail" | "should_panic" | "should-panic" => {
                mode.should_fail = true;
            }
            _ => {}
        }
    }
    Some(mode)
}

/// Inspects a trimmed line to see if it starts a CommonMark code fence (` ``` ` or `~~~`).
/// Returns `(fence_char, fence_len, info_string)`.
fn parse_opening_fence(trimmed: &str) -> Option<(char, usize, &str)> {
    let first = trimmed.chars().next()?;
    if first != '`' && first != '~' {
        return None;
    }
    let fence_len = trimmed.chars().take_while(|&c| c == first).count();
    if fence_len < 3 {
        return None;
    }
    let info = &trimmed[fence_len..];
    // Per CommonMark, backtick fence info strings cannot contain backticks.
    if first == '`' && info.contains('`') {
        return None;
    }
    Some((first, fence_len, info))
}

/// Returns `true` if `trimmed` is a valid closing fence for `(fence_char, fence_len)`.
fn is_closing_fence(trimmed: &str, fence_char: char, min_len: usize) -> bool {
    let count = trimmed.chars().take_while(|&c| c == fence_char).count();
    count >= min_len && trimmed[count..].trim().is_empty()
}

/// Strips up to `max_strip` leading whitespace characters (preserving relative indentation).
fn strip_leading_indent(line: &str, max_strip: usize) -> &str {
    let mut byte_idx = 0;
    for (removed, (idx, ch)) in line.char_indices().enumerate() {
        if removed >= max_strip || (ch != ' ' && ch != '\t') {
            break;
        }
        byte_idx = idx + ch.len_utf8();
    }
    &line[byte_idx..]
}

/// Shared CommonMark fenced-block extractor over `(1_based_line_no, text)` pairs.
fn extract_from_numbered_lines(lines: &[(usize, &str)]) -> Vec<DocTest> {
    struct ActiveFence {
        fence_char: char,
        fence_len: usize,
        indent: usize,
        start_line: usize,
        mode: Option<DocTestMode>,
        body: Vec<String>,
    }

    let mut out = Vec::new();
    let mut active: Option<ActiveFence> = None;

    for &(line_no, raw_line) in lines {
        let trimmed = raw_line.trim_start_matches([' ', '\t']);
        if let Some(mut fence) = active.take() {
            if is_closing_fence(trimmed, fence.fence_char, fence.fence_len) {
                if let Some(mode) = fence.mode {
                    let mut code = fence.body.join("\n");
                    if !code.is_empty() {
                        code.push('\n');
                    }
                    out.push(DocTest {
                        line: fence.start_line,
                        code,
                        mode,
                    });
                }
            } else {
                if fence.mode.is_some() {
                    fence
                        .body
                        .push(strip_leading_indent(raw_line, fence.indent).to_string());
                }
                active = Some(fence);
            }
        } else if let Some((fence_char, fence_len, info)) = parse_opening_fence(trimmed) {
            let indent = raw_line.len() - trimmed.len();
            active = Some(ActiveFence {
                fence_char,
                fence_len,
                indent,
                start_line: line_no,
                mode: parse_fence_info(info),
                body: Vec::new(),
            });
        }
    }

    out
}

/// Extracts all KikkoScript (`kk` / `kikkoscript`) fenced code blocks from a
/// Markdown document.
pub fn extract_markdown_doctests(markdown: &str) -> Vec<DocTest> {
    let numbered: Vec<(usize, &str)> = markdown
        .lines()
        .enumerate()
        .map(|(idx, line)| (idx + 1, line))
        .collect();
    extract_from_numbered_lines(&numbered)
}

/// A contiguous block of `;;;` (declaration) or `;;;;` (file/module-level)
/// doc-comment lines extracted from a `.kk` source file (skipping any appearing
/// inside multi-line strings, Raku quotes, or heredocs, and treating `;` / `;;`
/// as regular non-doc comments).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocCommentBlock {
    /// 0-based first line of the doc-comment block.
    pub start_line: usize,
    /// 0-based last line (inclusive) of the doc-comment block.
    pub end_line: usize,
    /// `true` for `;;;;` file/module-level doc headers; `false` for `;;;`
    /// declaration doc comments.
    pub is_file_doc: bool,
    /// Markdown lines with leading `;;;`/`;;;;` and at most one space stripped.
    pub lines: Vec<String>,
}

impl DocCommentBlock {
    /// Joins the stripped doc lines into trimmed Markdown prose.
    pub fn to_markdown(&self) -> String {
        self.lines.join("\n").trim().to_string()
    }
}

/// Extracts every contiguous `;;;` (declaration) and `;;;;` (file/module)
/// doc-comment block inside a `.kk` source file, leaving `;` and `;;` as
/// ordinary non-doc comments and skipping any doc-comment lookalikes inside
/// multi-line strings (`"..."`, `"""..."""`, `'...'`, `'''...'''`),
/// ad-hoc `/regex/` literals, and `grammar` rule bodies via the shared lexer scanners.
pub fn extract_kk_doc_blocks(source: &str) -> Vec<DocCommentBlock> {
    use crate::compiler::lex::{
        scan_ad_hoc_regex_span, scan_double_quoted_string_end,
        scan_grammar_rule_body_end, scan_single_quoted_string_end,
    };

    let mut out = Vec::new();
    let mut block_start: Option<usize> = None;
    let mut block_is_file: bool = false;
    let mut block_lines: Vec<String> = Vec::new();
    let bytes = source.as_bytes();
    let mut line_no = 0usize; // 0-based line index
    let mut pos = 0usize;
    let mut grammar_depth = 0usize;
    let mut pending_grammar_do = false;

    while pos < bytes.len() {
        let line_start = pos;
        let (line_end, next_pos) = match source[line_start..].find('\n') {
            Some(off) => (line_start + off, line_start + off + 1),
            None => (bytes.len(), bytes.len()),
        };
        let raw_line = source[line_start..line_end]
            .strip_suffix('\r')
            .unwrap_or(&source[line_start..line_end]);
        let trimmed = raw_line.trim_start_matches([' ', '\t']);

        let doc_line = if trimmed.starts_with(";;;;") && !trimmed.starts_with(";;;;;") {
            let after = &trimmed[4..];
            Some((true, after.strip_prefix(' ').unwrap_or(after)))
        } else if trimmed.starts_with(";;;") && !trimmed.starts_with(";;;;") {
            let after = &trimmed[3..];
            Some((false, after.strip_prefix(' ').unwrap_or(after)))
        } else {
            None
        };

        if let Some((is_file, stripped)) = doc_line {
            if let Some(start_line) = block_start {
                if block_is_file != is_file {
                    let end_line = start_line + block_lines.len().saturating_sub(1);
                    out.push(DocCommentBlock {
                        start_line,
                        end_line,
                        is_file_doc: block_is_file,
                        lines: core::mem::take(&mut block_lines),
                    });
                    block_start = Some(line_no);
                    block_is_file = is_file;
                }
            } else {
                block_start = Some(line_no);
                block_is_file = is_file;
            }
            block_lines.push(stripped.to_string());
            pos = next_pos;
            line_no += 1;
            continue;
        }

        if let Some(start_line) = block_start.take() {
            let end_line = start_line + block_lines.len().saturating_sub(1);
            out.push(DocCommentBlock {
                start_line,
                end_line,
                is_file_doc: block_is_file,
                lines: core::mem::take(&mut block_lines),
            });
        }

        // Scan the code line for comments, multi-line strings (`"..."`, `"""..."""`,
        // `'...'`, `'''...'''`), `/regex/` literals, and `grammar` rule bodies using
        // char-boundary-safe UTF-8 stepping so embedded `;;;` lines inside literals or
        // grammar rules are never misread.
        let mut i = line_start;
        let mut jumped_to: Option<usize> = None;
        let mut line_has_grammar_rule = false;
        while i < line_end {
            let ch = source[i..line_end].chars().next().unwrap();
            let cl = ch.len_utf8();
            if grammar_depth > 0 && line_has_grammar_rule && source[i..line_end].starts_with(":sym<")
            {
                let mut sym_end = i + 5;
                while sym_end < line_end && bytes[sym_end] != b'>' {
                    sym_end += 1;
                }
                i = if sym_end < line_end {
                    sym_end + 1
                } else {
                    sym_end
                };
                continue;
            }
            if ch == '"' {
                match scan_double_quoted_string_end(source, i, bytes.len()) {
                    Some(end_off) if end_off > line_end => {
                        jumped_to = Some(end_off);
                        break;
                    }
                    Some(end_off) => {
                        i = end_off;
                        continue;
                    }
                    None => {
                        jumped_to = Some(bytes.len());
                        break;
                    }
                }
            }
            if ch == '\'' {
                match scan_single_quoted_string_end(source, i, bytes.len()) {
                    Some(end_off) if end_off > line_end => {
                        jumped_to = Some(end_off);
                        break;
                    }
                    Some(end_off) => {
                        i = end_off;
                        continue;
                    }
                    None => {
                        jumped_to = Some(bytes.len());
                        break;
                    }
                }
            }
            if ch == '/' {
                if let Some(end_opt) = scan_ad_hoc_regex_span(source, i) {
                    match end_opt {
                        Some(end_off) if end_off > line_end => {
                            jumped_to = Some(end_off);
                            break;
                        }
                        Some(end_off) => {
                            i = end_off;
                            continue;
                        }
                        None => {
                            jumped_to = Some(bytes.len());
                            break;
                        }
                    }
                }
            }
            if ch == ';' {
                if source[i..line_end].starts_with(";;") {
                    break;
                }
                i += cl;
                continue;
            }
            if ch == '{' && grammar_depth > 0 && line_has_grammar_rule {
                match scan_grammar_rule_body_end(source, i) {
                    Some(end_off) if end_off > line_end => {
                        jumped_to = Some(end_off);
                        break;
                    }
                    Some(end_off) => {
                        i = end_off;
                        line_has_grammar_rule = false;
                        continue;
                    }
                    None => {
                        jumped_to = Some(bytes.len());
                        break;
                    }
                }
            }
            if ch.is_alphabetic() || ch == '_' {
                let word_start = i;
                let mut w_end = i + cl;
                while w_end < line_end {
                    let c = source[w_end..line_end].chars().next().unwrap();
                    if c.is_alphanumeric() || c == '_' || c == '-' {
                        w_end += c.len_utf8();
                    } else {
                        break;
                    }
                }
                let word = &source[word_start..w_end];
                match word {
                    "grammar" => pending_grammar_do = true,
                    "do" if pending_grammar_do => {
                        pending_grammar_do = false;
                        grammar_depth += 1;
                    }
                    "end" if grammar_depth > 0 && !line_has_grammar_rule => {
                        grammar_depth -= 1;
                    }
                    "token" | "rule" | "regex" if grammar_depth > 0 => {
                        line_has_grammar_rule = true;
                    }
                    _ => {}
                }
                i = w_end;
                continue;
            }
            i += cl;
        }

        if let Some(end_off) = jumped_to {
            let advance_end = match source[end_off..].find('\n') {
                Some(off) => end_off + off + 1,
                None => bytes.len(),
            };
            line_no += bytes[line_start..advance_end]
                .iter()
                .filter(|&&b| b == b'\n')
                .count();
            pos = advance_end;
        } else {
            pos = next_pos;
            line_no += 1;
        }
    }

    if let Some(start_line) = block_start {
        let end_line = start_line + block_lines.len().saturating_sub(1);
        out.push(DocCommentBlock {
            start_line,
            end_line,
            is_file_doc: block_is_file,
            lines: block_lines,
        });
    }

    out
}

/// Extracts all fenced ```` ```kk ```` documentation tests from contiguous
/// `;;;` / `;;;;` doc-comment blocks inside a `.kk` source file.
pub fn extract_kk_doc_comment_tests(source: &str) -> Vec<DocTest> {
    let mut out = Vec::new();
    for block in extract_kk_doc_blocks(source) {
        let numbered: Vec<(usize, &str)> = block
            .lines
            .iter()
            .enumerate()
            .map(|(i, line)| (block.start_line + 1 + i, line.as_str()))
            .collect();
        out.extend(extract_from_numbered_lines(&numbered));
    }
    out
}

/// Formats a rich failure message for unhandled conditions (rendering
/// structured `actual` / `expected` diffs for `:std/assertion-failed`).
pub fn format_condition_failure(effect: &RaisedEffect) -> String {
    if let Some(Data::Tuple(elems)) = effect.data() {
        if elems.len() == 2 {
            if let Data::Keyword(tag) = &elems[0] {
                if tag.as_str() == "std/assertion-failed" {
                    if let Data::Record(fields) = &elems[1] {
                        let msg = fields
                            .get("message")
                            .map(|d| d.to_string())
                            .unwrap_or_else(|| "Assertion failed".to_string());
                        if let (Some(actual), Some(expected)) =
                            (fields.get("actual"), fields.get("expected"))
                        {
                            return format!(
                                "{}\n    actual:   {}\n    expected: {}",
                                msg, actual, expected
                            );
                        }
                        return msg;
                    }
                }
            }
        }
    }
    effect.format_unhandled()
}

/// Handles standard pure/buffered effects (`Write`, `Show`, `Choice`, advisory
/// `Warning`) in a `no_std + alloc` compatible way for doctest execution.
fn handle_doctest_effect(effect: &mut RaisedEffect, out: &mut String) -> Option<Data> {
    if let Some(Write(data)) = effect.matches::<Write>() {
        let _ = write!(out, "{}", data);
        return Some(Data::Unit);
    }
    if let Some(Show(data)) = effect.matches::<Show>() {
        return Some(Data::string(format!("{}", data)));
    }
    if let Some(Choice { cond, then, other }) = effect.matches::<Choice>() {
        return Some(if cond { then } else { other });
    }
    if effect.is_warning() {
        return Some(Data::Unit);
    }
    None
}

fn compile_doctest(source: alloc::sync::Arc<Source>) -> Result<Closure, String> {
    let (closure, _) = compile_with_prelude_checked(source).map_err(|e| e.to_string())?;
    Ok(closure)
}

fn execute_doctest_closure(closure: Closure) -> Result<Data, String> {
    let mut fiber = Fiber::init(closure)
        .with_step_budget(DOCTEST_STEP_BUDGET)
        .with_max_frames(DOCTEST_MAX_FRAMES);
    let mut captured = String::new();
    let mut step = fiber.resume_signal(None).map_err(|e| e.to_string())?;
    loop {
        match step {
            Step::Done(val) => return Ok(val),
            Step::Effect(mut eff) => {
                if let Some(val) = handle_doctest_effect(&mut eff, &mut captured) {
                    step = fiber
                        .resume_signal(Some(ResumeSignal::Value(val)))
                        .map_err(|e| e.to_string())?;
                } else {
                    return Err(format_condition_failure(&eff));
                }
            }
        }
    }
}

/// Runs a single [`DocTest`], optionally preceded by `preamble` (for `;;`
/// doc-comments embedded inside a `.kk` source file so examples can reference
/// items defined in that file).
pub fn run_doctest(label: &str, test: &DocTest, preamble: Option<&str>) -> DocTestResult {
    let case_name = format!("{} (doctest line {})", label, test.line);
    if test.mode.ignore {
        return DocTestResult {
            name: case_name,
            line: test.line,
            outcome: DocTestOutcome::Ignored,
        };
    }

    let combined = match preamble {
        Some(pre) if !pre.trim().is_empty() => format!("{}\n{}", pre, test.code),
        _ => test.code.clone(),
    };
    let source = Source::named(&combined, &format!("{}:line {}", label, test.line));

    let compiled = compile_doctest(source);

    if test.mode.compile_fail {
        let outcome = match compiled {
            Err(_) => DocTestOutcome::Passed,
            Ok(_) => DocTestOutcome::Failed(
                "doctest marked `compile_fail` unexpectedly compiled and type-checked".to_string(),
            ),
        };
        return DocTestResult {
            name: case_name,
            line: test.line,
            outcome,
        };
    }

    let lambda = match compiled {
        Ok(l) => l,
        Err(err) => {
            let outcome = if test.mode.should_fail {
                DocTestOutcome::Passed
            } else {
                DocTestOutcome::Failed(err)
            };
            return DocTestResult {
                name: case_name,
                line: test.line,
                outcome,
            };
        }
    };

    if test.mode.no_run {
        let outcome = if test.mode.should_fail {
            DocTestOutcome::Failed(
                "doctest marked `no_run,should_fail` unexpectedly compiled without error"
                    .to_string(),
            )
        } else {
            DocTestOutcome::Passed
        };
        return DocTestResult {
            name: case_name,
            line: test.line,
            outcome,
        };
    }

    let outcome = match execute_doctest_closure(lambda) {
        Ok(_) if test.mode.should_fail => DocTestOutcome::Failed(
            "doctest marked `should_fail` unexpectedly succeeded without error".to_string(),
        ),
        Ok(_) => DocTestOutcome::Passed,
        Err(_) if test.mode.should_fail => DocTestOutcome::Passed,
        Err(err) => DocTestOutcome::Failed(err),
    };

    DocTestResult {
        name: case_name,
        line: test.line,
        outcome,
    }
}

/// Extracts and runs every KikkoScript doctest in a Markdown document.
pub fn run_markdown_doctests(label: &str, markdown: &str) -> Vec<DocTestResult> {
    extract_markdown_doctests(markdown)
        .iter()
        .map(|dt| run_doctest(label, dt, None))
        .collect()
}

/// Extracts and runs every `;;;` / `;;;;` doc-comment doctest inside a `.kk` source file,
/// evaluating each snippet with that file's definitions in scope.
pub fn run_kk_doctests(label: &str, source: &str) -> Vec<DocTestResult> {
    let tests = extract_kk_doc_comment_tests(source);
    if tests.is_empty() {
        return Vec::new();
    }

    // Verify the enclosing `.kk` file itself compiles before running `compile_fail`
    // or `should_fail` doctests against it, preventing false passes.
    let parent_src = Source::named(source, label);
    let hm_parent_err = typecheck_with_prelude(alloc::sync::Arc::clone(&parent_src))
        .err()
        .map(|e| e.to_string());

    tests
        .iter()
        .map(|dt| {
            if !dt.mode.ignore {
                if let Some(parent_err) = &hm_parent_err {
                    return DocTestResult {
                        name: format!("{} (doctest line {})", label, dt.line),
                        line: dt.line,
                        outcome: DocTestOutcome::Failed(format!(
                            "enclosing file `{}` failed to compile:\n{}",
                            label, parent_err
                        )),
                    };
                }
            }
            run_doctest(label, dt, Some(source))
        })
        .collect()
}

/// Discovers sorted top-level `test-*` / `test_*` binding names declared in
/// `source`, propagating any lex/read syntax error instead of silently hiding it.
pub fn try_discover_test_functions(
    source: &alloc::sync::Arc<Source>,
) -> Result<Vec<String>, crate::Syntax> {
    use crate::{
        compiler::{Lexer, Reader},
        construct::token::TokenTree,
    };
    let tokens = Lexer::lex(alloc::sync::Arc::clone(source))?;
    let tree = Reader::read(tokens)?;
    let mut names = Vec::new();
    if let TokenTree::Block(lines) = &tree.item {
        for line in lines {
            if line.item.len() >= 2 {
                if let TokenTree::Iden(name) = &line.item[0].item {
                    let is_test = name.starts_with("test-") || name.starts_with("test_");
                    let is_def = line.item[1..]
                        .iter()
                        .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="));
                    if is_test && is_def && !names.contains(name) {
                        names.push(name.clone());
                    }
                }
            }
        }
    }
    names.sort();
    Ok(names)
}

/// Discovers sorted top-level `test-*` / `test_*` binding names declared in `source`.
pub fn discover_test_functions(source: &alloc::sync::Arc<Source>) -> Vec<String> {
    try_discover_test_functions(source).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_markdown_fences_and_attributes_respecting_nesting() {
        let md = r#"
# Tour

```kk
assert-eq (1 + 1) 2
```

```rust
let ignored_rust = 1;
```

````markdown
```kk
this is inside an outer markdown fence and MUST NOT be extracted
```
````

```kk
v :: Int | String = if true do 1 else "two" end
assert (is-int v) "expected int"
```

```kk,no_run
effect Host-Db
Host-Db "ping"
```

```kk,compile_fail
1 + "bad"
```

```kk,should_fail
assert-eq 1 2
```

```kk,ignore
broken syntax (((
```
"#;

        let extracted = extract_markdown_doctests(md);
        assert_eq!(extracted.len(), 6);
        assert_eq!(extracted[0].line, 4);
        assert_eq!(extracted[0].mode, DocTestMode::default());
        assert_eq!(extracted[1].mode, DocTestMode::default());
        assert!(extracted[2].mode.no_run);
        assert!(extracted[3].mode.compile_fail);
        assert!(extracted[4].mode.should_fail);
        assert!(extracted[5].mode.ignore);

        let results = run_markdown_doctests("tour.md", md);
        assert_eq!(results.len(), 6);
        assert!(results[0].is_passed(), "{:?}", results[0]);
        assert!(results[1].is_passed(), "{:?}", results[1]);
        assert!(results[2].is_passed(), "{:?}", results[2]);
        assert!(results[3].is_passed(), "{:?}", results[3]);
        assert!(results[4].is_passed(), "{:?}", results[4]);
        assert!(results[5].is_ignored(), "{:?}", results[5]);
    }

    #[test]
    fn extracts_and_runs_kk_doc_comment_tests_against_file_definitions() {
        let kk = r#"
;;;; Math helpers module header.

;; Ordinary Lisp-style `;;` line comments must NEVER be treated as doc comments:
;; ```kk
;; 1 + "ignored-inside-regular-double-semicolon-comment"
;; ```

;;; Doubles an integer.
;;;
;;; ```kk
;;; assert-eq (double 21) 42
;;; ```
;;;
;;; Passing a String is rejected statically:
;;;
;;; ```kk,compile_fail
;;; double "nope"
;;; ```
double = n :: Int -> n * 2

;; Regular comment with a multi-quote raw string containing Markdown `;;;` must NOT be mistaken for a doctest:
doc-str = '''
    ;;; Not a doc-comment
    ```kk
    1 + "ignored-inside-raw-string"
    ```
    '''
"#;

        let extracted = extract_kk_doc_comment_tests(kk);
        assert_eq!(extracted.len(), 2);
        assert_eq!(extracted[0].line, 11);
        assert_eq!(extracted[1].line, 17);

        let results = run_kk_doctests("math.kk", kk);
        assert_eq!(results.len(), 2);
        assert!(results[0].is_passed(), "{:?}", results[0]);
        assert!(results[1].is_passed(), "{:?}", results[1]);
    }

    #[test]
    fn runs_sixty_doctests_rapidly_via_cached_prelude_snapshots() {
        let mut md = String::new();
        for i in 0..60 {
            let _ = writeln!(
                md,
                "```kk\nv :: Int | String = if {} do {} else \"s\" end\nassert-eq (if is-int v do v + 1 else 0 end) {}\n```\n",
                if i % 2 == 0 { "true" } else { "false" },
                i,
                if i % 2 == 0 { i + 1 } else { 0 }
            );
        }
        let results = run_markdown_doctests("scale.md", &md);
        assert_eq!(results.len(), 60);
        for res in &results {
            assert!(res.is_passed(), "snippet failed: {:?}", res);
        }
    }

    #[test]
    fn kk_doctest_extractor_handles_multiline_strings_and_multibyte_utf8() {
        let kk = r#"
;;; Computes π double.
;;;
;;; ```kk
;;; assert-eq (double-π 2) 6
;;; ```
double-π = n :: Int -> n * 3

msg = "first line with π
;;; not a doc comment
```kk
1 + \"bad\"
```
last line"

raw-msg = 'single-quoted line
;;; also not a doc comment
```kk
1 + "bad-single"
```
end\'s here'
"#;
        let extracted = extract_kk_doc_comment_tests(kk);
        assert_eq!(extracted.len(), 1);
        let results = run_kk_doctests("utf8.kk", kk);
        assert_eq!(results.len(), 1);
        assert!(results[0].is_passed(), "{:?}", results[0]);
    }
}
