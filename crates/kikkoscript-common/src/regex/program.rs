use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
use crate::error::RegexCompileError;
use super::{
    ast::{RegexFlags, RegexProgram},
    matcher::{MatchSignal, Matcher, DEFAULT_MAX_RULE_DEPTH},
    parser::RxParser,
    types::{RegexMatch, RegexRuntimeError},
};

// -----------------------------------------------------------------------------

impl RegexProgram {
    /// Parses and compiles a Raku-style regex pattern with optional adverbs.
    pub fn compile(pattern: &str, flags: RegexFlags) -> Result<Self, RegexCompileError> {
        Self::compile_with_sym(pattern, flags, None)
    }

    /// Parses and compiles a Raku-style regex pattern with optional `:sym<...>`
    /// literal binding for `<sym>` inside `multi` grammar rules.
    pub fn compile_with_sym(
        pattern: &str,
        flags: RegexFlags,
        sym_literal: Option<&str>,
    ) -> Result<Self, RegexCompileError> {
        let mut parser = RxParser {
            src: pattern,
            pos: 0,
            flags,
            depth: 0,
            sym_literal,
            in_capture_markers: 0,
        };
        let root = parser.parse_alt(None).map_err(RegexCompileError::new)?;
        parser.skip_ws_and_comments();
        if parser.pos < parser.src.len() {
            return Err(RegexCompileError::new(format!(
                "Unexpected token `{}` at byte {} in regex",
                &parser.src[parser.pos..],
                parser.pos
            )));
        }
        Ok(RegexProgram {
            source: pattern.to_string(),
            flags,
            sym_literal: sym_literal.map(str::to_string),
            root,
        })
    }

    /// Searches `input` from the beginning for the first match.
    pub fn find_first(
        &self,
        input: &str,
        step_budget: &mut usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        self.find_first_bounded(input, step_budget, 64 * 1024 * 1024)
    }

    /// Searches `input` from the beginning for the first match, respecting `max_alloc_bytes`.
    pub fn find_first_bounded(
        &self,
        input: &str,
        step_budget: &mut usize,
        max_alloc_bytes: usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut pos = 0usize;
        loop {
            let mut engine = Matcher::new(
                input,
                &empty,
                self.flags,
                step_budget,
                DEFAULT_MAX_RULE_DEPTH,
                max_alloc_bytes,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let (m_start, m_end) = engine.effective_match_bounds(pos, end);
                let mut total_bytes = m_end.saturating_sub(m_start);
                for (k, s, e) in &engine.cap_trail {
                    total_bytes = total_bytes.saturating_add(k.len() + (*e - *s) + 48);
                }
                for (s, e) in &engine.pos_trail {
                    total_bytes = total_bytes.saturating_add((*e - *s) + 24);
                }
                if total_bytes > max_alloc_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes));
                }
                let captures = engine
                    .cap_trail
                    .into_iter()
                    .map(|(k, s, e)| (k, input[s..e].to_string()))
                    .collect();
                let pos_caps = engine
                    .pos_trail
                    .into_iter()
                    .map(|(s, e)| input[s..e].to_string())
                    .collect();
                return Ok(Some(RegexMatch {
                    text: input[m_start..m_end].to_string(),
                    start: m_start,
                    end: m_end,
                    captures,
                    pos: pos_caps,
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
        self.find_all_bounded(input, step_budget, usize::MAX)
    }

    /// Finds all non-overlapping matches in `input`, failing before allocating
    /// past `max_output_bytes`.
    pub fn find_all_bounded(
        &self,
        input: &str,
        step_budget: &mut usize,
        max_output_bytes: usize,
    ) -> Result<Vec<RegexMatch>, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut out = Vec::new();
        let mut pos = 0usize;
        let mut alloc_used = 0usize;
        while pos <= input.len() {
            let rem_alloc = max_output_bytes.saturating_sub(alloc_used);
            let mut engine = Matcher::new(
                input,
                &empty,
                self.flags,
                step_budget,
                DEFAULT_MAX_RULE_DEPTH,
                rem_alloc,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let (m_start, m_end) = engine.effective_match_bounds(pos, end);
                let mut item_bytes = m_end.saturating_sub(m_start).saturating_add(128);
                for (k, s, e) in &engine.cap_trail {
                    item_bytes = item_bytes.saturating_add(k.len() + (*e - *s) + 48);
                }
                for (s, e) in &engine.pos_trail {
                    item_bytes = item_bytes.saturating_add((*e - *s) + 24);
                }
                alloc_used = alloc_used.saturating_add(item_bytes);
                if alloc_used > max_output_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
                }
                let captures = engine
                    .cap_trail
                    .into_iter()
                    .map(|(k, s, e)| (k, input[s..e].to_string()))
                    .collect();
                let pos_caps = engine
                    .pos_trail
                    .into_iter()
                    .map(|(s, e)| input[s..e].to_string())
                    .collect();
                out.push(RegexMatch {
                    text: input[m_start..m_end].to_string(),
                    start: m_start,
                    end: m_end,
                    captures,
                    pos: pos_caps,
                });
                let advance = end.max(m_end);
                if advance > pos {
                    pos = advance;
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

    /// Replaces all non-overlapping matches in `input` with `replacement`
    /// (expanding `$0`, `$1`, ..., `$<name>`, and `$$`), failing before
    /// allocating past `max_output_bytes`.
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
            let rem_alloc = max_output_bytes.saturating_sub(out.len());
            let mut engine = Matcher::new(
                input,
                &empty,
                self.flags,
                step_budget,
                DEFAULT_MAX_RULE_DEPTH,
                rem_alloc,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let (m_start, m_end) = engine.effective_match_bounds(pos, end);
                let replace_start = m_start.max(cursor);
                let prefix_len = replace_start.saturating_sub(cursor);
                if out.len().saturating_add(prefix_len) > max_output_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
                }
                out.push_str(&input[cursor..replace_start]);
                append_expanded_replacement(
                    &mut out,
                    replacement,
                    input,
                    &engine.pos_trail,
                    &engine.cap_trail,
                    max_output_bytes,
                )?;
                cursor = m_end.max(replace_start);
                let advance = end.max(m_end);
                if advance > pos {
                    pos = advance;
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

/// Expands `$0`, `$1`, ..., `$<name>`, and `$$` in a `regex-replace` template
/// while strictly bounding `out.len() <= max_output_bytes`.
fn append_expanded_replacement(
    out: &mut String,
    template: &str,
    input: &str,
    pos_trail: &[(usize, usize)],
    cap_trail: &[(String, usize, usize)],
    max_output_bytes: usize,
) -> Result<(), RegexRuntimeError> {
    let push_checked = |out: &mut String, piece: &str| -> Result<(), RegexRuntimeError> {
        if out.len().saturating_add(piece.len()) > max_output_bytes {
            return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
        }
        out.push_str(piece);
        Ok(())
    };
    let bytes = template.as_bytes();
    let mut i = 0usize;
    let mut lit_start = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'$' {
            if i > lit_start {
                push_checked(out, &template[lit_start..i])?;
            }
            if i + 1 < bytes.len() && bytes[i + 1] == b'$' {
                push_checked(out, "$")?;
                i += 2;
                lit_start = i;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit() {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                if let Ok(idx) = template[i + 1..j].parse::<usize>() {
                    if let Some(&(s, e)) = pos_trail.get(idx) {
                        push_checked(out, &input[s..e])?;
                    }
                }
                i = j;
                lit_start = i;
                continue;
            }
            if i + 2 < bytes.len() && bytes[i + 1] == b'<' {
                if let Some(rel_close) = template[i + 2..].find('>') {
                    let name = &template[i + 2..i + 2 + rel_close];
                    if !name.is_empty()
                        && name
                            .chars()
                            .all(|c| c.is_alphanumeric() || c == '_' || c == '-')
                    {
                        if let Some((_, s, e)) = cap_trail.iter().rev().find(|(k, _, _)| k == name)
                        {
                            push_checked(out, &input[*s..*e])?;
                        }
                        i = i + 2 + rel_close + 1;
                        lit_start = i;
                        continue;
                    }
                }
            }
            // Literal `$` when not followed by `$`, digit, or valid `<name>`
            push_checked(out, "$")?;
            i += 1;
            lit_start = i;
        } else {
            i += 1;
        }
    }
    if lit_start < template.len() {
        push_checked(out, &template[lit_start..])?;
    }
    Ok(())
}
