use crate::compat::*;

pub(super) struct CallContext {
    pub(super) callee: String,
    arg_index: usize,
    in_tuple_call: bool,
}

fn is_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '-' || ch == '_' || ch == '.'
}

pub(super) fn extract_call_context_at(text: &str, target_line: usize, target_col_utf16: usize) -> Option<CallContext> {
    let line_str = text.split('\n').nth(target_line)?;
    let mut byte_idx = 0usize;
    let mut col = 0usize;
    for (idx, ch) in line_str.char_indices() {
        if col >= target_col_utf16 {
            byte_idx = idx;
            break;
        }
        col += ch.len_utf16();
        byte_idx = idx + ch.len_utf8();
    }
    let before = &line_str[..byte_idx];

    // Walk left-to-right to track open delimiters and top-level call segments.
    let mut paren_stack: Vec<(usize, usize)> = Vec::new(); // (byte_pos_of_open_paren, comma_count)
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;

    let chars: Vec<(usize, char)> = before.char_indices().collect();
    for &(idx, ch) in &chars {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
            continue;
        }
        if in_single {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '\'' {
                in_single = false;
            }
            continue;
        }
        match ch {
            '"' => in_double = true,
            '\'' => in_single = true,
            '(' => paren_stack.push((idx, 0)),
            ')' => {
                paren_stack.pop();
            }
            '[' => bracket_depth += 1,
            ']' => bracket_depth = bracket_depth.saturating_sub(1),
            '{' => brace_depth += 1,
            '}' => brace_depth = brace_depth.saturating_sub(1),
            ',' if bracket_depth == 0 && brace_depth == 0 => {
                if let Some(top) = paren_stack.last_mut() {
                    top.1 += 1;
                }
            }
            _ => {}
        }
    }

    // Check if cursor is inside an unclosed `callee (a, |)` tuple call first.
    if let Some(&(open_pos, comma_count)) = paren_stack.last() {
        let inner = &before[open_pos + 1..];
        let pre = before[..open_pos].trim_end();
        let ident_start = pre
            .char_indices()
            .rev()
            .take_while(|&(_, c)| is_ident_char(c))
            .last()
            .map(|(i, _)| i)
            .unwrap_or(pre.len());
        let pre_ident = &pre[ident_start..];
        if !pre_ident.is_empty()
            && !is_non_callee_keyword(pre_ident)
            && (comma_count > 0 || inner.trim().is_empty())
        {
            // Verify there is not an inner space-separated call after the last comma.
            let after_comma = inner.rsplit(',').next().unwrap_or(inner);
            if let Some(inner_ctx) = parse_flat_call_segment(after_comma) {
                return Some(inner_ctx);
            }
            return Some(CallContext {
                callee: pre_ident.to_string(),
                arg_index: comma_count,
                in_tuple_call: true,
            });
        }
        // Otherwise treat the slice inside `(` (after last `,`) as a flat call segment.
        let after_comma = inner.rsplit(',').next().unwrap_or(inner);
        return parse_flat_call_segment(after_comma);
    }

    parse_flat_call_segment(before)
}

fn is_non_callee_keyword(s: &str) -> bool {
    matches!(
        s,
        "if" | "else"
            | "match"
            | "type"
            | "record"
            | "opaque"
            | "trait"
            | "impl"
            | "for"
            | "where"
            | "effect"
            | "on-restart"
            | "on-raise"
            | "on-warn"
            | "on-effect"
            | "handle"
            | "handler"
            | "restart"
            | "with"
            | "defer"
            | "do"
            | "end"
            | "module"
            | "use"
            | "as"
            | "mut"
            | "macro"
            | "quote"
            | "grammar"
            | "actions"
            | "and"
            | "or"
            | "mod"
            | "rem"
    )
}

/// Splits a flat (delimiter-balanced) call segment on the current line into
/// `(callee, arg_index)` for ML curried whitespace application (`map inc |`,
/// `xs |> filter is-odd |`, `net.make |`).
fn parse_flat_call_segment(segment: &str) -> Option<CallContext> {
    // Isolate the rightmost expression clause after statement/operator boundaries.
    let mut start = 0usize;
    let bytes = segment.as_bytes();
    let mut depth_p = 0usize;
    let mut depth_b = 0usize;
    let mut depth_c = 0usize;
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut i = 0usize;

    while i < bytes.len() {
        let ch = segment[i..].chars().next().unwrap();
        let cl = ch.len_utf8();
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
            i += cl;
            continue;
        }
        if in_single {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '\'' {
                in_single = false;
            }
            i += cl;
            continue;
        }
        match ch {
            '"' => in_double = true,
            '\'' => in_single = true,
            '(' => depth_p += 1,
            ')' => depth_p = depth_p.saturating_sub(1),
            '[' => depth_b += 1,
            ']' => depth_b = depth_b.saturating_sub(1),
            '{' => depth_c += 1,
            '}' => depth_c = depth_c.saturating_sub(1),
            _ if depth_p == 0 && depth_b == 0 && depth_c == 0 => {
                if segment[i..].starts_with("|?>") {
                    start = i + 3;
                    i += 3;
                    continue;
                }
                if segment[i..].starts_with("|>")
                    || segment[i..].starts_with("->")
                    || segment[i..].starts_with(":=")
                    || segment[i..].starts_with("==")
                    || segment[i..].starts_with("!=")
                    || segment[i..].starts_with("<=")
                    || segment[i..].starts_with(">=")
                {
                    start = i + 2;
                    i += 2;
                    continue;
                }
                if matches!(ch, '=' | ';' | ',' | '|' | '+' | '*' | '/') {
                    start = i + cl;
                }
            }
            _ => {}
        }
        i += cl;
    }

    let clause = &segment[start..];
    let trailing_ws = clause
        .chars()
        .last()
        .map(|c| c.is_whitespace())
        .unwrap_or(false);

    // Split top-level whitespace-delimited argument atoms inside `clause`.
    let mut parts: Vec<&str> = Vec::new();
    let mut tok_start: Option<usize> = None;
    depth_p = 0;
    depth_b = 0;
    depth_c = 0;
    in_double = false;
    in_single = false;
    escaped = false;
    for (idx, ch) in clause.char_indices() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
            continue;
        }
        if in_single {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '\'' {
                in_single = false;
            }
            continue;
        }
        if depth_p == 0 && depth_b == 0 && depth_c == 0 && ch.is_whitespace() {
            if let Some(s) = tok_start.take() {
                parts.push(&clause[s..idx]);
            }
            continue;
        }
        if tok_start.is_none() {
            tok_start = Some(idx);
        }
        match ch {
            '"' => in_double = true,
            '\'' => in_single = true,
            '(' => depth_p += 1,
            ')' => depth_p = depth_p.saturating_sub(1),
            '[' => depth_b += 1,
            ']' => depth_b = depth_b.saturating_sub(1),
            '{' => depth_c += 1,
            '}' => depth_c = depth_c.saturating_sub(1),
            _ => {}
        }
    }
    if let Some(s) = tok_start {
        parts.push(&clause[s..]);
    }

    // Strip leading control keywords like `if`, `else`, `raise`, `warn`, `defer`.
    let mut head_idx = 0usize;
    while head_idx < parts.len() && is_non_callee_keyword(parts[head_idx]) {
        head_idx += 1;
    }
    if head_idx < parts.len() && matches!(parts[head_idx], "raise" | "warn") {
        head_idx += 1;
    }
    let active_parts = &parts[head_idx..];
    if active_parts.is_empty() {
        return None;
    }
    let callee = active_parts[0];
    if !callee.chars().all(is_ident_char) || callee.starts_with('.') {
        return None;
    }

    // Require at least one argument started OR trailing whitespace right after callee.
    let arg_count = active_parts.len().saturating_sub(1);
    if arg_count == 0 && !trailing_ws {
        return None;
    }
    let arg_index = if trailing_ws {
        arg_count
    } else {
        arg_count.saturating_sub(1)
    };
    Some(CallContext {
        callee: callee.to_string(),
        arg_index,
        in_tuple_call: false,
    })
}

pub(super) fn compute_signature_params(signature: &str, ctx: &CallContext) -> (Vec<String>, usize) {
    // Strip leading trait constraint `Constraint => ` when present.
    let body = split_after_top_level_fat_arrow(signature).unwrap_or(signature);
    let curried = split_curried_params(body);

    if !curried.is_empty() {
        if ctx.in_tuple_call && curried.len() == 1 {
            if let Some(tuple_elems) = split_top_level_tuple(&curried[0]) {
                let active = ctx.arg_index.min(tuple_elems.len().saturating_sub(1));
                return (tuple_elems, active);
            }
        }
        let active = ctx.arg_index.min(curried.len().saturating_sub(1));
        return (curried, active);
    }

    // Condition / restart payload form (e.g. `:use-value replacement` or `:std/contract-failed ...`).
    let mut rest = signature.trim();
    if let Some((_, payload)) = rest.split_once(' ') {
        rest = payload.trim();
        if !rest.is_empty() {
            return (vec![rest.to_string()], 0);
        }
    }
    (Vec::new(), 0)
}

fn split_after_top_level_fat_arrow(sig: &str) -> Option<&str> {
    let bytes = sig.as_bytes();
    let mut depth = 0usize;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
            b'=' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some(sig[i + 2..].trim());
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Extracts parameter segments of a curried arrow chain `P0 -> P1 -> Ret / <Eff>`
/// (everything before each top-level `->`).
fn split_curried_params(sig: &str) -> Vec<String> {
    let bytes = sig.as_bytes();
    let mut params = Vec::new();
    let mut depth_p = 0usize;
    let mut depth_b = 0usize;
    let mut depth_c = 0usize;
    let mut depth_a = 0usize;
    let mut seg_start = 0usize;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        let b = bytes[i];
        if depth_p == 0 && depth_b == 0 && depth_c == 0 && depth_a == 0 && b == b'-' && bytes[i + 1] == b'>'
        {
            let part = sig[seg_start..i].trim();
            if !part.is_empty() {
                params.push(part.to_string());
            }
            i += 2;
            seg_start = i;
            continue;
        }
        match b {
            b'(' => depth_p += 1,
            b')' => depth_p = depth_p.saturating_sub(1),
            b'[' => depth_b += 1,
            b']' => depth_b = depth_b.saturating_sub(1),
            b'{' => depth_c += 1,
            b'}' => depth_c = depth_c.saturating_sub(1),
            b'<' => depth_a += 1,
            b'>' => depth_a = depth_a.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    params
}

fn split_top_level_tuple(param: &str) -> Option<Vec<String>> {
    let trimmed = param.trim();
    if !(trimmed.starts_with('(') && trimmed.ends_with(')')) {
        return None;
    }
    let inner = &trimmed[1..trimmed.len() - 1];
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' | '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(inner[start..idx].trim().to_string());
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(inner[start..].trim().to_string());
    if parts.len() >= 2 {
        Some(parts)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Unused lexical binding linter (`kk check`, `kk lsp`, `analyze_document`)
// ---------------------------------------------------------------------------

