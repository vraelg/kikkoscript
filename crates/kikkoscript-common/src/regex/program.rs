use alloc::{
    borrow::Cow,
    boxed::Box,
    collections::BTreeSet,
    format,
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};
use crate::error::RegexCompileError;
use super::{
    ast::{
        annotate_conj_metadata, node_builtin_backref_mask, node_builtin_call_mask,
        node_contains_proto_dispatch, node_contains_subrules, node_has_backref,
        node_has_lookahead, node_has_lookbehind, node_has_named_backref, RegexFlags,
        RegexProgram, StandaloneCompiled,
    },
    compiled::compute_standalone_first_set,
    parser::{parse_leading_regex_adverbs, skip_ws_and_comments_from, PosSlotMask, RxParser},
    types::{RegexMatch, RegexRuntimeError},
    vm::{
        advance_to_first_set_candidate,
        atoms::next_unit_end_budgeted,
        compile_single_program_bounded, compile_single_program_bounded_with_size, BytecodeModule,
        VmScratch,
    },
};

const EAGER_STANDALONE_STEP_CAP: usize = 65_536;
const EAGER_STANDALONE_ALLOC_CAP: usize = 256 * 1024;

enum StandaloneModule<'a> {
    Borrowed(&'a BytecodeModule),
    Owned(Box<BytecodeModule>),
}

impl<'a> StandaloneModule<'a> {
    #[inline]
    fn as_ref(&self) -> &BytecodeModule {
        match self {
            StandaloneModule::Borrowed(m) => m,
            StandaloneModule::Owned(m) => m,
        }
    }
}

// -----------------------------------------------------------------------------

/// Splits optional leading inline regex adverbs (`:i`, `:!i`, `:a`, `:!a`, `:r`,
/// `:!r`, `:s`, `:!s`, `:token`, `:!token`, `:rule`, `:!rule`, `:ascii`, `:!ascii`,
/// `:ignorecase`, `:!ignorecase`, chained `:a:i` or whitespace-separated `:a :i`)
/// from a regex pattern body (e.g., `":i:a cat"` -> `(":i:a", "cat")`).
pub fn split_inline_regex_adverbs(body: &str) -> (&str, &str) {
    let bytes = body.as_bytes();
    let adv_start = skip_ws_and_comments_from(body, 0);
    let mut pos = adv_start;
    let mut adv_end = adv_start;
    let mut found_any = false;
    loop {
        let p = if found_any {
            skip_ws_and_comments_from(body, pos)
        } else {
            pos
        };
        if p >= bytes.len() || bytes[p] != b':' || body[p..].starts_with("::") {
            break;
        }
        let mut j = p + 1;
        if j < bytes.len() && bytes[j] == b'!' {
            j += 1;
        }
        let name_start = j;
        if j < bytes.len() && bytes[j].is_ascii_alphabetic() {
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
        }
        if j == name_start {
            break;
        }
        found_any = true;
        pos = j;
        adv_end = j;
    }
    if !found_any {
        ("", body)
    } else {
        let rest_start = skip_ws_and_comments_from(body, adv_end);
        (&body[adv_start..adv_end], &body[rest_start..])
    }
}

/// Maximum source length accepted by runtime [`RegexProgram::compile_with_inline_adverbs`],
/// matching the `.kkb` v2 `TAG_REGEX` anti-DoS limit.
pub const MAX_REGEX_PATTERN_BYTES: usize = 65_536;

impl RegexProgram {
    /// Parses and compiles a Raku-style regex pattern with optional adverbs.
    pub fn compile(pattern: &str, flags: RegexFlags) -> Result<Self, RegexCompileError> {
        Self::compile_with_sym(pattern, flags, None)
    }

    /// Parses and compiles a Raku-style regex string that may begin with inline
    /// adverbs (e.g., `":i:a <ident>"`, `":s 'let' <ident>"`, or multiline
    /// patterns with `;` line comments), enforcing [`MAX_REGEX_PATTERN_BYTES`].
    pub fn compile_with_inline_adverbs(raw: &str) -> Result<Self, RegexCompileError> {
        if raw.len() > MAX_REGEX_PATTERN_BYTES {
            return Err(RegexCompileError::new(format!(
                "Regex pattern length ({} bytes) exceeds maximum limit ({} bytes)",
                raw.len(),
                MAX_REGEX_PATTERN_BYTES
            )));
        }
        let normalized: Cow<'_, str> = if raw.contains("\r\n") {
            Cow::Owned(raw.replace("\r\n", "\n"))
        } else {
            Cow::Borrowed(raw)
        };
        Self::compile(&normalized, RegexFlags::default())
    }

    /// Parses and compiles a Raku-style regex pattern with optional `:sym<...>`
    /// literal binding for `<sym>` inside `multi` grammar rules.
    pub fn compile_with_sym(
        pattern: &str,
        flags: RegexFlags,
        sym_literal: Option<&str>,
    ) -> Result<Self, RegexCompileError> {
        Self::compile_full(pattern, flags, sym_literal, &[])
    }

    /// Parses and compiles a Raku-style regex pattern with declared named rule
    /// parameters (e.g., `&["delim"]` for `token hclose($delim) { ... $delim ... }`).
    pub fn compile_with_params(
        pattern: &str,
        flags: RegexFlags,
        params: &[&str],
    ) -> Result<Self, RegexCompileError> {
        let owned: Vec<String> = params.iter().map(|p| (*p).to_string()).collect();
        Self::compile_full(pattern, flags, None, &owned)
    }

    /// Parses and compiles a Raku-style regex pattern with optional `:sym`
    /// literal binding and declared named rule parameters.
    pub fn compile_full(
        pattern: &str,
        flags: RegexFlags,
        sym_literal: Option<&str>,
        params: &[String],
    ) -> Result<Self, RegexCompileError> {
        if pattern.len() > MAX_REGEX_PATTERN_BYTES {
            return Err(RegexCompileError::new(format!(
                "Regex pattern length ({} bytes) exceeds maximum limit ({} bytes)",
                pattern.len(),
                MAX_REGEX_PATTERN_BYTES
            )));
        }
        if params.len() > 32 {
            return Err(RegexCompileError::new(
                "Grammar rule declares more than 32 parameters".to_string(),
            ));
        }
        for (i, p) in params.iter().enumerate() {
            if p.is_empty() || p.len() > 128 {
                return Err(RegexCompileError::new(format!(
                    "Invalid grammar rule parameter name `{}`",
                    p
                )));
            }
            if params[..i].iter().any(|prev| prev == p) {
                return Err(RegexCompileError::new(format!(
                    "Duplicate grammar rule parameter `${}`",
                    p
                )));
            }
        }
        let (effective_flags, effective_source) =
            parse_leading_regex_adverbs(pattern, flags).map_err(RegexCompileError::new)?;
        let mut parser = RxParser {
            src: effective_source,
            pos: 0,
            flags: effective_flags,
            depth: 0,
            sym_literal,
            params,
            in_capture_markers: 0,
            in_bracket_group: 0,
            next_pos_slot: 0,
            bound_pos_slots: PosSlotMask::default(),
            bound_named_caps: BTreeSet::new(),
            bound_named_trail: Vec::new(),
        };
        let mut root = parser.parse_alt(None).map_err(RegexCompileError::new)?;
        parser.skip_ws_and_comments();
        if parser.pos < parser.src.len() {
            return Err(RegexCompileError::new(format!(
                "Unexpected token `{}` at byte {} in regex",
                &parser.src[parser.pos..],
                parser.pos
            )));
        }
        annotate_conj_metadata(&mut root);
        let has_backrefs = node_has_backref(&root);
        let has_named_backrefs = node_has_named_backref(&root);
        let builtin_br_mask = if has_named_backrefs {
            node_builtin_backref_mask(&root)
        } else {
            0
        };
        let builtin_call_mask = node_builtin_call_mask(&root);
        let has_proto_dispatch = node_contains_proto_dispatch(&root);
        let has_subrules = node_contains_subrules(&root);
        let has_lookbehind = node_has_lookbehind(&root);
        let has_lookahead = node_has_lookahead(&root);
        let can_cache_standalone = params.is_empty() && !has_proto_dispatch && !has_subrules;
        let mut prog = RegexProgram {
            source: effective_source.to_string(),
            flags: effective_flags,
            grammar_origin: None,
            sym_literal: sym_literal.map(str::to_string),
            params: params.to_vec(),
            has_backrefs,
            has_named_backrefs,
            builtin_br_mask,
            builtin_call_mask,
            has_subrules,
            has_proto_dispatch,
            has_lookbehind,
            has_lookahead,
            root,
            standalone_bc: None,
            standalone_first: None,
        };
        if can_cache_standalone {
            let mut eager_steps = EAGER_STANDALONE_STEP_CAP;
            if let Ok((module, compiled_bytes)) = compile_single_program_bounded_with_size(
                &prog,
                "<regex>",
                &mut eager_steps,
                Some(EAGER_STANDALONE_ALLOC_CAP),
            ) {
                prog.standalone_bc = Some(Arc::new(StandaloneCompiled {
                    module,
                    compiled_bytes,
                }));
            }
            let mut first_steps = EAGER_STANDALONE_STEP_CAP;
            if let Ok(fs) = compute_standalone_first_set(&prog.root, prog.flags, &mut first_steps) {
                prog.standalone_first = Some(fs);
            }
        }
        Ok(prog)
    }

    fn resolve_standalone_module(
        &self,
        step_budget: &mut usize,
        max_alloc_bytes: usize,
    ) -> Result<StandaloneModule<'_>, RegexRuntimeError> {
        if let Some(sc) = &self.standalone_bc {
            if sc.compiled_bytes > max_alloc_bytes {
                return Err(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes));
            }
            return Ok(StandaloneModule::Borrowed(&sc.module));
        }
        let module =
            compile_single_program_bounded(self, "<regex>", step_budget, Some(max_alloc_bytes))?;
        Ok(StandaloneModule::Owned(Box::new(module)))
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
        self.find_from_bounded(input, 0, step_budget, max_alloc_bytes)
    }

    /// Matches strictly anchored at UTF-8 byte offset `offset` (Raku `:p`/`:pos`
    /// semantics) while preserving full-string context for anchors (`^`, `$`,
    /// `^^`, `$$`, `<<`, `>>`, `\b`, `\B`) and lookbehinds (`<?after ...>`).
    /// Returns `Ok(None)` if `offset > input.len()` or `offset` is not a valid
    /// UTF-8 scalar boundary.
    pub fn match_at_bounded(
        &self,
        input: &str,
        offset: usize,
        step_budget: &mut usize,
        max_alloc_bytes: usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        if offset > input.len() || !input.is_char_boundary(offset) {
            return Ok(None);
        }
        let module = self.resolve_standalone_module(step_budget, max_alloc_bytes)?;
        module
            .as_ref()
            .match_standalone_at(input, offset, step_budget, max_alloc_bytes)
    }

    /// Searches `input` forward starting at UTF-8 byte offset `start_offset`
    /// (Raku `:c`/`:continue` semantics) while preserving full-string context
    /// for anchors and lookbehinds. Returns `Ok(None)` if `start_offset > input.len()`
    /// or `start_offset` is not a valid UTF-8 scalar boundary.
    pub fn find_from_bounded(
        &self,
        input: &str,
        start_offset: usize,
        step_budget: &mut usize,
        max_alloc_bytes: usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        if start_offset > input.len() || !input.is_char_boundary(start_offset) {
            return Ok(None);
        }
        let module = self.resolve_standalone_module(step_budget, max_alloc_bytes)?;
        module.as_ref().find_standalone_from(
            input,
            start_offset,
            self.standalone_first,
            step_budget,
            max_alloc_bytes,
        )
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
        let module = self.resolve_standalone_module(step_budget, max_output_bytes)?;
        let bc = module.as_ref();
        let mut scratch = VmScratch::default();
        let mut out = Vec::new();
        let mut pos = 0usize;
        let mut alloc_used = 0usize;
        while pos <= input.len() {
            if let Some(fs) = self.standalone_first {
                match advance_to_first_set_candidate(
                    input,
                    pos,
                    fs,
                    self.flags.ascii,
                    step_budget,
                )? {
                    Some(next_pos) => pos = next_pos,
                    None => break,
                }
            }
            let rem_alloc = max_output_bytes.saturating_sub(alloc_used);
            if let Some(m) = bc.match_standalone_spans_at_with_scratch(
                input,
                pos,
                step_budget,
                rem_alloc,
                &mut scratch,
            )? {
                let mut item_bytes = m.m_end.saturating_sub(m.m_start).saturating_add(128);
                for &(k, s, e) in &m.cap_trail {
                    item_bytes = item_bytes.saturating_add(k.len() + (e - s) + 48);
                }
                for opt in &m.pos_slots {
                    let len = opt.map_or(0, |(s, e)| e.saturating_sub(s));
                    item_bytes = item_bytes.saturating_add(len + 24);
                }
                alloc_used = alloc_used.saturating_add(item_bytes);
                if alloc_used > max_output_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
                }
                let captures = m
                    .cap_trail
                    .into_iter()
                    .map(|(k, s, e)| (k.to_string(), input[s..e].to_string()))
                    .collect();
                let pos_caps = m
                    .pos_slots
                    .into_iter()
                    .map(|opt| opt.map(|(s, e)| input[s..e].to_string()))
                    .collect();
                out.push(RegexMatch {
                    text: input[m.m_start..m.m_end].to_string(),
                    start: m.m_start,
                    end: m.m_end,
                    captures,
                    pos: pos_caps,
                });
                let advance = m.raw_end.max(m.m_end);
                if advance > pos {
                    pos = advance;
                } else if let Some(next) = next_unit_end_budgeted(
                    input,
                    pos,
                    input.len(),
                    self.flags.ascii,
                    step_budget,
                )? {
                    pos = next;
                } else {
                    break;
                }
            } else if let Some(next) = next_unit_end_budgeted(
                input,
                pos,
                input.len(),
                self.flags.ascii,
                step_budget,
            )? {
                pos = next;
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
        let module = self.resolve_standalone_module(step_budget, max_output_bytes)?;
        let bc = module.as_ref();
        let mut scratch = VmScratch::default();
        let mut out = String::with_capacity(input.len().min(max_output_bytes).min(4096));
        let mut cursor = 0usize;
        let mut pos = 0usize;
        while pos <= input.len() {
            if let Some(fs) = self.standalone_first {
                match advance_to_first_set_candidate(
                    input,
                    pos,
                    fs,
                    self.flags.ascii,
                    step_budget,
                )? {
                    Some(next_pos) => pos = next_pos,
                    None => break,
                }
            }
            let rem_alloc = max_output_bytes.saturating_sub(out.len());
            if let Some(m) = bc.match_standalone_spans_at_with_scratch(
                input,
                pos,
                step_budget,
                rem_alloc,
                &mut scratch,
            )? {
                let replace_start = m.m_start.max(cursor);
                let prefix_len = replace_start.saturating_sub(cursor);
                if out.len().saturating_add(prefix_len) > max_output_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
                }
                out.push_str(&input[cursor..replace_start]);
                append_expanded_replacement(
                    &mut out,
                    replacement,
                    input,
                    &m.pos_slots,
                    &m.cap_trail,
                    step_budget,
                    max_output_bytes,
                )?;
                cursor = m.m_end.max(replace_start);
                let advance = m.raw_end.max(m.m_end);
                if advance > pos {
                    pos = advance;
                } else if let Some(next) = next_unit_end_budgeted(
                    input,
                    pos,
                    input.len(),
                    self.flags.ascii,
                    step_budget,
                )? {
                    pos = next;
                } else {
                    break;
                }
            } else if let Some(next) = next_unit_end_budgeted(
                input,
                pos,
                input.len(),
                self.flags.ascii,
                step_budget,
            )? {
                pos = next;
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
/// in strictly linear `O(T)` time while charging `step_budget` every 64 bytes
/// and bounding `out.len() <= max_output_bytes`.
pub(super) fn append_expanded_replacement<K: AsRef<str>>(
    out: &mut String,
    template: &str,
    input: &str,
    pos_slots: &[Option<(usize, usize)>],
    cap_trail: &[(K, usize, usize)],
    step_budget: &mut usize,
    max_output_bytes: usize,
) -> Result<(), RegexRuntimeError> {
    let tick_bytes =
        |scanned: &mut usize, add: usize, budget: &mut usize| -> Result<(), RegexRuntimeError> {
            *scanned = scanned.saturating_add(add);
            if *scanned >= 64 {
                let steps = *scanned / 64;
                *scanned %= 64;
                if *budget < steps {
                    *budget = 0;
                    return Err(RegexRuntimeError::StepBudgetExceeded);
                }
                *budget -= steps;
            }
            Ok(())
        };
    let push_checked = |out: &mut String,
                        piece: &str,
                        scanned: &mut usize,
                        budget: &mut usize|
     -> Result<(), RegexRuntimeError> {
        if out.len().saturating_add(piece.len()) > max_output_bytes {
            return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
        }
        tick_bytes(scanned, piece.len(), budget)?;
        out.push_str(piece);
        Ok(())
    };
    let bytes = template.as_bytes();
    let mut i = 0usize;
    let mut lit_start = 0usize;
    let mut scanned = 0usize;
    while i < bytes.len() {
        tick_bytes(&mut scanned, 1, step_budget)?;
        if bytes[i] == b'$' {
            if i > lit_start {
                push_checked(out, &template[lit_start..i], &mut scanned, step_budget)?;
            }
            if i + 1 < bytes.len() && bytes[i + 1] == b'$' {
                push_checked(out, "$", &mut scanned, step_budget)?;
                i += 2;
                lit_start = i;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit() {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    tick_bytes(&mut scanned, 1, step_budget)?;
                    j += 1;
                }
                if let Ok(idx) = template[i + 1..j].parse::<usize>() {
                    if let Some(&(s, e)) = pos_slots.get(idx).and_then(|opt| opt.as_ref()) {
                        push_checked(out, &input[s..e], &mut scanned, step_budget)?;
                    }
                }
                i = j;
                lit_start = i;
                continue;
            }
            if i + 2 < bytes.len() && bytes[i + 1] == b'<' {
                // Single-pass forward scan over valid capture-name characters
                // (`alnum | '_' | '-'`) up to `'>'`, stopping immediately on any
                // invalid character (preventing quadratic `O(T^2)` scans on
                // unclosed `"$<".repeat(N)` inputs).
                let name_start = i + 2;
                let mut j = name_start;
                let mut closed = false;
                for ch in template[name_start..].chars() {
                    tick_bytes(&mut scanned, ch.len_utf8(), step_budget)?;
                    if ch == '>' {
                        closed = j > name_start;
                        break;
                    }
                    if ch.is_alphanumeric() || ch == '_' || ch == '-' {
                        j += ch.len_utf8();
                    } else {
                        break;
                    }
                }
                if closed {
                    let name = &template[name_start..j];
                    for (k, s, e) in cap_trail.iter().rev() {
                        let k_str = k.as_ref();
                        tick_bytes(
                            &mut scanned,
                            1usize.saturating_add(k_str.len().min(name.len())),
                            step_budget,
                        )?;
                        if k_str == name {
                            push_checked(out, &input[*s..*e], &mut scanned, step_budget)?;
                            break;
                        }
                    }
                    i = j + 1;
                    lit_start = i;
                    continue;
                }
            }
            // Literal `$` when not followed by `$`, digit, or valid `<name>`
            push_checked(out, "$", &mut scanned, step_budget)?;
            i += 1;
            lit_start = i;
        } else {
            i += 1;
        }
    }
    if lit_start < template.len() {
        push_checked(out, &template[lit_start..], &mut scanned, step_budget)?;
    }
    Ok(())
}
