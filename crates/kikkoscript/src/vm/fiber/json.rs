//! `#![no_std]` + `alloc` RFC 8259 JSON parser and serializer backing `std.json`.
//!
//! - Complete RFC 8259 syntax: `\uXXXX` + UTF-16 surrogate pairs, strict control-char
//!   rejection (`0x00..=0x1F`), strict number grammar (no leading zeros, no `+1`,
//!   no trailing `.`), no trailing commas, no trailing tokens.
//! - Lossless 64-bit integer support (`Json-Int`) when `exact_ints = true`, and
//!   backwards-compatible `Json-Num Float` by default.
//! - Hard nesting depth cap (`64`), iterative serializer (zero native stack
//!   overflow), proportional step counting, and pre-allocation byte limits.

use core::fmt::Write as _;

use crate::{common::Data, compat::*};

/// Maximum JSON container nesting depth permitted by [`parse_json`].
pub const MAX_JSON_DEPTH: usize = 64;

/// Hard stack-safe ceiling applied to caller-supplied `max_depth` in
/// [`parse_value_with_limits`].
const MAX_SAFE_JSON_DEPTH: usize = 256;

/// Failure mode for native JSON parsing/serialization.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonError {
    /// Syntax or domain error surfaced as `Err msg` from `std.json.parse`.
    Syntax(Box<String>),
    /// Fiber memory budget exceeded (surfaced as a fatal `Resource` trace).
    MemoryLimit(usize),
    /// Fiber step budget exceeded (surfaced as a fatal `Budget` trace).
    StepBudget,
    /// Invalid runtime value passed to `json-stringify` (not a `Json` ADT).
    Type(Box<String>),
}

const _: () = assert!(core::mem::size_of::<JsonError>() <= 16);

impl JsonError {
    pub fn syntax(msg: String) -> Self {
        JsonError::Syntax(Box::new(msg))
    }

    pub fn type_error(msg: String) -> Self {
        JsonError::Type(Box::new(msg))
    }
}

impl core::fmt::Display for JsonError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            JsonError::Syntax(msg) => write!(f, "JSON syntax error: {}", msg),
            JsonError::MemoryLimit(limit) => {
                write!(f, "JSON memory budget exceeded (limit {} bytes)", limit)
            }
            JsonError::StepBudget => write!(f, "JSON step budget exceeded"),
            JsonError::Type(msg) => write!(f, "JSON type error: {}", msg),
        }
    }
}

impl core::error::Error for JsonError {}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
    exact_ints: bool,
    reject_duplicate_keys: bool,
    max_depth: usize,
    max_bytes: usize,
    max_steps: usize,
    used_bytes: usize,
    steps: usize,
}

impl<'a> JsonParser<'a> {
    fn new(
        input: &'a str,
        exact_ints: bool,
        reject_duplicate_keys: bool,
        max_depth: usize,
        max_bytes: usize,
        max_steps: usize,
    ) -> Self {
        Self {
            src: input.as_bytes(),
            pos: 0,
            exact_ints,
            reject_duplicate_keys,
            max_depth,
            max_bytes,
            max_steps,
            used_bytes: 0,
            steps: 0,
        }
    }

    #[inline]
    fn charge_steps(&mut self, delta: usize) -> Result<(), JsonError> {
        self.steps = self.steps.saturating_add(delta);
        if self.steps > self.max_steps {
            return Err(JsonError::StepBudget);
        }
        Ok(())
    }

    #[inline]
    fn charge(&mut self, bytes: usize) -> Result<(), JsonError> {
        self.used_bytes = self.used_bytes.saturating_add(bytes);
        if self.used_bytes > self.max_bytes {
            return Err(JsonError::MemoryLimit(self.max_bytes));
        }
        Ok(())
    }

    #[inline]
    fn skip_ws(&mut self) {
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b' ' | b'\n' | b'\r' | b'\t' => self.pos += 1,
                _ => break,
            }
        }
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn parse_value(&mut self, depth: usize) -> Result<Data, JsonError> {
        self.charge_steps(1)?;
        if depth > self.max_depth {
            return Err(JsonError::syntax(format!(
                "JSON nesting depth limit ({}) exceeded",
                self.max_depth
            )));
        }
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err(JsonError::syntax("Unexpected end of JSON input".into()));
        };
        match b {
            b'"' => {
                let s = self.parse_string()?;
                self.charge(core::mem::size_of::<Data>() + 16)?;
                Ok(Data::label("Json-Str", Data::string(s)))
            }
            b'[' => self.parse_array(depth + 1),
            b'{' => self.parse_object(depth + 1),
            b't' => self.parse_literal(b"true", Data::label("Json-Bool", Data::Boolean(true))),
            b'f' => self.parse_literal(b"false", Data::label("Json-Bool", Data::Boolean(false))),
            b'n' => self.parse_literal(b"null", Data::label("Json-Null", Data::Unit)),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => {
                let ch = self.char_at(self.pos).unwrap_or(other as char);
                Err(JsonError::syntax(format!(
                    "Unexpected character `{}` in JSON input",
                    ch
                )))
            }
        }
    }

    fn char_at(&self, pos: usize) -> Option<char> {
        core::str::from_utf8(self.src.get(pos..)?).ok()?.chars().next()
    }

    fn parse_literal(&mut self, expected: &[u8], val: Data) -> Result<Data, JsonError> {
        if self.src.get(self.pos..self.pos + expected.len()) == Some(expected) {
            self.pos += expected.len();
            self.charge(core::mem::size_of::<Data>())?;
            Ok(val)
        } else {
            Err(JsonError::syntax(format!(
                "Invalid JSON token at byte offset {}",
                self.pos
            )))
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, JsonError> {
        if self.pos + 4 > self.src.len() {
            return Err(JsonError::syntax(
                "Incomplete \\uXXXX Unicode escape in JSON string".into(),
            ));
        }
        let mut val: u16 = 0;
        for i in 0..4 {
            let b = self.src[self.pos + i];
            let digit = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => {
                    return Err(JsonError::syntax(format!(
                        "Invalid hex digit `{}` in \\uXXXX JSON escape",
                        b as char
                    )));
                }
            };
            val = (val << 4) | digit;
        }
        self.pos += 4;
        Ok(val)
    }

    fn parse_string(&mut self) -> Result<String, JsonError> {
        debug_assert_eq!(self.peek(), Some(b'"'));
        self.pos += 1;
        let mut out = String::new();
        let mut chunk_start = self.pos;

        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            if b == b'"' {
                let tail = core::str::from_utf8(&self.src[chunk_start..self.pos])
                    .map_err(|_| JsonError::syntax("Invalid UTF-8 in JSON string".into()))?;
                self.charge(tail.len())?;
                out.push_str(tail);
                self.steps = self.steps.saturating_add(out.len());
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(JsonError::syntax(format!(
                    "Unescaped control character 0x{:02x} in JSON string",
                    b
                )));
            }
            if b == b'\\' {
                let chunk = core::str::from_utf8(&self.src[chunk_start..self.pos])
                    .map_err(|_| JsonError::syntax("Invalid UTF-8 in JSON string".into()))?;
                self.charge(chunk.len())?;
                out.push_str(chunk);
                self.pos += 1;
                let Some(esc) = self.peek() else {
                    return Err(JsonError::syntax(
                        "Unterminated JSON escape sequence".into(),
                    ));
                };
                self.pos += 1;
                match esc {
                    b'"' => {
                        self.charge(1)?;
                        out.push('"');
                    }
                    b'\\' => {
                        self.charge(1)?;
                        out.push('\\');
                    }
                    b'/' => {
                        self.charge(1)?;
                        out.push('/');
                    }
                    b'b' => {
                        self.charge(1)?;
                        out.push('\x08');
                    }
                    b'f' => {
                        self.charge(1)?;
                        out.push('\x0c');
                    }
                    b'n' => {
                        self.charge(1)?;
                        out.push('\n');
                    }
                    b'r' => {
                        self.charge(1)?;
                        out.push('\r');
                    }
                    b't' => {
                        self.charge(1)?;
                        out.push('\t');
                    }
                    b'u' => {
                        let code = self.parse_hex4()?;
                        let ch = if (0xD800..=0xDBFF).contains(&code) {
                            // High surrogate: must be immediately followed by `\u` + low surrogate.
                            if self.src.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return Err(JsonError::syntax(format!(
                                    "Unpaired high UTF-16 surrogate \\u{:04X} in JSON string",
                                    code
                                )));
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err(JsonError::syntax(format!(
                                    "Invalid low UTF-16 surrogate \\u{:04X} following \\u{:04X}",
                                    low, code
                                )));
                            }
                            let cp = 0x10000
                                + (((code as u32) - 0xD800) << 10)
                                + ((low as u32) - 0xDC00);
                            char::from_u32(cp).ok_or_else(|| {
                                JsonError::syntax("Invalid Unicode surrogate pair".into())
                            })?
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err(JsonError::syntax(format!(
                                "Unpaired low UTF-16 surrogate \\u{:04X} in JSON string",
                                code
                            )));
                        } else {
                            char::from_u32(code as u32).ok_or_else(|| {
                                JsonError::syntax(format!(
                                    "Invalid Unicode scalar \\u{:04X} in JSON string",
                                    code
                                ))
                            })?
                        };
                        self.charge(ch.len_utf8())?;
                        out.push(ch);
                    }
                    other => {
                        return Err(JsonError::syntax(format!(
                            "Unsupported JSON escape sequence \\{}",
                            other as char
                        )));
                    }
                }
                chunk_start = self.pos;
            } else {
                self.pos += 1;
            }
        }
        Err(JsonError::syntax("Unterminated JSON string literal".into()))
    }

    fn parse_number(&mut self) -> Result<Data, JsonError> {
        let start = self.pos;
        let mut has_frac_or_exp = false;

        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(JsonError::syntax(
                        "Invalid JSON number: leading zeros are not permitted".into(),
                    ));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(JsonError::syntax(format!(
                    "Invalid JSON number at byte offset {}",
                    start
                )));
            }
        }
        if self.peek() == Some(b'.') {
            has_frac_or_exp = true;
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(JsonError::syntax(
                    "Invalid JSON number: expected digits after decimal point".into(),
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            has_frac_or_exp = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(JsonError::syntax(
                    "Invalid JSON number: expected digits in exponent".into(),
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }

        let raw = core::str::from_utf8(&self.src[start..self.pos])
            .map_err(|_| JsonError::syntax("Invalid UTF-8 in JSON number".into()))?;
        self.steps = self.steps.saturating_add(raw.len());
        self.charge(core::mem::size_of::<Data>() + 16)?;

        if self.exact_ints && !has_frac_or_exp {
            if let Ok(n) = raw.parse::<i64>() {
                return Ok(Data::label("Json-Int", Data::Integer(n)));
            }
        }
        match raw.parse::<f64>() {
            Ok(f) if f.is_finite() => Ok(Data::label("Json-Num", Data::Float(f))),
            Ok(_) => Err(JsonError::syntax(format!(
                "JSON number `{}` overflows finite IEEE 754 Float range",
                raw
            ))),
            Err(_) => Err(JsonError::syntax(format!("Invalid JSON number `{}`", raw))),
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<Data, JsonError> {
        debug_assert_eq!(self.peek(), Some(b'['));
        self.pos += 1;
        if depth > self.max_depth {
            return Err(JsonError::syntax(format!(
                "JSON nesting depth limit ({}) exceeded",
                self.max_depth
            )));
        }
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.charge(core::mem::size_of::<Data>() + 16)?;
            return Ok(Data::label("Json-Arr", Data::list(Vec::new())));
        }
        let mut items = Vec::new();
        loop {
            let val = self.parse_value(depth)?;
            self.charge(core::mem::size_of::<Data>())?;
            items.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    self.charge(core::mem::size_of::<Data>() + 16)?;
                    return Ok(Data::label("Json-Arr", Data::list(items)));
                }
                _ => {
                    return Err(JsonError::syntax(
                        "Expected `,` or `]` in JSON array".into(),
                    ));
                }
            }
        }
    }

    fn format_key_preview(key: &str) -> String {
        const MAX_KEY_PREVIEW_CHARS: usize = 64;
        let mut chars = key.chars();
        let prefix: String = chars.by_ref().take(MAX_KEY_PREVIEW_CHARS).collect();
        if chars.next().is_some() {
            format!("{}...", prefix)
        } else {
            prefix
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<Data, JsonError> {
        use alloc::collections::btree_map::Entry;

        debug_assert_eq!(self.peek(), Some(b'{'));
        self.pos += 1;
        if depth > self.max_depth {
            return Err(JsonError::syntax(format!(
                "JSON nesting depth limit ({}) exceeded",
                self.max_depth
            )));
        }
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.charge(core::mem::size_of::<Data>() + 16)?;
            return Ok(Data::label("Json-Obj", Data::map(BTreeMap::new())));
        }
        let mut map = BTreeMap::new();
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(JsonError::syntax(
                    "Expected string key in JSON object".into(),
                ));
            }
            let key = self.parse_string()?;
            let k_data = Data::string(key);
            if self.reject_duplicate_keys {
                match map.entry(k_data) {
                    Entry::Occupied(occ) => {
                        let dup_key = match occ.key() {
                            Data::String(s) => s.as_str(),
                            _ => "",
                        };
                        return Err(JsonError::syntax(format!(
                            "Duplicate key '{}' in JSON object",
                            Self::format_key_preview(dup_key)
                        )));
                    }
                    Entry::Vacant(vac) => {
                        self.skip_ws();
                        if self.peek() != Some(b':') {
                            let k_str = match vac.key() {
                                Data::String(s) => s.as_str(),
                                _ => "",
                            };
                            return Err(JsonError::syntax(format!(
                                "Expected `:` after JSON object key `{}`",
                                Self::format_key_preview(k_str)
                            )));
                        }
                        self.pos += 1;
                        let val = self.parse_value(depth)?;
                        self.charge(core::mem::size_of::<Data>() * 2 + 24)?;
                        vac.insert(val);
                    }
                }
            } else {
                self.skip_ws();
                if self.peek() != Some(b':') {
                    let k_str = match &k_data {
                        Data::String(s) => s.as_str(),
                        _ => "",
                    };
                    return Err(JsonError::syntax(format!(
                        "Expected `:` after JSON object key `{}`",
                        Self::format_key_preview(k_str)
                    )));
                }
                self.pos += 1;
                let val = self.parse_value(depth)?;
                self.charge(core::mem::size_of::<Data>() * 2 + 24)?;
                map.insert(k_data, val);
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    self.charge(core::mem::size_of::<Data>() + 16)?;
                    return Ok(Data::label("Json-Obj", Data::map(map)));
                }
                _ => {
                    return Err(JsonError::syntax(
                        "Expected `,` or `}` in JSON object".into(),
                    ));
                }
            }
        }
    }
}

fn parse_json_inner(
    input: &str,
    exact_ints: bool,
    reject_duplicate_keys: bool,
    max_depth: usize,
    max_bytes: usize,
    max_steps: usize,
) -> Result<(Data, usize, usize), JsonError> {
    if input.len() > max_steps {
        return Err(JsonError::StepBudget);
    }
    let mut parser = JsonParser::new(
        input,
        exact_ints,
        reject_duplicate_keys,
        max_depth,
        max_bytes,
        max_steps,
    );
    let val = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos < parser.src.len() {
        let ch = parser.char_at(parser.pos).unwrap_or('?');
        return Err(JsonError::syntax(format!(
            "Trailing character `{}` after JSON value",
            ch
        )));
    }
    Ok((val, parser.steps.max(input.len()), parser.used_bytes))
}

/// Parses an RFC 8259 JSON string into a KikkoScript `Json` ADT value,
/// returning `(value, steps, bytes_used)`.
pub(super) fn parse_json(
    input: &str,
    exact_ints: bool,
    max_depth: usize,
    max_bytes: usize,
    max_steps: usize,
) -> Result<(Data, usize, usize), JsonError> {
    parse_json_inner(input, exact_ints, false, max_depth, max_bytes, max_steps)
}

/// Like [`parse_json`], strictly rejecting duplicate keys in any JSON object
/// at arbitrary nesting depth.
pub(super) fn parse_json_strict(
    input: &str,
    exact_ints: bool,
    max_depth: usize,
    max_bytes: usize,
    max_steps: usize,
) -> Result<(Data, usize, usize), JsonError> {
    parse_json_inner(input, exact_ints, true, max_depth, max_bytes, max_steps)
}

fn push_checked(out: &mut String, s: &str, max_bytes: usize) -> Result<(), JsonError> {
    if out.len().saturating_add(s.len()) > max_bytes {
        return Err(JsonError::MemoryLimit(max_bytes));
    }
    out.push_str(s);
    Ok(())
}

fn push_escaped_json_str(out: &mut String, s: &str, max_bytes: usize) -> Result<(), JsonError> {
    push_checked(out, "\"", max_bytes)?;
    let bytes = s.as_bytes();
    let mut chunk_start = 0usize;
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'"' || b == b'\\' || b < 0x20 {
            if idx > chunk_start {
                push_checked(out, &s[chunk_start..idx], max_bytes)?;
            }
            match b {
                b'"' => push_checked(out, "\\\"", max_bytes)?,
                b'\\' => push_checked(out, "\\\\", max_bytes)?,
                0x08 => push_checked(out, "\\b", max_bytes)?,
                0x0C => push_checked(out, "\\f", max_bytes)?,
                b'\n' => push_checked(out, "\\n", max_bytes)?,
                b'\r' => push_checked(out, "\\r", max_bytes)?,
                b'\t' => push_checked(out, "\\t", max_bytes)?,
                ctrl => {
                    let esc = format!("\\u{:04x}", ctrl);
                    push_checked(out, &esc, max_bytes)?;
                }
            }
            chunk_start = idx + 1;
        }
    }
    if chunk_start < s.len() {
        push_checked(out, &s[chunk_start..], max_bytes)?;
    }
    push_checked(out, "\"", max_bytes)
}

fn push_indent(
    out: &mut String,
    level: usize,
    max_bytes: usize,
    steps: &mut usize,
    max_steps: usize,
) -> Result<(), JsonError> {
    let spaces = level.saturating_mul(2);
    *steps = steps.saturating_add(spaces);
    if *steps > max_steps {
        return Err(JsonError::StepBudget);
    }
    if out.len().saturating_add(spaces) > max_bytes {
        return Err(JsonError::MemoryLimit(max_bytes));
    }
    for _ in 0..spaces {
        out.push(' ');
    }
    Ok(())
}

/// Iteratively serializes a KikkoScript `Json` ADT value into RFC 8259 JSON
/// (compact or 2-space pretty-printed), returning `(json_string, steps)`.
///
/// Uses lazy slice/iterator cursor frames (`O(depth)` stack space, zero
/// intermediate `Vec` materialization) and enforces both `max_bytes` and
/// `max_steps` in-flight.
pub(super) fn stringify_json(
    root: &Data,
    pretty: bool,
    max_bytes: usize,
    max_steps: usize,
) -> Result<(String, usize), JsonError> {
    let mut steps_spent = 0usize;
    stringify_json_inner(root, pretty, false, max_bytes, max_steps, &mut steps_spent)
}

/// Like [`stringify_json`], strictly rejecting non-finite `Float` payloads
/// (`NaN`, `+Inf`, `-Inf`) with `JsonError::Type` and recording `steps_spent`
/// even on early error returns so callers can bill VM step budgets accurately.
pub(super) fn stringify_json_strict(
    root: &Data,
    pretty: bool,
    max_bytes: usize,
    max_steps: usize,
    steps_spent: &mut usize,
) -> Result<(String, usize), JsonError> {
    stringify_json_inner(root, pretty, true, max_bytes, max_steps, steps_spent)
}

fn stringify_json_inner(
    root: &Data,
    pretty: bool,
    strict: bool,
    max_bytes: usize,
    max_steps: usize,
    steps_spent: &mut usize,
) -> Result<(String, usize), JsonError> {
    enum Task<'a> {
        Val(&'a Data, usize),
        ArrItems {
            items: &'a [Data],
            idx: usize,
            level: usize,
        },
        ObjItems {
            iter: alloc::collections::btree_map::Iter<'a, Data, Data>,
            first: bool,
            level: usize,
        },
    }

    let task_size = core::mem::size_of::<Task<'_>>().max(1);
    let max_stack_frames = max_bytes.saturating_div(task_size).saturating_add(128);
    let mut out = String::new();
    let mut stack: Vec<Task<'_>> = vec![Task::Val(root, 0)];
    *steps_spent = 0;

    while let Some(task) = stack.pop() {
        *steps_spent = steps_spent.saturating_add(1);
        if *steps_spent > max_steps {
            return Err(JsonError::StepBudget);
        }
        match task {
            Task::ArrItems { items, idx, level } => {
                if idx == items.len() {
                    if pretty {
                        push_checked(&mut out, "\n", max_bytes)?;
                        push_indent(&mut out, level, max_bytes, steps_spent, max_steps)?;
                    }
                    push_checked(&mut out, "]", max_bytes)?;
                } else {
                    if idx > 0 {
                        push_checked(&mut out, if pretty { ",\n" } else { "," }, max_bytes)?;
                    }
                    if pretty {
                        push_indent(&mut out, level + 1, max_bytes, steps_spent, max_steps)?;
                    }
                    let item = &items[idx];
                    if stack.len().saturating_add(2) > max_stack_frames {
                        return Err(JsonError::MemoryLimit(max_bytes));
                    }
                    stack.push(Task::ArrItems {
                        items,
                        idx: idx + 1,
                        level,
                    });
                    stack.push(Task::Val(item, level + 1));
                }
            }
            Task::ObjItems {
                mut iter,
                first,
                level,
            } => {
                if let Some((k, v)) = iter.next() {
                    let Data::String(ks) = k else {
                        return Err(JsonError::type_error(format!(
                            "`Json-Obj` expects String keys, found '{}'",
                            k.format_preview(128)
                        )));
                    };
                    if !first {
                        push_checked(&mut out, if pretty { ",\n" } else { "," }, max_bytes)?;
                    }
                    if pretty {
                        push_indent(&mut out, level + 1, max_bytes, steps_spent, max_steps)?;
                    }
                    *steps_spent = steps_spent.saturating_add(ks.len());
                    if *steps_spent > max_steps {
                        return Err(JsonError::StepBudget);
                    }
                    push_escaped_json_str(&mut out, ks.as_str(), max_bytes)?;
                    push_checked(&mut out, if pretty { ": " } else { ":" }, max_bytes)?;
                    if stack.len().saturating_add(2) > max_stack_frames {
                        return Err(JsonError::MemoryLimit(max_bytes));
                    }
                    stack.push(Task::ObjItems {
                        iter,
                        first: false,
                        level,
                    });
                    stack.push(Task::Val(v, level + 1));
                } else {
                    if pretty {
                        push_checked(&mut out, "\n", max_bytes)?;
                        push_indent(&mut out, level, max_bytes, steps_spent, max_steps)?;
                    }
                    push_checked(&mut out, "}", max_bytes)?;
                }
            }
            Task::Val(val, level) => {
                let Data::Label(lbl) = val else {
                    return Err(JsonError::type_error(format!(
                        "`json-stringify` expects a `Json` value, found '{}'",
                        val.format_preview(128)
                    )));
                };
                if lbl.opaque().is_some() {
                    return Err(JsonError::type_error(format!(
                        "`json-stringify` expects an unsealed `Json` value, found opaque '{}'",
                        val.format_preview(128)
                    )));
                }
                match lbl.0.as_str() {
                    "Json-Null" => push_checked(&mut out, "null", max_bytes)?,
                    "Json-Bool" => match lbl.1 {
                        Data::Boolean(true) => push_checked(&mut out, "true", max_bytes)?,
                        Data::Boolean(false) => push_checked(&mut out, "false", max_bytes)?,
                        ref other => {
                            return Err(JsonError::type_error(format!(
                                "`Json-Bool` expects a Bool payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "Json-Int" => match lbl.1 {
                        Data::Integer(n) => {
                            let mut buf = String::new();
                            let _ = write!(buf, "{}", n);
                            push_checked(&mut out, &buf, max_bytes)?;
                        }
                        ref other => {
                            return Err(JsonError::type_error(format!(
                                "`Json-Int` expects an Int payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "Json-Num" => match lbl.1 {
                        Data::Float(f) => {
                            if !f.is_finite() {
                                if strict {
                                    return Err(JsonError::type_error(
                                        "cannot serialize non-finite Float (NaN or Inf) in strict JSON"
                                            .to_string(),
                                    ));
                                }
                                push_checked(&mut out, "null", max_bytes)?;
                            } else if f == 0.0 {
                                push_checked(&mut out, "0", max_bytes)?;
                            } else {
                                let mut buf = String::new();
                                let _ = write!(buf, "{}", f);
                                push_checked(&mut out, &buf, max_bytes)?;
                            }
                        }
                        Data::Integer(n) => {
                            let mut buf = String::new();
                            let _ = write!(buf, "{}", n);
                            push_checked(&mut out, &buf, max_bytes)?;
                        }
                        ref other => {
                            return Err(JsonError::type_error(format!(
                                "`Json-Num` expects a Float payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "Json-Str" => match &lbl.1 {
                        Data::String(s) => {
                            *steps_spent = steps_spent.saturating_add(s.len());
                            if *steps_spent > max_steps {
                                return Err(JsonError::StepBudget);
                            }
                            push_escaped_json_str(&mut out, s.as_str(), max_bytes)?;
                        }
                        other => {
                            return Err(JsonError::type_error(format!(
                                "`Json-Str` expects a String payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "Json-Arr" => match &lbl.1 {
                        Data::List(xs) => {
                            if xs.is_empty() {
                                push_checked(&mut out, "[]", max_bytes)?;
                            } else {
                                push_checked(
                                    &mut out,
                                    if pretty { "[\n" } else { "[" },
                                    max_bytes,
                                )?;
                                if stack.len().saturating_add(1) > max_stack_frames {
                                    return Err(JsonError::MemoryLimit(max_bytes));
                                }
                                stack.push(Task::ArrItems {
                                    items: xs.as_slice(),
                                    idx: 0,
                                    level,
                                });
                            }
                        }
                        other => {
                            return Err(JsonError::type_error(format!(
                                "`Json-Arr` expects a List payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "Json-Obj" => match &lbl.1 {
                        Data::Map(m) => {
                            if m.is_empty() {
                                push_checked(&mut out, "{}", max_bytes)?;
                            } else {
                                push_checked(
                                    &mut out,
                                    if pretty { "{\n" } else { "{" },
                                    max_bytes,
                                )?;
                                if stack.len().saturating_add(1) > max_stack_frames {
                                    return Err(JsonError::MemoryLimit(max_bytes));
                                }
                                stack.push(Task::ObjItems {
                                    iter: m.iter(),
                                    first: true,
                                    level,
                                });
                            }
                        }
                        other => {
                            return Err(JsonError::type_error(format!(
                                "`Json-Obj` expects a Map payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    other => {
                        return Err(JsonError::type_error(format!(
                            "`json-stringify` encountered unknown `Json` constructor `{}`",
                            other
                        )));
                    }
                }
            }
        }
    }
    let total_steps = (*steps_spent).max(out.len());
    *steps_spent = total_steps;
    Ok((out, total_steps))
}

/// Pure `#![no_std]` + `alloc` RFC 8259 JSON value backed by the same verified
/// parser and string escaper used by `std.json`.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    /// Looks up a field when `self` is a [`JsonValue::Object`].
    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        match self {
            JsonValue::Object(map) => map.get(key),
            _ => None,
        }
    }

    /// Returns the inner string slice when `self` is a [`JsonValue::Str`].
    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Returns the inner slice when `self` is a [`JsonValue::Array`].
    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            JsonValue::Array(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }

    /// Returns a non-negative integer as `usize` when `self` is a [`JsonValue::Int`].
    pub fn as_usize(&self) -> Option<usize> {
        match self {
            JsonValue::Int(n) if *n >= 0 => Some(*n as usize),
            _ => None,
        }
    }

    /// Serializes `self` into compact RFC 8259 JSON (iteratively, zero stack overflow).
    pub fn to_string_compact(&self) -> String {
        stringify_value(self)
    }

    /// Serializes `self` into pretty-printed RFC 8259 JSON.
    pub fn to_string_pretty(&self) -> String {
        stringify_value_pretty(self)
    }
}

fn data_to_json_value(root: &Data) -> Result<JsonValue, JsonError> {
    enum BuildFrame<'a> {
        Array {
            items: &'a [Data],
            idx: usize,
            built: Vec<JsonValue>,
        },
        Object {
            iter: alloc::collections::btree_map::Iter<'a, Data, Data>,
            pending_key: Option<String>,
            built: BTreeMap<String, JsonValue>,
        },
    }

    let mut frames: Vec<BuildFrame<'_>> = Vec::new();
    let mut cur: Option<&Data> = Some(root);
    let mut produced: Option<JsonValue> = None;

    loop {
        if let Some(val) = cur.take() {
            let Data::Label(lbl) = val else {
                return Err(JsonError::type_error(
                    "Internal JSON AST expected a `Json` ADT value".into(),
                ));
            };
            match lbl.0.as_str() {
                "Json-Null" => produced = Some(JsonValue::Null),
                "Json-Bool" => match lbl.1 {
                    Data::Boolean(b) => produced = Some(JsonValue::Bool(b)),
                    _ => return Err(JsonError::type_error("Invalid `Json-Bool` payload".into())),
                },
                "Json-Int" => match lbl.1 {
                    Data::Integer(n) => produced = Some(JsonValue::Int(n)),
                    _ => return Err(JsonError::type_error("Invalid `Json-Int` payload".into())),
                },
                "Json-Num" => match lbl.1 {
                    Data::Float(f) => produced = Some(JsonValue::Float(f)),
                    Data::Integer(n) => produced = Some(JsonValue::Int(n)),
                    _ => return Err(JsonError::type_error("Invalid `Json-Num` payload".into())),
                },
                "Json-Str" => match &lbl.1 {
                    Data::String(s) => produced = Some(JsonValue::Str(s.as_str().to_string())),
                    _ => return Err(JsonError::type_error("Invalid `Json-Str` payload".into())),
                },
                "Json-Arr" => match &lbl.1 {
                    Data::List(xs) => {
                        if xs.is_empty() {
                            produced = Some(JsonValue::Array(Vec::new()));
                        } else {
                            frames.push(BuildFrame::Array {
                                items: xs.as_slice(),
                                idx: 1,
                                built: Vec::with_capacity(xs.len()),
                            });
                            cur = Some(&xs[0]);
                            continue;
                        }
                    }
                    _ => return Err(JsonError::type_error("Invalid `Json-Arr` payload".into())),
                },
                "Json-Obj" => match &lbl.1 {
                    Data::Map(m) => {
                        let mut iter = m.iter();
                        if let Some((k, v)) = iter.next() {
                            let Data::String(ks) = k else {
                                return Err(JsonError::type_error("Invalid `Json-Obj` key".into()));
                            };
                            frames.push(BuildFrame::Object {
                                iter,
                                pending_key: Some(ks.as_str().to_string()),
                                built: BTreeMap::new(),
                            });
                            cur = Some(v);
                            continue;
                        } else {
                            produced = Some(JsonValue::Object(BTreeMap::new()));
                        }
                    }
                    _ => return Err(JsonError::type_error("Invalid `Json-Obj` payload".into())),
                },
                _ => return Err(JsonError::type_error("Unknown `Json` variant".into())),
            }
        }

        let Some(val) = produced.take() else {
            return Err(JsonError::type_error("Internal JSON conversion state error".into()));
        };
        let Some(top) = frames.last_mut() else {
            return Ok(val);
        };
        match top {
            BuildFrame::Array { items, idx, built } => {
                built.push(val);
                if *idx < items.len() {
                    let next = &items[*idx];
                    *idx += 1;
                    cur = Some(next);
                } else if let Some(BuildFrame::Array { built, .. }) = frames.pop() {
                    produced = Some(JsonValue::Array(built));
                }
            }
            BuildFrame::Object {
                iter,
                pending_key,
                built,
            } => {
                if let Some(key) = pending_key.take() {
                    built.insert(key, val);
                }
                if let Some((k, v)) = iter.next() {
                    let Data::String(ks) = k else {
                        return Err(JsonError::type_error("Invalid `Json-Obj` key".into()));
                    };
                    *pending_key = Some(ks.as_str().to_string());
                    cur = Some(v);
                } else if let Some(BuildFrame::Object { built, .. }) = frames.pop() {
                    produced = Some(JsonValue::Object(built));
                }
            }
        }
    }
}

/// Parses an RFC 8259 JSON document into a [`JsonValue`] with lossless 64-bit
/// integer support (`MAX_JSON_DEPTH` depth limit, 64 MiB default allocation cap).
pub fn parse_value(input: &str) -> Result<JsonValue, JsonError> {
    parse_value_with_limits(input, MAX_JSON_DEPTH, 64 * 1024 * 1024)
}

/// Parses an RFC 8259 JSON document into a [`JsonValue`] with explicit nesting
/// depth (clamped to a stack-safe ceiling of 256) and memory caps.
pub fn parse_value_with_limits(
    input: &str,
    max_depth: usize,
    max_bytes: usize,
) -> Result<JsonValue, JsonError> {
    let capped_depth = max_depth.min(MAX_SAFE_JSON_DEPTH);
    let (data, _, _) = parse_json(input, true, capped_depth, max_bytes, usize::MAX)?;
    data_to_json_value(&data)
}

/// Parses an RFC 8259 JSON document into a [`JsonValue`] with lossless 64-bit
/// integer support, strictly rejecting duplicate object keys at any nesting
/// depth (`MAX_JSON_DEPTH` depth limit, 64 MiB default allocation cap).
pub fn parse_value_strict(input: &str) -> Result<JsonValue, JsonError> {
    parse_value_strict_with_limits(input, MAX_JSON_DEPTH, 64 * 1024 * 1024)
}

/// Like [`parse_value_with_limits`], strictly rejecting duplicate keys in any
/// JSON object at arbitrary nesting depth.
pub fn parse_value_strict_with_limits(
    input: &str,
    max_depth: usize,
    max_bytes: usize,
) -> Result<JsonValue, JsonError> {
    let capped_depth = max_depth.min(MAX_SAFE_JSON_DEPTH);
    let (data, _, _) = parse_json_strict(input, true, capped_depth, max_bytes, usize::MAX)?;
    data_to_json_value(&data)
}

/// Escapes `s` as a quoted RFC 8259 JSON string literal.
pub fn escape_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    let _ = push_escaped_json_str(&mut out, s, usize::MAX);
    out
}

fn stringify_value_inner(val: &JsonValue, pretty: bool) -> String {
    enum Task<'a> {
        Val(&'a JsonValue, usize),
        ArrItems {
            items: &'a [JsonValue],
            idx: usize,
            level: usize,
        },
        ObjItems {
            iter: alloc::collections::btree_map::Iter<'a, String, JsonValue>,
            first: bool,
            level: usize,
        },
    }

    let push_spaces = |out: &mut String, level: usize| {
        for _ in 0..level {
            out.push_str("  ");
        }
    };

    let mut out = String::new();
    let mut stack: Vec<Task<'_>> = vec![Task::Val(val, 0)];
    while let Some(task) = stack.pop() {
        match task {
            Task::ArrItems { items, idx, level } => {
                if idx == items.len() {
                    if pretty {
                        out.push('\n');
                        push_spaces(&mut out, level);
                    }
                    out.push(']');
                } else {
                    if idx > 0 {
                        out.push_str(if pretty { ",\n" } else { "," });
                    }
                    if pretty {
                        push_spaces(&mut out, level + 1);
                    }
                    let item = &items[idx];
                    stack.push(Task::ArrItems {
                        items,
                        idx: idx + 1,
                        level,
                    });
                    stack.push(Task::Val(item, level + 1));
                }
            }
            Task::ObjItems {
                mut iter,
                first,
                level,
            } => {
                if let Some((k, v)) = iter.next() {
                    if !first {
                        out.push_str(if pretty { ",\n" } else { "," });
                    }
                    if pretty {
                        push_spaces(&mut out, level + 1);
                    }
                    let _ = push_escaped_json_str(&mut out, k, usize::MAX);
                    out.push_str(if pretty { ": " } else { ":" });
                    stack.push(Task::ObjItems {
                        iter,
                        first: false,
                        level,
                    });
                    stack.push(Task::Val(v, level + 1));
                } else {
                    if pretty {
                        out.push('\n');
                        push_spaces(&mut out, level);
                    }
                    out.push('}');
                }
            }
            Task::Val(node, level) => match node {
                JsonValue::Null => out.push_str("null"),
                JsonValue::Bool(true) => out.push_str("true"),
                JsonValue::Bool(false) => out.push_str("false"),
                JsonValue::Int(n) => {
                    let _ = write!(out, "{}", n);
                }
                JsonValue::Float(f) => {
                    if !f.is_finite() {
                        out.push_str("null");
                    } else if *f == 0.0 {
                        out.push('0');
                    } else {
                        let _ = write!(out, "{}", f);
                    }
                }
                JsonValue::Str(s) => {
                    let _ = push_escaped_json_str(&mut out, s, usize::MAX);
                }
                JsonValue::Array(xs) => {
                    if xs.is_empty() {
                        out.push_str("[]");
                    } else {
                        out.push_str(if pretty { "[\n" } else { "[" });
                        stack.push(Task::ArrItems {
                            items: xs.as_slice(),
                            idx: 0,
                            level,
                        });
                    }
                }
                JsonValue::Object(map) => {
                    if map.is_empty() {
                        out.push_str("{}");
                    } else {
                        out.push_str(if pretty { "{\n" } else { "{" });
                        stack.push(Task::ObjItems {
                            iter: map.iter(),
                            first: true,
                            level,
                        });
                    }
                }
            },
        }
    }
    out
}

/// Serializes a [`JsonValue`] into compact RFC 8259 JSON.
pub fn stringify_value(val: &JsonValue) -> String {
    stringify_value_inner(val, false)
}

/// Serializes a [`JsonValue`] into pretty-printed RFC 8259 JSON.
pub fn stringify_value_pretty(val: &JsonValue) -> String {
    stringify_value_inner(val, true)
}
