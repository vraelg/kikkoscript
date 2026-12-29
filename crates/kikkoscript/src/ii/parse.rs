//! `#![no_std]` + `alloc` strict inert parser for `.ii` documents.

use core::str::FromStr;

use crate::{
    common::{Data, Rat},
    compat::*,
    compiler::lex::{
        compute_multiquote_dedent, decode_escape_at, find_multi_quote_close, matched_indent_len,
        EscapeError,
    },
};

use super::{ii_value_to_data, measure_ii_value, scan_ident_tail, IIBudget, IIError, IIValue, TagRegistry};

/// Validates a canonical `.ii` tag name (without leading `#`), such as
/// `"inst"`, `"uuid"`, `"db/secret"`, or `"net.tls/cert"`.
pub fn is_valid_tag_name(name: &str) -> bool {
    let mut chars = name.chars().peekable();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_alphabetic() {
        return false;
    }
    let bytes = name.as_bytes();
    let mut pos = first.len_utf8();
    pos = scan_ident_tail(name, pos);
    let mut saw_slash = false;
    while pos < bytes.len() {
        if bytes[pos] == b'.' && !saw_slash {
            pos += 1;
            let Some(ch) = name[pos..].chars().next() else {
                return false;
            };
            if !(ch.is_alphabetic() || ch == '_') {
                return false;
            }
            pos = scan_ident_tail(name, pos + ch.len_utf8());
        } else if bytes[pos] == b'/' && !saw_slash {
            saw_slash = true;
            pos += 1;
            let Some(ch) = name[pos..].chars().next() else {
                return false;
            };
            if !(ch.is_alphabetic() || ch == '_') {
                return false;
            }
            pos = scan_ident_tail(name, pos + ch.len_utf8());
        } else {
            return false;
        }
    }
    pos == bytes.len()
}

/// Validates a strict RFC 3339 timestamp (`YYYY-MM-DDTHH:MM:SS(.frac)?(Z|[+-]HH:MM)`),
/// including Gregorian leap-year calendar day checks.
pub fn is_valid_inst(s: &str) -> bool {
    let b = s.as_bytes();
    // Minimum: "YYYY-MM-DDTHH:MM:SSZ" (20 bytes)
    if b.len() < 20 {
        return false;
    }
    let parse_2 = |i: usize| -> Option<u32> {
        let d0 = b.get(i)?;
        let d1 = b.get(i + 1)?;
        if d0.is_ascii_digit() && d1.is_ascii_digit() {
            Some(((d0 - b'0') as u32) * 10 + ((d1 - b'0') as u32))
        } else {
            None
        }
    };
    let parse_4 = |i: usize| -> Option<u32> {
        let hi = parse_2(i)?;
        let lo = parse_2(i + 2)?;
        Some(hi * 100 + lo)
    };

    let Some(year) = parse_4(0) else {
        return false;
    };
    if b[4] != b'-' {
        return false;
    }
    let Some(month) = parse_2(5) else {
        return false;
    };
    if b[7] != b'-' {
        return false;
    }
    let Some(day) = parse_2(8) else {
        return false;
    };
    if !matches!(b[10], b'T' | b't') {
        return false;
    }
    let Some(hour) = parse_2(11) else {
        return false;
    };
    if b[13] != b':' {
        return false;
    }
    let Some(minute) = parse_2(14) else {
        return false;
    };
    if b[16] != b':' {
        return false;
    }
    let Some(second) = parse_2(17) else {
        return false;
    };

    if !(1..=12).contains(&month) {
        return false;
    }
    let is_leap = (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0);
    let max_day = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => if is_leap { 29 } else { 28 },
        _ => return false,
    };
    if day < 1 || day > max_day {
        return false;
    }
    if hour > 23 || minute > 59 || second > 60 {
        return false;
    }

    let mut pos = 19;
    if pos < b.len() && b[pos] == b'.' {
        pos += 1;
        let frac_start = pos;
        while pos < b.len() && b[pos].is_ascii_digit() {
            pos += 1;
        }
        if pos == frac_start {
            return false;
        }
    }

    if pos >= b.len() {
        return false;
    }
    match b[pos] {
        b'Z' | b'z' => pos + 1 == b.len(),
        b'+' | b'-' => {
            if pos + 6 != b.len() || b[pos + 3] != b':' {
                return false;
            }
            let Some(oh) = parse_2(pos + 1) else {
                return false;
            };
            let Some(om) = parse_2(pos + 4) else {
                return false;
            };
            oh <= 23 && om <= 59
        }
        _ => false,
    }
}

/// Validates a canonical 36-character RFC 4122 / RFC 9562 hex UUID
/// (`8-4-4-4-12`).
pub fn is_valid_uuid(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() != 36 {
        return false;
    }
    for (idx, &byte) in b.iter().enumerate() {
        if matches!(idx, 8 | 13 | 18 | 23) {
            if byte != b'-' {
                return false;
            }
        } else if !byte.is_ascii_hexdigit() {
            return false;
        }
    }
    true
}

fn parse_rat_tag_payload(s: &str) -> Result<Rat, IIError> {
    if s.is_empty() || s.len() > 96 {
        return Err(IIError::syntax(
            "Invalid `#rat` literal: expected `\"num/den\"` or `\"num\"`".into(),
        ));
    }
    if let Some((num_s, den_s)) = s.split_once('/') {
        if num_s.is_empty() || den_s.is_empty() || den_s.starts_with(['+', '-']) {
            return Err(IIError::syntax(format!(
                "Invalid `#rat` rational payload `{}`",
                s
            )));
        }
        let num = i128::from_str(num_s)
            .map_err(|_| IIError::syntax(format!("Invalid `#rat` numerator `{}`", num_s)))?;
        let den = u128::from_str(den_s)
            .map_err(|_| IIError::syntax(format!("Invalid `#rat` denominator `{}`", den_s)))?;
        Rat::from_raw_parts(num, den).map_err(|e| IIError::syntax(format!("Invalid `#rat`: {}", e)))
    } else {
        let num = i128::from_str(s)
            .map_err(|_| IIError::syntax(format!("Invalid `#rat` integer `{}`", s)))?;
        Rat::from_raw_parts(num, 1).map_err(|e| IIError::syntax(format!("Invalid `#rat`: {}", e)))
    }
}

fn parse_float_tag_payload(s: &str) -> Result<f64, IIError> {
    match s {
        "NaN" => Ok(f64::NAN),
        "inf" => Ok(f64::INFINITY),
        "-inf" => Ok(f64::NEG_INFINITY),
        _ => Err(IIError::syntax(format!(
            "Invalid `#float` payload `{}` (expected `\"NaN\"`, `\"inf\"`, or `\"-inf\"`)",
            s
        ))),
    }
}

struct IIParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    tags: Option<&'a TagRegistry>,
    max_depth: usize,
    budget: IIBudget,
}

impl<'a> IIParser<'a> {
    fn new(
        input: &'a str,
        tags: Option<&'a TagRegistry>,
        max_depth: usize,
        max_bytes: usize,
        max_steps: usize,
    ) -> Self {
        Self {
            src: input,
            bytes: input.as_bytes(),
            pos: 0,
            tags,
            max_depth,
            budget: IIBudget::new(max_bytes, max_steps, 0),
        }
    }

    #[inline]
    fn charge_steps(&mut self, delta: usize) -> Result<(), IIError> {
        self.budget.charge_steps(delta)
    }

    #[inline]
    fn charge_bytes(&mut self, delta: usize) -> Result<(), IIError> {
        self.budget.charge_bytes(delta)
    }

    fn line_col(&self, offset: usize) -> (usize, usize) {
        let clamped = offset.min(self.bytes.len());
        let mut line = 1usize;
        let mut col = 1usize;
        for &b in &self.bytes[..clamped] {
            if b == b'\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        }
        (line, col)
    }

    fn syntax_at(&self, offset: usize, msg: impl Into<String>) -> IIError {
        let (line, col) = self.line_col(offset);
        IIError::syntax(format!("line {} col {}: {}", line, col, msg.into()))
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn peek_char(&self) -> Option<char> {
        self.src.get(self.pos..)?.chars().next()
    }

    fn scan_comment_end(&mut self, start_after_semi: usize) -> Result<usize, IIError> {
        let mut scan = start_after_semi;
        while scan < self.bytes.len() && self.bytes[scan] != b'\n' {
            let b = self.bytes[scan];
            if b == b'\r' {
                if scan + 1 < self.bytes.len() && self.bytes[scan + 1] == b'\n' {
                    scan += 1;
                    if (scan - start_after_semi) % 64 == 0 {
                        self.charge_steps(64)?;
                    }
                    continue;
                }
                return Err(self.syntax_at(
                    scan,
                    "Unescaped control character 0x0d in ii comment",
                ));
            }
            if b == 0x7F || (b < 0x20 && b != b'\t') {
                return Err(self.syntax_at(
                    scan,
                    format!("Unescaped control character 0x{:02x} in ii comment", b),
                ));
            }
            scan += 1;
            if (scan - start_after_semi) % 64 == 0 {
                self.charge_steps(64)?;
            }
        }
        let rem = (scan - start_after_semi) % 64;
        if rem > 0 {
            self.charge_steps(rem)?;
        }
        Ok(scan)
    }

    fn skip_ws_and_comments(&mut self) -> Result<(), IIError> {
        let mut ws_acc = 0usize;
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => {
                    self.pos += 1;
                    ws_acc += 1;
                    if ws_acc == 64 {
                        self.charge_steps(64)?;
                        ws_acc = 0;
                    }
                }
                b';' => {
                    ws_acc += 1;
                    if ws_acc == 64 {
                        self.charge_steps(64)?;
                        ws_acc = 0;
                    }
                    self.pos = self.scan_comment_end(self.pos + 1)?;
                }
                _ => break,
            }
        }
        if ws_acc > 0 {
            self.charge_steps(ws_acc)?;
        }
        Ok(())
    }

    /// Consumes leading whitespace, comments, and any `#_` discarded forms
    /// iteratively (never recursing on stacked `#_ #_ ...` chains). Returns
    /// `true` if at least one `#_` form was discarded.
    fn skip_ws_and_discards(&mut self, depth: usize, in_record_entry: bool) -> Result<bool, IIError> {
        let mut discarded_any = false;
        loop {
            self.skip_ws_and_comments()?;
            if self.pos + 1 < self.bytes.len()
                && self.bytes[self.pos] == b'#'
                && self.bytes[self.pos + 1] == b'_'
            {
                discarded_any = true;
                self.discard_forms(depth, in_record_entry)?;
                continue;
            }
            break;
        }
        Ok(discarded_any)
    }

    fn discard_forms(&mut self, depth: usize, in_record_entry: bool) -> Result<(), IIError> {
        let mut pending = 0usize;
        let mut last_discard_pos = self.pos;
        loop {
            self.skip_ws_and_comments()?;
            if self.pos + 1 < self.bytes.len()
                && self.bytes[self.pos] == b'#'
                && self.bytes[self.pos + 1] == b'_'
            {
                last_discard_pos = self.pos;
                self.pos += 2;
                pending += 1;
                self.charge_steps(4)?;
                continue;
            }
            if pending == 0 {
                return Ok(());
            }
            if self.pos >= self.bytes.len() {
                return Err(self.syntax_at(last_discard_pos, "Expected a form to discard after `#_`"));
            }
            if matches!(self.bytes[self.pos], b')' | b']' | b'}' | b',') {
                return Err(self.syntax_at(
                    self.pos,
                    format!(
                        "Expected a form to discard after `#_`, found `{}`",
                        self.bytes[self.pos] as char
                    ),
                ));
            }
            // In record field-entry position, `#_ field = value` discards the
            // entire field entry cleanly; otherwise discard a normal `.ii` value.
            if in_record_entry {
                if let Some(pos_after_eq) = self.looks_like_record_field_entry()? {
                    self.pos = pos_after_eq;
                    self.skip_ws_and_discards(depth + 1, false)?;
                }
            }
            let _ = self.parse_value_no_discard(depth + 1, true)?;
            pending -= 1;
            if pending == 0 {
                return Ok(());
            }
        }
    }

    fn looks_like_record_field_entry(&mut self) -> Result<Option<usize>, IIError> {
        let Some(ch) = self.peek_char() else {
            return Ok(None);
        };
        if !((ch.is_alphabetic() && ch.is_lowercase()) || ch == '_') {
            return Ok(None);
        }
        let end = scan_ident_tail(self.src, self.pos + ch.len_utf8());
        let word = &self.src[self.pos..end];
        if matches!(word, "true" | "false") {
            // `true`/`false` are boolean literals, not record field names.
            return Ok(None);
        }
        self.charge_steps(end - self.pos)?;
        let mut scan = end;
        let mut ws_acc = 0usize;
        while scan < self.bytes.len() {
            match self.bytes[scan] {
                b' ' | b'\t' | b'\n' | b'\r' => {
                    scan += 1;
                    ws_acc += 1;
                    if ws_acc == 64 {
                        self.charge_steps(64)?;
                        ws_acc = 0;
                    }
                }
                b';' => {
                    ws_acc += 1;
                    if ws_acc == 64 {
                        self.charge_steps(64)?;
                        ws_acc = 0;
                    }
                    scan = self.scan_comment_end(scan + 1)?;
                }
                b'=' => {
                    if ws_acc > 0 {
                        self.charge_steps(ws_acc)?;
                    }
                    return Ok(Some(scan + 1));
                }
                _ => {
                    if ws_acc > 0 {
                        self.charge_steps(ws_acc)?;
                    }
                    return Ok(None);
                }
            }
        }
        if ws_acc > 0 {
            self.charge_steps(ws_acc)?;
        }
        Ok(None)
    }

    fn parse_document(&mut self) -> Result<IIValue, IIError> {
        self.skip_ws_and_discards(0, false)?;
        if self.pos >= self.bytes.len() {
            return Err(self.syntax_at(self.pos, "Unexpected end of ii input"));
        }
        let val = self.parse_value_no_discard(0, false)?;
        self.skip_ws_and_discards(0, false)?;
        if self.pos < self.bytes.len() {
            return Err(self.syntax_at(self.pos, "Unexpected trailing token after ii value"));
        }
        Ok(val)
    }

    fn parse_value(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        self.skip_ws_and_discards(depth, false)?;
        self.parse_value_no_discard(depth, discarded)
    }

    fn parse_value_no_discard(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        self.charge_steps(4)?;
        if depth > self.max_depth {
            return Err(self.syntax_at(
                self.pos,
                format!("ii nesting depth limit ({}) exceeded", self.max_depth),
            ));
        }
        let start = self.pos;
        let Some(b) = self.peek() else {
            return Err(self.syntax_at(start, "Unexpected end of ii input"));
        };
        match b {
            b'(' => self.parse_unit_or_group(depth, discarded),
            b'[' => self.parse_list(depth + 1, discarded),
            b'{' => self.parse_map(None, depth + 1, discarded),
            b'#' => self.parse_hash_form(depth, discarded),
            b':' => self.parse_keyword(discarded),
            b'"' => {
                let s = self.parse_double_string(discarded)?;
                if !discarded {
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                }
                Ok(IIValue::Str(s))
            }
            b'\'' => {
                let s = self.parse_single_string(discarded)?;
                if !discarded {
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                }
                Ok(IIValue::Str(s))
            }
            b'-' | b'+' | b'0'..=b'9' => self.parse_number(discarded),
            _ => {
                let ch = self.peek_char().unwrap();
                if ch.is_alphabetic() && ch.is_uppercase() {
                    self.parse_label_form(depth, discarded)
                } else if ch.is_alphabetic() || ch == '_' {
                    self.parse_lower_word(discarded)
                } else {
                    Err(self.syntax_at(start, format!("Unexpected character `{}` in ii input", ch)))
                }
            }
        }
    }

    fn parse_unit_or_group(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        let open_pos = self.pos;
        self.pos += 1; // '('
        self.skip_ws_and_discards(depth + 1, false)?;
        if self.peek() == Some(b')') {
            self.pos += 1;
            if !discarded {
                self.charge_bytes(core::mem::size_of::<IIValue>())?;
            }
            return Ok(IIValue::Unit);
        }
        let inner = self.parse_value_no_discard(depth + 1, discarded)?;
        self.skip_ws_and_discards(depth + 1, false)?;
        if self.peek() != Some(b')') {
            return Err(self.syntax_at(
                open_pos,
                "Expected closing `)` for parenthesized ii value",
            ));
        }
        self.pos += 1;
        Ok(inner)
    }

    fn parse_lower_word(&mut self, discarded: bool) -> Result<IIValue, IIError> {
        let start = self.pos;
        let ch = self.peek_char().unwrap();
        let end = scan_ident_tail(self.src, start + ch.len_utf8());
        self.charge_steps(end - start)?;
        let word = &self.src[start..end];
        self.pos = end;
        match word {
            "true" => {
                if !discarded {
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                }
                Ok(IIValue::Bool(true))
            }
            "false" => {
                if !discarded {
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                }
                Ok(IIValue::Bool(false))
            }
            other => Err(self.syntax_at(
                start,
                format!(
                    "Unexpected identifier `{}` in inert ii data (only `true`, `false`, `Some`, `None`, keywords `:k`, tags `#t`, and nominal `Record {{ ... }}` are permitted)",
                    other
                ),
            )),
        }
    }

    fn parse_label_form(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        let start = self.pos;
        let ch = self.peek_char().unwrap();
        let end = scan_ident_tail(self.src, start + ch.len_utf8());
        self.charge_steps(end - start)?;
        let label = &self.src[start..end];
        self.pos = end;
        match label {
            "None" => {
                if !discarded {
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                }
                Ok(IIValue::None)
            }
            "Some" => {
                self.skip_ws_and_discards(depth + 1, false)?;
                if self.pos >= self.bytes.len()
                    || matches!(self.bytes[self.pos], b')' | b']' | b'}' | b',')
                {
                    return Err(self.syntax_at(start, "Expected a value after `Some`"));
                }
                let inner = self.parse_value_no_discard(depth + 1, discarded)?;
                if !discarded {
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                }
                Ok(IIValue::Some(Box::new(inner)))
            }
            rec_name => {
                self.skip_ws_and_comments()?;
                if self.peek() != Some(b'{') {
                    return Err(self.syntax_at(
                        start,
                        format!(
                            "Expected `{{` after nominal record name `{}` (e.g. `{} {{ field = value }}`)",
                            rec_name, rec_name
                        ),
                    ));
                }
                self.parse_record(rec_name, depth + 1, discarded)
            }
        }
    }

    fn parse_record_field_name(&mut self) -> Result<&'a str, IIError> {
        let start = self.pos;
        let Some(ch) = self.peek_char() else {
            return Err(self.syntax_at(start, "Expected record field name"));
        };
        if !((ch.is_alphabetic() && ch.is_lowercase()) || ch == '_') {
            return Err(self.syntax_at(
                start,
                format!(
                    "Expected lowercase record field name, found `{}`",
                    ch
                ),
            ));
        }
        let end = scan_ident_tail(self.src, start + ch.len_utf8());
        self.charge_steps(end - start)?;
        let name = &self.src[start..end];
        if matches!(name, "true" | "false") {
            return Err(self.syntax_at(
                start,
                format!("Boolean literal `{}` cannot be used as a record field name", name),
            ));
        }
        self.pos = end;
        Ok(name)
    }

    fn parse_record(
        &mut self,
        name: &'a str,
        depth: usize,
        discarded: bool,
    ) -> Result<IIValue, IIError> {
        if depth > self.max_depth {
            return Err(self.syntax_at(
                self.pos,
                format!("ii nesting depth limit ({}) exceeded", self.max_depth),
            ));
        }
        let open_pos = self.pos;
        self.pos += 1; // '{'
        let mut fields = BTreeMap::new();
        let owned_name = if !discarded {
            self.charge_bytes(core::mem::size_of::<IIValue>() + name.len())?;
            name.to_string()
        } else {
            String::new()
        };
        let mut need_comma_check = false;
        loop {
            let discarded_here = self.skip_ws_and_discards(depth, true)?;
            if discarded_here && self.peek() == Some(b',') {
                self.pos += 1;
                need_comma_check = false;
                continue;
            }
            if self.peek() == Some(b'}') {
                self.pos += 1;
                return Ok(if discarded {
                    IIValue::Unit
                } else {
                    IIValue::Record {
                        name: owned_name,
                        fields,
                    }
                });
            }
            if self.peek() == Some(b',') {
                if !need_comma_check {
                    return Err(self.syntax_at(self.pos, "Unexpected `,` in record literal"));
                }
                self.pos += 1;
                need_comma_check = false;
                continue;
            }
            if self.pos >= self.bytes.len() {
                return Err(self.syntax_at(open_pos, "Unterminated nominal record `{ ... }`"));
            }
            let field_pos = self.pos;
            let field_name = self.parse_record_field_name()?;
            self.skip_ws_and_comments()?;
            if self.peek() != Some(b'=') {
                return Err(self.syntax_at(
                    self.pos,
                    format!(
                        "Expected `=` after record field `{}` in `{}`",
                        field_name, name
                    ),
                ));
            }
            self.pos += 1;
            let val = self.parse_value(depth, discarded)?;
            if !discarded {
                if fields.contains_key(field_name) {
                    return Err(self.syntax_at(
                        field_pos,
                        format!("Duplicate field `{}` in record `{}`", field_name, name),
                    ));
                }
                self.charge_bytes(field_name.len() + core::mem::size_of::<String>())?;
                fields.insert(field_name.to_string(), val);
            }
            need_comma_check = true;
        }
    }

    fn parse_hash_form(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        let start = self.pos;
        let next = self.bytes.get(start + 1).copied();
        match next {
            Some(b'{') => self.parse_set(depth + 1, discarded),
            Some(b':') => self.parse_namespaced_map(depth + 1, discarded),
            Some(b'_') => {
                // Should already have been consumed by `skip_ws_and_discards`,
                // but handle defensively if invoked directly.
                self.discard_forms(depth, false)?;
                self.parse_value(depth, discarded)
            }
            Some(_) => self.parse_tagged_literal(depth, discarded),
            None => Err(self.syntax_at(start, "Unexpected `#` at end of ii input")),
        }
    }

    fn parse_namespaced_map(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        let start = self.pos;
        let after_colon = start + 2;
        let Some(first_ns) = self.src[after_colon..]
            .chars()
            .next()
            .filter(|c| c.is_alphabetic() || *c == '_')
        else {
            return Err(self.syntax_at(
                start,
                "Expected a namespace name after `#:` (e.g. `#:db{ :host \"localhost\" }`)",
            ));
        };
        let mut scan = scan_ident_tail(self.src, after_colon + first_ns.len_utf8());
        while self.src[scan..].starts_with('.') {
            if let Some(ch) = self.src[scan + 1..]
                .chars()
                .next()
                .filter(|c| c.is_alphabetic() || *c == '_')
            {
                scan = scan_ident_tail(self.src, scan + 1 + ch.len_utf8());
            } else {
                break;
            }
        }
        self.charge_steps(scan - start)?;
        let ns = &self.src[after_colon..scan];
        if ns == "_" {
            return Err(self.syntax_at(
                start,
                "Map namespace after `#:` cannot be `_` (use `:_/key` inside a namespaced map to opt out)",
            ));
        }
        if self.bytes.get(scan) != Some(&b'{') {
            return Err(self.syntax_at(
                scan,
                format!(
                    "Expected `{{` immediately after `#:{}` in namespaced map literal",
                    ns
                ),
            ));
        }
        self.pos = scan;
        self.parse_map(Some(ns), depth, discarded)
    }

    fn parse_tagged_literal(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        let start = self.pos;
        let after_hash = start + 1;
        let Some(first_ch) = self.src[after_hash..].chars().next() else {
            return Err(self.syntax_at(start, "Expected tag name after `#`"));
        };
        if !first_ch.is_alphabetic() {
            return Err(self.syntax_at(
                after_hash,
                format!(
                    "Invalid tag start `{}` after `#` (expected `{{`, `:`, `_`, or an alphabetic tag name)",
                    first_ch
                ),
            ));
        }
        let mut scan = scan_ident_tail(self.src, after_hash + first_ch.len_utf8());
        loop {
            if self.src[scan..].starts_with('/') {
                let Some(ch) = self.src[scan + 1..]
                    .chars()
                    .next()
                    .filter(|c| c.is_alphabetic() || *c == '_')
                else {
                    return Err(self.syntax_at(
                        scan,
                        "Expected tag name after `/` in tagged literal",
                    ));
                };
                scan = scan_ident_tail(self.src, scan + 1 + ch.len_utf8());
                break;
            }
            if self.src[scan..].starts_with('.') {
                if let Some(ch) = self.src[scan + 1..]
                    .chars()
                    .next()
                    .filter(|c| c.is_alphabetic() || *c == '_')
                {
                    scan = scan_ident_tail(self.src, scan + 1 + ch.len_utf8());
                    continue;
                }
            }
            break;
        }
        if self.src[scan..].starts_with('/') {
            return Err(self.syntax_at(
                scan,
                "Tagged literal may contain at most one `/` separator",
            ));
        }
        self.charge_steps(scan - start)?;
        let tag = &self.src[after_hash..scan];
        self.pos = scan;

        // Require separation or delimiter before payload value so `#foo1` was
        // already consumed as a single tag name, and `#foo` at EOF fails cleanly.
        self.skip_ws_and_discards(depth + 1, false)?;
        if self.pos >= self.bytes.len()
            || matches!(self.bytes[self.pos], b')' | b']' | b'}' | b',')
        {
            return Err(self.syntax_at(
                start,
                format!("Expected a payload value after tag `#{}`", tag),
            ));
        }

        let payload = self.parse_value_no_discard(depth + 1, discarded)?;
        if discarded {
            return Ok(IIValue::Unit);
        }

        // Custom host-registered tag handler takes precedence if registered.
        if let Some(reg) = self.tags {
            if let Some(handler) = reg.get(tag) {
                self.charge_steps(16)?;
                let res = handler(payload).map_err(|msg| {
                    self.syntax_at(start, format!("Tag `#{}` rejected value: {}", tag, msg))
                })?;
                let rem_depth = self.max_depth.saturating_sub(depth);
                let rem_bytes = self.budget.remaining_bytes();
                let extra_bytes = match measure_ii_value(&res, rem_depth, rem_bytes) {
                    Ok(n) => n,
                    Err(e) => {
                        res.drop_iterative();
                        return Err(e);
                    }
                };
                if let Err(e) = self.charge_bytes(extra_bytes) {
                    res.drop_iterative();
                    return Err(e);
                }
                return Ok(res);
            }
        }

        match tag {
            "inst" => match &payload {
                IIValue::Str(s) if is_valid_inst(s) => {
                    self.charge_bytes(core::mem::size_of::<IIValue>() + tag.len())?;
                    Ok(IIValue::Tag(tag.to_string(), Box::new(payload)))
                }
                IIValue::Str(s) => Err(self.syntax_at(
                    start,
                    format!(
                        "Invalid `#inst` timestamp `{}` (expected RFC 3339 e.g. `\"2026-12-18T06:00:00Z\"`)",
                        s
                    ),
                )),
                _ => Err(self.syntax_at(start, "`#inst` requires a string timestamp payload")),
            },
            "uuid" => match &payload {
                IIValue::Str(s) if is_valid_uuid(s) => {
                    self.charge_bytes(core::mem::size_of::<IIValue>() + tag.len())?;
                    Ok(IIValue::Tag(tag.to_string(), Box::new(payload)))
                }
                IIValue::Str(s) => Err(self.syntax_at(
                    start,
                    format!(
                        "Invalid `#uuid` value `{}` (expected 36-char hex UUID `8-4-4-4-12`)",
                        s
                    ),
                )),
                _ => Err(self.syntax_at(start, "`#uuid` requires a string UUID payload")),
            },
            "rat" => match &payload {
                IIValue::Str(s) => {
                    let r = parse_rat_tag_payload(s)?;
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                    Ok(IIValue::Rat(r))
                }
                _ => Err(self.syntax_at(
                    start,
                    "`#rat` requires a string payload such as `#rat \"1/3\"`",
                )),
            },
            "float" => match &payload {
                IIValue::Str(s) => {
                    let f = parse_float_tag_payload(s)?;
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                    Ok(IIValue::Float(f))
                }
                _ => Err(self.syntax_at(
                    start,
                    "`#float` requires `\"NaN\"`, `\"inf\"`, or `\"-inf\"`",
                )),
            },
            _ => {
                if self.tags.is_some_and(|r| r.is_strict()) {
                    return Err(self.syntax_at(
                        start,
                        format!("Unknown tag `#{}` is not registered in strict tag mode", tag),
                    ));
                }
                self.charge_bytes(core::mem::size_of::<IIValue>() + tag.len())?;
                Ok(IIValue::Tag(tag.to_string(), Box::new(payload)))
            }
        }
    }

    fn parse_keyword(&mut self, discarded: bool) -> Result<IIValue, IIError> {
        let start = self.pos;
        let after_colon = start + 1;
        let Some(first) = self.src[after_colon..]
            .chars()
            .next()
            .filter(|c| c.is_alphabetic() || *c == '_')
        else {
            return Err(self.syntax_at(start, "Expected keyword name after `:`"));
        };
        let first_end = scan_ident_tail(self.src, after_colon + first.len_utf8());
        let mut scan = first_end;
        let mut found_slash = false;
        loop {
            let tail = &self.src[scan..];
            if tail.starts_with('/') {
                found_slash = true;
                break;
            }
            if let Some(after_dot) = tail.strip_prefix('.') {
                if let Some(ch) = after_dot
                    .chars()
                    .next()
                    .filter(|c| c.is_alphabetic() || *c == '_')
                {
                    scan = scan_ident_tail(self.src, scan + 1 + ch.len_utf8());
                    continue;
                }
            }
            break;
        }
        if found_slash {
            let slash_pos = scan;
            let Some(first_local) = self.src[slash_pos + 1..]
                .chars()
                .next()
                .filter(|c| c.is_alphabetic() || *c == '_')
            else {
                return Err(self.syntax_at(
                    slash_pos,
                    "Expected keyword name after `/` in qualified keyword (e.g. `:db/host`)",
                ));
            };
            scan = scan_ident_tail(self.src, slash_pos + 1 + first_local.len_utf8());
            if self.src[scan..].starts_with('/') {
                return Err(self.syntax_at(
                    scan,
                    "Qualified keyword may contain at most one `/` separator",
                ));
            }
        }
        self.charge_steps(scan - start)?;
        self.pos = scan;
        if discarded {
            return Ok(IIValue::Unit);
        }
        let kw_slice = &self.src[after_colon..scan];
        self.charge_bytes(core::mem::size_of::<IIValue>() + kw_slice.len())?;
        Ok(IIValue::Keyword(kw_slice.to_string()))
    }

    fn parse_list(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        if depth > self.max_depth {
            return Err(self.syntax_at(
                self.pos,
                format!("ii nesting depth limit ({}) exceeded", self.max_depth),
            ));
        }
        let open_pos = self.pos;
        self.pos += 1; // '['
        let mut items = Vec::new();
        if !discarded {
            self.charge_bytes(core::mem::size_of::<IIValue>())?;
        }
        let mut need_comma_check = false;
        loop {
            let discarded_here = self.skip_ws_and_discards(depth, false)?;
            if discarded_here && self.peek() == Some(b',') {
                self.pos += 1;
                need_comma_check = false;
                continue;
            }
            if self.peek() == Some(b']') {
                self.pos += 1;
                return Ok(IIValue::List(items));
            }
            if self.peek() == Some(b',') {
                if !need_comma_check {
                    return Err(self.syntax_at(self.pos, "Unexpected `,` in list literal"));
                }
                self.pos += 1;
                need_comma_check = false;
                continue;
            }
            if self.pos >= self.bytes.len() {
                return Err(self.syntax_at(open_pos, "Unterminated list `[...]`"));
            }
            let item = self.parse_value_no_discard(depth, discarded)?;
            if !discarded {
                items.push(item);
            }
            need_comma_check = true;
        }
    }

    fn parse_set(&mut self, depth: usize, discarded: bool) -> Result<IIValue, IIError> {
        if depth > self.max_depth {
            return Err(self.syntax_at(
                self.pos,
                format!("ii nesting depth limit ({}) exceeded", self.max_depth),
            ));
        }
        let open_pos = self.pos;
        self.pos += 2; // '#{'
        let mut items = BTreeSet::new();
        if !discarded {
            self.charge_bytes(core::mem::size_of::<IIValue>())?;
        }
        let mut need_comma_check = false;
        loop {
            let discarded_here = self.skip_ws_and_discards(depth, false)?;
            if discarded_here && self.peek() == Some(b',') {
                self.pos += 1;
                need_comma_check = false;
                continue;
            }
            if self.peek() == Some(b'}') {
                self.pos += 1;
                return Ok(IIValue::Set(items));
            }
            if self.peek() == Some(b',') {
                if !need_comma_check {
                    return Err(self.syntax_at(self.pos, "Unexpected `,` in set literal"));
                }
                self.pos += 1;
                need_comma_check = false;
                continue;
            }
            if self.pos >= self.bytes.len() {
                return Err(self.syntax_at(open_pos, "Unterminated set `#{...}`"));
            }
            let elem_pos = self.pos;
            let elem = self.parse_value_no_discard(depth, discarded)?;
            if !discarded && !items.insert(elem) {
                return Err(self.syntax_at(elem_pos, "Duplicate element in set literal `#{...}`"));
            }
            need_comma_check = true;
        }
    }

    fn parse_map(
        &mut self,
        namespace: Option<&str>,
        depth: usize,
        discarded: bool,
    ) -> Result<IIValue, IIError> {
        if depth > self.max_depth {
            return Err(self.syntax_at(
                self.pos,
                format!("ii nesting depth limit ({}) exceeded", self.max_depth),
            ));
        }
        let open_pos = self.pos;
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        if !discarded {
            self.charge_bytes(core::mem::size_of::<IIValue>())?;
        }
        let mut need_comma_check = false;
        loop {
            let discarded_here = self.skip_ws_and_discards(depth, false)?;
            if discarded_here && self.peek() == Some(b',') {
                self.pos += 1;
                need_comma_check = false;
                continue;
            }
            if self.peek() == Some(b'}') {
                self.pos += 1;
                return Ok(IIValue::Map(map));
            }
            if self.peek() == Some(b',') {
                if !need_comma_check {
                    return Err(self.syntax_at(self.pos, "Unexpected `,` in map literal"));
                }
                self.pos += 1;
                need_comma_check = false;
                continue;
            }
            if self.pos >= self.bytes.len() {
                return Err(self.syntax_at(open_pos, "Unterminated map `{ ... }`"));
            }
            let key_pos = self.pos;
            let mut key = self.parse_value_no_discard(depth, discarded)?;
            if !discarded {
                if let (Some(ns), IIValue::Keyword(ref mut kw)) = (namespace, &mut key) {
                    if let Some(opt_out) = kw.strip_prefix("_/") {
                        *kw = opt_out.to_string();
                    } else if !kw.contains('/') {
                        if kw.contains('.') {
                            return Err(self.syntax_at(
                                key_pos,
                                format!(
                                    "Unqualified dotted keyword `:{}` cannot be auto-namespaced inside `#:{}{{ ... }}` (keywords cannot contain `.` after `/`; qualify the key explicitly)",
                                    kw, ns
                                ),
                            ));
                        }
                        let extra = ns.len().saturating_add(1);
                        self.charge_bytes(extra)?;
                        self.charge_steps(extra)?;
                        *kw = format!("{}/{}", ns, kw);
                    }
                }
            }
            self.skip_ws_and_discards(depth, false)?;
            if self.pos >= self.bytes.len() || matches!(self.bytes[self.pos], b'}' | b',') {
                return Err(self.syntax_at(
                    key_pos,
                    "Odd number of forms in map literal (expected a value after map key)",
                ));
            }
            let val = self.parse_value_no_discard(depth, discarded)?;
            if !discarded {
                let key_cmp_cost = match &key {
                    IIValue::Keyword(s) | IIValue::Str(s) => s.len() / 8 + 1,
                    _ => 1,
                };
                let log_n = (usize::BITS - map.len().leading_zeros()) as usize + 1;
                self.charge_steps(key_cmp_cost.saturating_mul(log_n))?;
                if map.contains_key(&key) {
                    return Err(self.syntax_at(key_pos, "Duplicate key in map literal"));
                }
                map.insert(key, val);
            }
            need_comma_check = true;
        }
    }

    fn parse_number(&mut self, discarded: bool) -> Result<IIValue, IIError> {
        let start = self.pos;
        let negative = match self.peek() {
            Some(b'-') => {
                self.pos += 1;
                true
            }
            Some(b'+') => {
                self.pos += 1;
                false
            }
            _ => false,
        };
        let digits_start = self.pos;
        let Some(first) = self.peek() else {
            return Err(self.syntax_at(start, "Expected digits in number literal"));
        };
        if !first.is_ascii_digit() {
            return Err(self.syntax_at(
                start,
                format!("Expected digits after sign `{}`", self.bytes[start] as char),
            ));
        }

        // Radix integer literals (`0x`, `0o`, `0b`).
        if first == b'0' && self.pos + 1 < self.bytes.len() {
            let radix = match self.bytes[self.pos + 1] {
                b'x' | b'X' => Some(16u32),
                b'o' | b'O' => Some(8u32),
                b'b' | b'B' => Some(2u32),
                _ => None,
            };
            if let Some(radix) = radix {
                self.pos += 2;
                let rstart = self.pos;
                while self.pos < self.bytes.len() && (self.bytes[self.pos] as char).is_digit(radix)
                {
                    self.pos += 1;
                    if (self.pos - rstart) % 64 == 0 {
                        self.charge_steps(64)?;
                    }
                }
                self.charge_steps((self.pos - rstart) % 64)?;
                if self.pos == rstart {
                    return Err(self.syntax_at(start, "Expected digits after integer radix prefix"));
                }
                self.ensure_number_boundary()?;
                let raw = &self.src[rstart..self.pos];
                let val = parse_signed_radix_i64(raw, radix, negative).ok_or_else(|| {
                    self.syntax_at(start, "Integer literal overflows signed 64-bit Int")
                })?;
                if !discarded {
                    self.charge_bytes(core::mem::size_of::<IIValue>())?;
                }
                return Ok(IIValue::Int(val));
            }
        }

        let int_start = self.pos;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
            if (self.pos - int_start) % 64 == 0 {
                self.charge_steps(64)?;
            }
        }
        self.charge_steps((self.pos - int_start) % 64)?;
        let mut has_dot = false;
        let mut has_exp = false;

        if self.peek() == Some(b'.') {
            has_dot = true;
            self.pos += 1;
            let frac_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
                if (self.pos - frac_start) % 64 == 0 {
                    self.charge_steps(64)?;
                }
            }
            self.charge_steps((self.pos - frac_start) % 64)?;
            if self.pos == frac_start {
                return Err(self.syntax_at(
                    self.pos,
                    "Expected at least one digit after decimal point `.`",
                ));
            }
        }

        if matches!(self.peek(), Some(b'e' | b'E')) {
            has_exp = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
                if (self.pos - exp_start) % 64 == 0 {
                    self.charge_steps(64)?;
                }
            }
            self.charge_steps((self.pos - exp_start) % 64)?;
            if self.pos == exp_start {
                return Err(self.syntax_at(
                    self.pos,
                    "Expected exponent digits in floating-point literal",
                ));
            }
        }

        self.ensure_number_boundary()?;
        let raw = &self.src[start..self.pos];
        let _ = digits_start;

        if has_exp {
            let f = f64::from_str(raw)
                .ok()
                .filter(|v| v.is_finite())
                .ok_or_else(|| {
                    self.syntax_at(start, "Float literal does not fit in a finite 64-bit Float")
                })?;
            if !discarded {
                self.charge_bytes(core::mem::size_of::<IIValue>())?;
            }
            Ok(IIValue::Float(f))
        } else if has_dot {
            let r = Rat::from_decimal_str(raw)
                .map_err(|e| self.syntax_at(start, format!("Invalid decimal Rat literal: {}", e)))?;
            if !discarded {
                self.charge_bytes(core::mem::size_of::<IIValue>())?;
            }
            Ok(IIValue::Rat(r))
        } else {
            let n = i64::from_str(raw)
                .map_err(|_| self.syntax_at(start, "Integer literal overflows signed 64-bit Int"))?;
            if !discarded {
                self.charge_bytes(core::mem::size_of::<IIValue>())?;
            }
            Ok(IIValue::Int(n))
        }
    }

    fn ensure_number_boundary(&self) -> Result<(), IIError> {
        if let Some(ch) = self.peek_char() {
            if ch.is_alphanumeric() || ch == '_' || ch == '.' {
                return Err(self.syntax_at(
                    self.pos,
                    format!("Unexpected trailing character `{}` in number literal", ch),
                ));
            }
        }
        Ok(())
    }

    fn parse_single_string(&mut self, discarded: bool) -> Result<String, IIError> {
        let start = self.pos;
        let qcount = self.bytes[start..]
            .iter()
            .take_while(|&&b| b == b'\'')
            .count();
        if qcount >= 3 {
            return self.parse_multi_single_string(start, qcount, discarded);
        }
        if qcount == 2 {
            self.pos += 2;
            return Ok(String::new());
        }
        self.pos += 1; // opening '\''
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'\\' => {
                    if self.pos + 1 < self.bytes.len()
                        && matches!(self.bytes[self.pos + 1], b'\'' | b'\\')
                    {
                        if !discarded {
                            self.charge_bytes(1)?;
                            out.push(self.bytes[self.pos + 1] as char);
                        }
                        self.pos += 2;
                    } else {
                        if !discarded {
                            self.charge_bytes(1)?;
                            out.push('\\');
                        }
                        self.pos += 1;
                    }
                    self.charge_steps(1)?;
                }
                b'\'' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b if b < 0x20 || b == 0x7F => {
                    return Err(self.syntax_at(
                        self.pos,
                        format!(
                            "Unescaped control character 0x{:02x} in raw string literal (use `'''...'''` for multi-line raw strings)",
                            b
                        ),
                    ));
                }
                _ => {
                    let ch = self.src[self.pos..].chars().next().unwrap();
                    let clen = ch.len_utf8();
                    if !discarded {
                        self.charge_bytes(clen)?;
                        out.push(ch);
                    }
                    self.pos += clen;
                    self.charge_steps(1)?;
                }
            }
        }
        Err(self.syntax_at(start, "Unterminated single-quoted string literal"))
    }

    fn parse_multi_single_string(
        &mut self,
        start: usize,
        qcount: usize,
        discarded: bool,
    ) -> Result<String, IIError> {
        let open_end = start + qcount;
        let Some((body_end, close_end)) =
            find_multi_quote_close(self.src, open_end, self.src.len(), b'\'', qcount, false, false)
        else {
            return Err(self.syntax_at(start, "Unterminated multi-quote verbatim string literal"));
        };
        self.charge_steps(close_end - start)?;
        let src = self.src;
        let (content_start, content_end, indent) =
            compute_multiquote_dedent(src, open_end, body_end);

        let mut out = String::new();
        self.pos = content_start;
        let mut at_line_start = true;
        while self.pos < content_end {
            if at_line_start {
                at_line_start = false;
                self.pos += matched_indent_len(&src[self.pos..content_end], indent);
                if self.pos >= content_end {
                    break;
                }
            }
            let b = self.bytes[self.pos];
            if b == b'\r' && self.pos + 1 < content_end && self.bytes[self.pos + 1] == b'\n' {
                if !discarded {
                    self.charge_bytes(1)?;
                    out.push('\n');
                }
                self.pos += 2;
                at_line_start = true;
                continue;
            }
            if b == b'\n' {
                if !discarded {
                    self.charge_bytes(1)?;
                    out.push('\n');
                }
                self.pos += 1;
                at_line_start = true;
                continue;
            }
            if b == 0x7F || (b < 0x20 && b != b'\t') {
                return Err(self.syntax_at(
                    self.pos,
                    format!(
                        "Unescaped control character 0x{:02x} in multi-line raw string literal",
                        b
                    ),
                ));
            }
            let ch = self.src[self.pos..content_end].chars().next().unwrap();
            let clen = ch.len_utf8();
            if !discarded {
                self.charge_bytes(clen)?;
                out.push(ch);
            }
            self.pos += clen;
        }
        self.pos = close_end;
        Ok(out)
    }

    fn parse_double_string(&mut self, discarded: bool) -> Result<String, IIError> {
        let start = self.pos;
        let qcount = self.bytes[start..]
            .iter()
            .take_while(|&&b| b == b'"')
            .count();
        if qcount >= 3 {
            return self.parse_multi_double_string(start, qcount, discarded);
        }
        if qcount == 2 {
            self.pos += 2;
            return Ok(String::new());
        }
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 || b == 0x7F {
                return Err(self.syntax_at(
                    self.pos,
                    format!(
                        "Unescaped control character 0x{:02x} in string literal (use `\"\"\"...\"\"\"` for multi-line strings)",
                        b
                    ),
                ));
            }
            if b == b'\\' {
                let decoded = self.decode_escape(self.bytes.len())?;
                if !discarded {
                    self.charge_bytes(decoded.len_utf8())?;
                    out.push(decoded);
                }
                self.charge_steps(2)?;
                continue;
            }
            let ch = self.src[self.pos..].chars().next().unwrap();
            let clen = ch.len_utf8();
            if !discarded {
                self.charge_bytes(clen)?;
                out.push(ch);
            }
            self.pos += clen;
            self.charge_steps(1)?;
        }
        Err(self.syntax_at(start, "Unterminated double-quoted string literal"))
    }

    fn parse_multi_double_string(
        &mut self,
        start: usize,
        qcount: usize,
        discarded: bool,
    ) -> Result<String, IIError> {
        let open_end = start + qcount;
        let Some((body_end, close_end)) =
            find_multi_quote_close(self.src, open_end, self.src.len(), b'"', qcount, true, false)
        else {
            return Err(self.syntax_at(start, "Unterminated multi-quote string literal"));
        };
        self.charge_steps(close_end - start)?;
        let src = self.src;
        let (content_start, content_end, indent) =
            compute_multiquote_dedent(src, open_end, body_end);

        let mut out = String::new();
        self.pos = content_start;
        let mut at_line_start = true;
        while self.pos < content_end {
            if at_line_start {
                at_line_start = false;
                self.pos += matched_indent_len(&src[self.pos..content_end], indent);
                if self.pos >= content_end {
                    break;
                }
            }
            let b = self.bytes[self.pos];
            if b == b'\r' && self.pos + 1 < content_end && self.bytes[self.pos + 1] == b'\n' {
                if !discarded {
                    self.charge_bytes(1)?;
                    out.push('\n');
                }
                self.pos += 2;
                at_line_start = true;
                continue;
            }
            if b == b'\n' {
                if !discarded {
                    self.charge_bytes(1)?;
                    out.push('\n');
                }
                self.pos += 1;
                at_line_start = true;
                continue;
            }
            if b == 0x7F || (b < 0x20 && b != b'\t') {
                return Err(self.syntax_at(
                    self.pos,
                    format!(
                        "Unescaped control character 0x{:02x} in multi-line string literal",
                        b
                    ),
                ));
            }
            if b == b'\\' {
                let decoded = self.decode_escape(content_end)?;
                if !discarded {
                    self.charge_bytes(decoded.len_utf8())?;
                    out.push(decoded);
                }
                continue;
            }
            let ch = self.src[self.pos..content_end].chars().next().unwrap();
            let clen = ch.len_utf8();
            if !discarded {
                self.charge_bytes(clen)?;
                out.push(ch);
            }
            self.pos += clen;
        }
        self.pos = close_end;
        Ok(out)
    }

    /// Decodes a backslash escape starting at `self.pos` (`\\`) bounded by `limit`.
    fn decode_escape(&mut self, limit: usize) -> Result<char, IIError> {
        let esc_pos = self.pos;
        match decode_escape_at(self.src, esc_pos, limit, true) {
            Ok((ch, next_pos)) => {
                self.pos = next_pos;
                Ok(ch)
            }
            Err(EscapeError::Invalid { pos, msg, .. }) => Err(self.syntax_at(pos, msg)),
            Err(EscapeError::Unknown { ch, .. }) => Err(self.syntax_at(
                esc_pos,
                format!("Unknown escape sequence `\\{}` in ii string", ch),
            )),
        }
    }
}

fn parse_signed_radix_i64(digits: &str, radix: u32, negative: bool) -> Option<i64> {
    let mag = u128::from_str_radix(digits, radix).ok()?;
    if negative {
        if mag == (i64::MAX as u128) + 1 {
            Some(i64::MIN)
        } else {
            let pos = i64::try_from(mag).ok()?;
            pos.checked_neg()
        }
    } else {
        i64::try_from(mag).ok()
    }
}

pub(super) fn parse_ii_value(
    input: &str,
    tags: Option<&TagRegistry>,
    max_depth: usize,
    max_bytes: usize,
    max_steps: usize,
) -> Result<(IIValue, usize, usize), IIError> {
    let mut parser = IIParser::new(input, tags, max_depth, max_bytes, max_steps);
    let val = parser.parse_document()?;
    Ok((val, parser.budget.steps, parser.budget.used_bytes))
}

/// Parses an inert `.ii` document directly into a KikkoScript `II` ADT [`Data`]
/// value, returning `(data, steps_used, bytes_used)` for VM Fiber budget
/// accounting.
pub(crate) fn parse_ii_data(
    input: &str,
    tags: Option<&TagRegistry>,
    max_depth: usize,
    max_bytes: usize,
    max_steps: usize,
) -> Result<(Data, usize, usize), IIError> {
    let (val, steps, bytes) = parse_ii_value(input, tags, max_depth, max_bytes, max_steps)?;
    let data = ii_value_to_data(&val);
    Ok((data, steps, bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn multi_double_string_rejects_raw_control_bytes_and_nul() {
        let parse = |s: &str| parse_ii_value(s, None, 64, 1024 * 1024, 100_000);

        for (label, bad) in [
            ("NUL", "\"\"\"\nhello\x00world\n\"\"\""),
            ("0x01", "\"\"\"\nhello\x01world\n\"\"\""),
            ("BEL 0x07", "\"\"\"\nhello\x07world\n\"\"\""),
            ("ESC 0x1b", "\"\"\"\nhello\x1bworld\n\"\"\""),
            ("0x1f", "\"\"\"\nhello\x1fworld\n\"\"\""),
            ("bare CR middle", "\"\"\"\nhello\rworld\n\"\"\""),
            ("bare CR inline end", "\"\"\"hello\r\"\"\""),
            ("discarded NUL", "#_\"\"\"\n\x00\n\"\"\" 42"),
        ] {
            let err = parse(bad).expect_err(label);
            let msg = format!("{}", err);
            assert!(
                msg.contains("Unescaped control character"),
                "{} unexpected error: {}",
                label,
                msg
            );
        }

        // LF, CRLF, raw tab, and explicit escapes remain valid.
        let (v_crlf, _, _) = parse("\"\"\"\r\nline1\r\n\tline2\r\n\"\"\"").unwrap();
        assert_eq!(v_crlf, IIValue::Str(String::from("line1\n\tline2")));

        let (v_esc, _, _) = parse("\"\"\"\n\\0\\u0000\\n\\t\n\"\"\"").unwrap();
        assert_eq!(v_esc, IIValue::Str(String::from("\0\0\n\t")));
    }
}
