//! Iterative, stack-safe `#![no_std]` + `alloc` canonical serializer for `.ii`.

use core::fmt::Write as _;

use crate::{
    common::{is_valid_keyword, Data, Rat},
    compat::*,
};

use super::{is_valid_inst, is_valid_tag_name, is_valid_uuid, scan_ident_tail, IIError, IIValue};

const INDENT_STEP: &str = "    ";
const MAX_ERROR_PREVIEW_BYTES: usize = 128;

fn preview_str(s: &str, max_bytes: usize) -> String {
    if s.len() <= max_bytes {
        return s.to_string();
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    let mut out = String::with_capacity(end + 3);
    out.push_str(&s[..end]);
    out.push_str("...");
    out
}

#[inline]
fn charge_steps(steps: &mut usize, delta: usize, max_steps: usize) -> Result<(), IIError> {
    *steps = steps.saturating_add(delta);
    if *steps > max_steps {
        return Err(IIError::StepBudget);
    }
    Ok(())
}

#[inline]
fn push_checked(out: &mut String, s: &str, max_bytes: usize) -> Result<(), IIError> {
    if out.len().saturating_add(s.len()) > max_bytes {
        return Err(IIError::MemoryLimit(max_bytes));
    }
    out.push_str(s);
    Ok(())
}

fn push_indent(out: &mut String, level: usize, max_bytes: usize) -> Result<(), IIError> {
    let needed = level.saturating_mul(INDENT_STEP.len());
    if out.len().saturating_add(needed) > max_bytes {
        return Err(IIError::MemoryLimit(max_bytes));
    }
    for _ in 0..level {
        out.push_str(INDENT_STEP);
    }
    Ok(())
}

pub(super) fn push_escaped_ii_str(
    out: &mut String,
    s: &str,
    max_bytes: usize,
) -> Result<(), IIError> {
    push_checked(out, "\"", max_bytes)?;
    for ch in s.chars() {
        match ch {
            '"' => push_checked(out, "\\\"", max_bytes)?,
            '\\' => push_checked(out, "\\\\", max_bytes)?,
            '\n' => push_checked(out, "\\n", max_bytes)?,
            '\r' => push_checked(out, "\\r", max_bytes)?,
            '\t' => push_checked(out, "\\t", max_bytes)?,
            '\0' => push_checked(out, "\\0", max_bytes)?,
            c if (c as u32) < 0x20 || c as u32 == 0x7F => {
                let mut buf = String::new();
                let _ = write!(buf, "\\u{{{:x}}}", c as u32);
                push_checked(out, &buf, max_bytes)?;
            }
            c => {
                let mut buf = [0u8; 4];
                let enc = c.encode_utf8(&mut buf);
                push_checked(out, enc, max_bytes)?;
            }
        }
    }
    push_checked(out, "\"", max_bytes)
}

/// Formats an exact [`Rat`] as a terminating decimal literal (e.g. `0.1`,
/// `-3.25`, `2.0`) whenever its reduced denominator is `2^a * 5^b` within exact
/// 128-bit decimal precision, and otherwise emits `#rat "num/den"` so every
/// `Rat` round-trips 100% losslessly.
pub(super) fn format_rat_literal(r: Rat) -> String {
    let num = r.num();
    let den = r.den();
    if den == 1 {
        return format!("{}.0", num);
    }
    let mut rem = den;
    let mut p2 = 0u32;
    while rem % 2 == 0 {
        rem /= 2;
        p2 += 1;
    }
    let mut p5 = 0u32;
    while rem % 5 == 0 {
        rem /= 5;
        p5 += 1;
    }
    if rem != 1 {
        return format!("#rat \"{}/{}\"", num, den);
    }
    let scale = p2.max(p5);
    if scale > 38 {
        return format!("#rat \"{}/{}\"", num, den);
    }
    let Some(pow10) = 10u128.checked_pow(scale) else {
        return format!("#rat \"{}/{}\"", num, den);
    };
    let factor = if p2 < scale {
        2u128.checked_pow(scale - p2)
    } else {
        5u128.checked_pow(scale - p5)
    };
    let Some(factor) = factor else {
        return format!("#rat \"{}/{}\"", num, den);
    };
    let Some(scaled) = num.unsigned_abs().checked_mul(factor) else {
        return format!("#rat \"{}/{}\"", num, den);
    };

    let int_part = scaled / pow10;
    let frac_part = scaled % pow10;
    let mut frac_str = format!("{:0width$}", frac_part, width = scale as usize);
    while frac_str.len() > 1 && frac_str.ends_with('0') {
        frac_str.pop();
    }
    if num < 0 {
        format!("-{}.{}", int_part, frac_str)
    } else {
        format!("{}.{}", int_part, frac_str)
    }
}

pub(super) fn format_float_literal(f: f64) -> String {
    if f.is_nan() {
        "#float \"NaN\"".to_string()
    } else if f.is_infinite() {
        if f.is_sign_positive() {
            "#float \"inf\"".to_string()
        } else {
            "#float \"-inf\"".to_string()
        }
    } else if f == 0.0 {
        "0.0e0".to_string()
    } else {
        let mut s = String::new();
        let _ = write!(s, "{:e}", f);
        s
    }
}

fn is_valid_record_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_alphabetic() && first.is_uppercase()) || matches!(s, "Some" | "None") {
        return false;
    }
    is_valid_ident_rest(s, first.len_utf8())
}

fn is_valid_field_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !((first.is_alphabetic() && first.is_lowercase()) || first == '_')
        || matches!(s, "true" | "false")
    {
        return false;
    }
    is_valid_ident_rest(s, first.len_utf8())
}

fn is_valid_keyword_name(s: &str) -> bool {
    is_valid_keyword(s)
}

fn is_valid_ident_rest(s: &str, start: usize) -> bool {
    scan_ident_tail(s, start) == s.len()
}

fn needs_prefix_parens_val(v: &IIValue) -> bool {
    matches!(
        v,
        IIValue::Some(_) | IIValue::Record { .. } | IIValue::Tag(_, _)
    )
}

fn needs_prefix_parens_data(v: &Data) -> bool {
    matches!(
        v,
        Data::Label(lbl)
            if lbl.opaque().is_none()
                && matches!(lbl.0.as_str(), "II-Some" | "II-Record" | "II-Tag")
    )
}

/// Serializes an [`IIValue`] into compact single-line `.ii` text (iteratively).
///
/// Preconditions: assumes `IIValue::Keyword`, `IIValue::Record` names/field names,
/// and `IIValue::Tag` names (and built-in `#inst`/`#uuid` payloads) are valid
/// `.ii` identifiers/tags. For untrusted or programmatically constructed
/// [`IIValue`]s, prefer [`try_stringify`].
pub fn stringify(val: &IIValue) -> String {
    stringify_value_inner(val, false, false).expect("infallible stringify")
}

/// Serializes an [`IIValue`] into canonical 4-space indented `.ii` text
/// (iteratively).
///
/// Preconditions: assumes `IIValue::Keyword`, `IIValue::Record` names/field names,
/// and `IIValue::Tag` names (and built-in `#inst`/`#uuid` payloads) are valid
/// `.ii` identifiers/tags. For untrusted or programmatically constructed
/// [`IIValue`]s, prefer [`try_stringify_pretty`].
pub fn stringify_pretty(val: &IIValue) -> String {
    stringify_value_inner(val, true, false).expect("infallible stringify_pretty")
}

/// Validates and serializes an [`IIValue`] into compact single-line `.ii` text,
/// enforcing the same identifier, tag, and reserved-tag (`#rat`, `#float`,
/// `#inst`, `#uuid`) validators as the VM `std.ii.stringify` builtin.
pub fn try_stringify(val: &IIValue) -> Result<String, IIError> {
    stringify_value_inner(val, false, true)
}

/// Validates and serializes an [`IIValue`] into canonical 4-space indented `.ii`
/// text, enforcing the same identifier, tag, and reserved-tag validators as the
/// VM `std.ii.stringify-pretty` builtin.
pub fn try_stringify_pretty(val: &IIValue) -> Result<String, IIError> {
    stringify_value_inner(val, true, true)
}

fn stringify_value_inner(root: &IIValue, pretty: bool, validate: bool) -> Result<String, IIError> {
    enum Task<'a> {
        Val(&'a IIValue, usize),
        Literal(&'static str),
        ListItems {
            items: &'a [IIValue],
            idx: usize,
            level: usize,
        },
        SetItems {
            iter: alloc::collections::btree_set::Iter<'a, IIValue>,
            first: bool,
            level: usize,
        },
        MapItems {
            iter: alloc::collections::btree_map::Iter<'a, IIValue, IIValue>,
            first: bool,
            level: usize,
        },
        RecFields {
            iter: alloc::collections::btree_map::Iter<'a, String, IIValue>,
            first: bool,
            level: usize,
        },
    }

    let mut out = String::new();
    let mut stack: Vec<Task<'_>> = vec![Task::Val(root, 0)];
    while let Some(task) = stack.pop() {
        match task {
            Task::Literal(lit) => out.push_str(lit),
            Task::ListItems { items, idx, level } => {
                if idx == items.len() {
                    if pretty {
                        out.push_str(",\n");
                        let _ = push_indent(&mut out, level, usize::MAX);
                    }
                    out.push(']');
                } else {
                    if idx > 0 {
                        out.push_str(if pretty { ",\n" } else { ", " });
                    }
                    if pretty {
                        let _ = push_indent(&mut out, level + 1, usize::MAX);
                    }
                    let item = &items[idx];
                    stack.push(Task::ListItems {
                        items,
                        idx: idx + 1,
                        level,
                    });
                    stack.push(Task::Val(item, level + 1));
                }
            }
            Task::SetItems {
                mut iter,
                first,
                level,
            } => {
                if let Some(item) = iter.next() {
                    if !first {
                        out.push_str(if pretty { ",\n" } else { ", " });
                    }
                    if pretty {
                        let _ = push_indent(&mut out, level + 1, usize::MAX);
                    }
                    stack.push(Task::SetItems {
                        iter,
                        first: false,
                        level,
                    });
                    stack.push(Task::Val(item, level + 1));
                } else {
                    if pretty {
                        out.push_str(",\n");
                        let _ = push_indent(&mut out, level, usize::MAX);
                    }
                    out.push('}');
                }
            }
            Task::MapItems {
                mut iter,
                first,
                level,
            } => {
                if let Some((k, v)) = iter.next() {
                    if !first {
                        out.push_str(if pretty { ",\n" } else { ", " });
                    }
                    if pretty {
                        let _ = push_indent(&mut out, level + 1, usize::MAX);
                    }
                    stack.push(Task::MapItems {
                        iter,
                        first: false,
                        level,
                    });
                    stack.push(Task::Val(v, level + 1));
                    stack.push(Task::Literal(" "));
                    stack.push(Task::Val(k, level + 1));
                } else {
                    if pretty {
                        out.push_str(",\n");
                        let _ = push_indent(&mut out, level, usize::MAX);
                    } else {
                        out.push(' ');
                    }
                    out.push('}');
                }
            }
            Task::RecFields {
                mut iter,
                first,
                level,
            } => {
                if let Some((k, v)) = iter.next() {
                    if validate && !is_valid_field_name(k.as_str()) {
                        return Err(IIError::type_error(format!(
                            "Invalid `II-Record` field name `{}`",
                            preview_str(k.as_str(), MAX_ERROR_PREVIEW_BYTES)
                        )));
                    }
                    if !first {
                        out.push_str(if pretty { ",\n" } else { ", " });
                    }
                    if pretty {
                        let _ = push_indent(&mut out, level + 1, usize::MAX);
                    }
                    out.push_str(k);
                    out.push_str(" = ");
                    stack.push(Task::RecFields {
                        iter,
                        first: false,
                        level,
                    });
                    stack.push(Task::Val(v, level + 1));
                } else {
                    if pretty {
                        out.push_str(",\n");
                        let _ = push_indent(&mut out, level, usize::MAX);
                    } else {
                        out.push(' ');
                    }
                    out.push('}');
                }
            }
            Task::Val(node, level) => match node {
                IIValue::Unit => out.push_str("()"),
                IIValue::Bool(true) => out.push_str("true"),
                IIValue::Bool(false) => out.push_str("false"),
                IIValue::Int(n) => {
                    let _ = write!(out, "{}", n);
                }
                IIValue::Rat(r) => out.push_str(&format_rat_literal(*r)),
                IIValue::Float(f) => out.push_str(&format_float_literal(*f)),
                IIValue::Str(s) => {
                    let _ = push_escaped_ii_str(&mut out, s, usize::MAX);
                }
                IIValue::Keyword(k) => {
                    if validate && !is_valid_keyword_name(k.as_str()) {
                        return Err(IIError::type_error(format!(
                            "Invalid `II-Keyword` name `{}`",
                            preview_str(k.as_str(), MAX_ERROR_PREVIEW_BYTES)
                        )));
                    }
                    out.push(':');
                    out.push_str(k);
                }
                IIValue::None => out.push_str("None"),
                IIValue::Some(inner) => {
                    if needs_prefix_parens_val(inner) {
                        out.push_str("Some (");
                        stack.push(Task::Literal(")"));
                        stack.push(Task::Val(inner, level));
                    } else {
                        out.push_str("Some ");
                        stack.push(Task::Val(inner, level));
                    }
                }
                IIValue::Tag(tag, inner) => {
                    if validate {
                        if !is_valid_tag_name(tag.as_str()) {
                            return Err(IIError::type_error(format!(
                                "Invalid `II-Tag` name `{}`",
                                preview_str(tag.as_str(), MAX_ERROR_PREVIEW_BYTES)
                            )));
                        }
                        match tag.as_str() {
                            "rat" => {
                                return Err(IIError::type_error(
                                    "Use `IIValue::Rat` instead of `IIValue::Tag(\"rat\", ...)`"
                                        .into(),
                                ));
                            }
                            "float" => {
                                return Err(IIError::type_error(
                                    "Use `IIValue::Float` instead of `IIValue::Tag(\"float\", ...)`"
                                        .into(),
                                ));
                            }
                            "inst" => match inner.as_ref() {
                                IIValue::Str(s) if is_valid_inst(s.as_str()) => {}
                                _ => {
                                    return Err(IIError::type_error(
                                        "`IIValue::Tag(\"inst\", ...)` requires a valid RFC 3339 `IIValue::Str` timestamp"
                                            .into(),
                                    ));
                                }
                            },
                            "uuid" => match inner.as_ref() {
                                IIValue::Str(s) if is_valid_uuid(s.as_str()) => {}
                                _ => {
                                    return Err(IIError::type_error(
                                        "`IIValue::Tag(\"uuid\", ...)` requires a valid 36-char hex `IIValue::Str` UUID"
                                            .into(),
                                    ));
                                }
                            },
                            _ => {}
                        }
                    }
                    out.push('#');
                    out.push_str(tag);
                    if needs_prefix_parens_val(inner) {
                        out.push_str(" (");
                        stack.push(Task::Literal(")"));
                        stack.push(Task::Val(inner, level));
                    } else {
                        out.push(' ');
                        stack.push(Task::Val(inner, level));
                    }
                }
                IIValue::List(xs) => {
                    if xs.is_empty() {
                        out.push_str("[]");
                    } else {
                        out.push_str(if pretty { "[\n" } else { "[" });
                        stack.push(Task::ListItems {
                            items: xs.as_slice(),
                            idx: 0,
                            level,
                        });
                    }
                }
                IIValue::Set(s) => {
                    if s.is_empty() {
                        out.push_str("#{}");
                    } else {
                        out.push_str(if pretty { "#{\n" } else { "#{" });
                        stack.push(Task::SetItems {
                            iter: s.iter(),
                            first: true,
                            level,
                        });
                    }
                }
                IIValue::Map(m) => {
                    if m.is_empty() {
                        out.push_str("{}");
                    } else {
                        out.push_str(if pretty { "{\n" } else { "{ " });
                        stack.push(Task::MapItems {
                            iter: m.iter(),
                            first: true,
                            level,
                        });
                    }
                }
                IIValue::Record { name, fields } => {
                    if validate && !is_valid_record_name(name.as_str()) {
                        return Err(IIError::type_error(format!(
                            "Invalid `II-Record` name `{}`",
                            preview_str(name.as_str(), MAX_ERROR_PREVIEW_BYTES)
                        )));
                    }
                    out.push_str(name);
                    if fields.is_empty() {
                        out.push_str(" {}");
                    } else {
                        out.push_str(if pretty { " {\n" } else { " { " });
                        stack.push(Task::RecFields {
                            iter: fields.iter(),
                            first: true,
                            level,
                        });
                    }
                }
            },
        }
    }
    Ok(out)
}

/// Iteratively serializes a KikkoScript `II` ADT [`Data`] value with full
/// Fiber step-budget and memory-budget enforcement, reporting every work step
/// consumed into `steps_spent` even when returning `IIError::Type` or another
/// early error.
pub(crate) fn stringify_ii_data(
    root: &Data,
    pretty: bool,
    max_bytes: usize,
    max_steps: usize,
    steps_spent: &mut usize,
) -> Result<(String, usize), IIError> {
    let mut out = String::new();
    let mut steps = 0usize;
    let res = stringify_ii_data_inner(root, pretty, max_bytes, max_steps, &mut out, &mut steps);
    let total_steps = steps.max(out.len());
    *steps_spent = total_steps;
    res?;
    Ok((out, total_steps))
}

fn push_indent_metered(
    out: &mut String,
    level: usize,
    max_bytes: usize,
    steps: &mut usize,
    max_steps: usize,
) -> Result<(), IIError> {
    let needed = level.saturating_mul(INDENT_STEP.len());
    charge_steps(steps, needed, max_steps)?;
    push_indent(out, level, max_bytes)
}

fn stringify_ii_data_inner(
    root: &Data,
    pretty: bool,
    max_bytes: usize,
    max_steps: usize,
    out: &mut String,
    steps: &mut usize,
) -> Result<(), IIError> {
    enum Task<'a> {
        Val(&'a Data, usize),
        Literal(&'static str),
        ListItems {
            items: &'a [Data],
            idx: usize,
            level: usize,
        },
        SetItems {
            iter: alloc::collections::btree_set::Iter<'a, Data>,
            first: bool,
            level: usize,
        },
        MapItems {
            iter: alloc::collections::btree_map::Iter<'a, Data, Data>,
            first: bool,
            level: usize,
        },
        RecFields {
            iter: alloc::collections::btree_map::Iter<'a, Data, Data>,
            first: bool,
            level: usize,
        },
    }

    let max_stack_frames = (max_bytes / core::mem::size_of::<Task<'_>>()).clamp(1024, 1_000_000);
    let mut stack: Vec<Task<'_>> = vec![Task::Val(root, 0)];

    while let Some(task) = stack.pop() {
        charge_steps(steps, 4, max_steps)?;
        match task {
            Task::Literal(lit) => push_checked(out, lit, max_bytes)?,
            Task::ListItems { items, idx, level } => {
                if idx == items.len() {
                    if pretty {
                        push_checked(out, ",\n", max_bytes)?;
                        push_indent_metered(out, level, max_bytes, steps, max_steps)?;
                    }
                    push_checked(out, "]", max_bytes)?;
                } else {
                    if idx > 0 {
                        push_checked(out, if pretty { ",\n" } else { ", " }, max_bytes)?;
                    }
                    if pretty {
                        push_indent_metered(out, level + 1, max_bytes, steps, max_steps)?;
                    }
                    if stack.len().saturating_add(2) > max_stack_frames {
                        return Err(IIError::MemoryLimit(max_bytes));
                    }
                    stack.push(Task::ListItems {
                        items,
                        idx: idx + 1,
                        level,
                    });
                    stack.push(Task::Val(&items[idx], level + 1));
                }
            }
            Task::SetItems {
                mut iter,
                first,
                level,
            } => {
                if let Some(item) = iter.next() {
                    if !first {
                        push_checked(out, if pretty { ",\n" } else { ", " }, max_bytes)?;
                    }
                    if pretty {
                        push_indent_metered(out, level + 1, max_bytes, steps, max_steps)?;
                    }
                    if stack.len().saturating_add(2) > max_stack_frames {
                        return Err(IIError::MemoryLimit(max_bytes));
                    }
                    stack.push(Task::SetItems {
                        iter,
                        first: false,
                        level,
                    });
                    stack.push(Task::Val(item, level + 1));
                } else {
                    if pretty {
                        push_checked(out, ",\n", max_bytes)?;
                        push_indent_metered(out, level, max_bytes, steps, max_steps)?;
                    }
                    push_checked(out, "}", max_bytes)?;
                }
            }
            Task::MapItems {
                mut iter,
                first,
                level,
            } => {
                if let Some((k, v)) = iter.next() {
                    if !first {
                        push_checked(out, if pretty { ",\n" } else { ", " }, max_bytes)?;
                    }
                    if pretty {
                        push_indent_metered(out, level + 1, max_bytes, steps, max_steps)?;
                    }
                    if stack.len().saturating_add(4) > max_stack_frames {
                        return Err(IIError::MemoryLimit(max_bytes));
                    }
                    stack.push(Task::MapItems {
                        iter,
                        first: false,
                        level,
                    });
                    stack.push(Task::Val(v, level + 1));
                    stack.push(Task::Literal(" "));
                    stack.push(Task::Val(k, level + 1));
                } else {
                    if pretty {
                        push_checked(out, ",\n", max_bytes)?;
                        push_indent_metered(out, level, max_bytes, steps, max_steps)?;
                    } else {
                        push_checked(out, " ", max_bytes)?;
                    }
                    push_checked(out, "}", max_bytes)?;
                }
            }
            Task::RecFields {
                mut iter,
                first,
                level,
            } => {
                if let Some((k, v)) = iter.next() {
                    let Data::String(ks) = k else {
                        return Err(IIError::type_error(format!(
                            "`II-Record` field keys must be Strings, found '{}'",
                            k.format_preview(128)
                        )));
                    };
                    charge_steps(steps, ks.len(), max_steps)?;
                    if !is_valid_field_name(ks.as_str()) {
                        return Err(IIError::type_error(format!(
                            "Invalid `II-Record` field name `{}`",
                            preview_str(ks.as_str(), MAX_ERROR_PREVIEW_BYTES)
                        )));
                    }
                    if !first {
                        push_checked(out, if pretty { ",\n" } else { ", " }, max_bytes)?;
                    }
                    if pretty {
                        push_indent_metered(out, level + 1, max_bytes, steps, max_steps)?;
                    }
                    push_checked(out, ks.as_str(), max_bytes)?;
                    push_checked(out, " = ", max_bytes)?;
                    if stack.len().saturating_add(2) > max_stack_frames {
                        return Err(IIError::MemoryLimit(max_bytes));
                    }
                    stack.push(Task::RecFields {
                        iter,
                        first: false,
                        level,
                    });
                    stack.push(Task::Val(v, level + 1));
                } else {
                    if pretty {
                        push_checked(out, ",\n", max_bytes)?;
                        push_indent_metered(out, level, max_bytes, steps, max_steps)?;
                    } else {
                        push_checked(out, " ", max_bytes)?;
                    }
                    push_checked(out, "}", max_bytes)?;
                }
            }
            Task::Val(node, level) => {
                let Data::Label(lbl) = node else {
                    return Err(IIError::type_error(format!(
                        "`ii-stringify` expects an `II` value, found '{}'",
                        node.format_preview(128)
                    )));
                };
                if lbl.opaque().is_some() {
                    return Err(IIError::type_error(format!(
                        "`ii-stringify` expects an unsealed `II` value, found opaque '{}'",
                        node.format_preview(128)
                    )));
                }
                match lbl.0.as_str() {
                    "II-Unit" => match lbl.1 {
                        Data::Unit => push_checked(out, "()", max_bytes)?,
                        ref other => {
                            return Err(IIError::type_error(format!(
                                "`II-Unit` expects Unit payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Bool" => match lbl.1 {
                        Data::Boolean(true) => push_checked(out, "true", max_bytes)?,
                        Data::Boolean(false) => push_checked(out, "false", max_bytes)?,
                        ref other => {
                            return Err(IIError::type_error(format!(
                                "`II-Bool` expects Bool payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Int" => match lbl.1 {
                        Data::Integer(n) => {
                            let mut buf = String::new();
                            let _ = write!(buf, "{}", n);
                            push_checked(out, &buf, max_bytes)?;
                        }
                        ref other => {
                            return Err(IIError::type_error(format!(
                                "`II-Int` expects Int payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Rat" => match &lbl.1 {
                        Data::Rat(r) => {
                            let lit = format_rat_literal(**r);
                            push_checked(out, &lit, max_bytes)?;
                        }
                        other => {
                            return Err(IIError::type_error(format!(
                                "`II-Rat` expects Rat payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Float" => match lbl.1 {
                        Data::Float(f) => {
                            let lit = format_float_literal(f);
                            push_checked(out, &lit, max_bytes)?;
                        }
                        ref other => {
                            return Err(IIError::type_error(format!(
                                "`II-Float` expects Float payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Str" => match &lbl.1 {
                        Data::String(s) => {
                            charge_steps(steps, s.len(), max_steps)?;
                            push_escaped_ii_str(out, s.as_str(), max_bytes)?;
                        }
                        other => {
                            return Err(IIError::type_error(format!(
                                "`II-Str` expects String payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Keyword" => match &lbl.1 {
                        Data::Keyword(k) => {
                            charge_steps(steps, k.len(), max_steps)?;
                            if !is_valid_keyword_name(k.as_str()) {
                                return Err(IIError::type_error(format!(
                                    "Invalid `II-Keyword` name `{}`",
                                    preview_str(k.as_str(), MAX_ERROR_PREVIEW_BYTES)
                                )));
                            }
                            push_checked(out, ":", max_bytes)?;
                            push_checked(out, k.as_str(), max_bytes)?;
                        }
                        other => {
                            return Err(IIError::type_error(format!(
                                "`II-Keyword` expects Keyword payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-None" => match lbl.1 {
                        Data::Unit => push_checked(out, "None", max_bytes)?,
                        ref other => {
                            return Err(IIError::type_error(format!(
                                "`II-None` expects Unit payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Some" => {
                        if stack.len().saturating_add(2) > max_stack_frames {
                            return Err(IIError::MemoryLimit(max_bytes));
                        }
                        if needs_prefix_parens_data(&lbl.1) {
                            push_checked(out, "Some (", max_bytes)?;
                            stack.push(Task::Literal(")"));
                            stack.push(Task::Val(&lbl.1, level));
                        } else {
                            push_checked(out, "Some ", max_bytes)?;
                            stack.push(Task::Val(&lbl.1, level));
                        }
                    }
                    "II-Tag" => match &lbl.1 {
                        Data::Tuple(items) if items.len() == 2 => {
                            let Data::String(tag) = &items[0] else {
                                return Err(IIError::type_error(
                                    "`II-Tag` expects `(String, II)` payload".into(),
                                ));
                            };
                            charge_steps(steps, tag.len(), max_steps)?;
                            if !is_valid_tag_name(tag.as_str()) {
                                return Err(IIError::type_error(format!(
                                    "Invalid `II-Tag` name `{}`",
                                    preview_str(tag.as_str(), MAX_ERROR_PREVIEW_BYTES)
                                )));
                            }
                            match tag.as_str() {
                                "rat" => {
                                    return Err(IIError::type_error(
                                        "Use `II-Rat` instead of `II-Tag (\"rat\", ...)`".into(),
                                    ));
                                }
                                "float" => {
                                    return Err(IIError::type_error(
                                        "Use `II-Float` instead of `II-Tag (\"float\", ...)`"
                                            .into(),
                                    ));
                                }
                                "inst" => match &items[1] {
                                    Data::Label(inner)
                                        if inner.0.as_str() == "II-Str"
                                            && inner.opaque().is_none() =>
                                    {
                                        match &inner.1 {
                                            Data::String(s) => {
                                                charge_steps(steps, s.len(), max_steps)?;
                                                if !is_valid_inst(s.as_str()) {
                                                    return Err(IIError::type_error(
                                                        "`II-Tag (\"inst\", ...)` requires a valid RFC 3339 `II-Str` timestamp"
                                                            .into(),
                                                    ));
                                                }
                                            }
                                            _ => {
                                                return Err(IIError::type_error(
                                                    "`II-Tag (\"inst\", ...)` requires a valid RFC 3339 `II-Str` timestamp"
                                                        .into(),
                                                ));
                                            }
                                        }
                                    }
                                    _ => {
                                        return Err(IIError::type_error(
                                            "`II-Tag (\"inst\", ...)` requires a valid RFC 3339 `II-Str` timestamp"
                                                .into(),
                                        ));
                                    }
                                },
                                "uuid" => match &items[1] {
                                    Data::Label(inner)
                                        if inner.0.as_str() == "II-Str"
                                            && inner.opaque().is_none() =>
                                    {
                                        match &inner.1 {
                                            Data::String(s) => {
                                                charge_steps(steps, s.len(), max_steps)?;
                                                if !is_valid_uuid(s.as_str()) {
                                                    return Err(IIError::type_error(
                                                        "`II-Tag (\"uuid\", ...)` requires a valid 36-char hex `II-Str` UUID"
                                                            .into(),
                                                    ));
                                                }
                                            }
                                            _ => {
                                                return Err(IIError::type_error(
                                                    "`II-Tag (\"uuid\", ...)` requires a valid 36-char hex `II-Str` UUID"
                                                        .into(),
                                                ));
                                            }
                                        }
                                    }
                                    _ => {
                                        return Err(IIError::type_error(
                                            "`II-Tag (\"uuid\", ...)` requires a valid 36-char hex `II-Str` UUID"
                                                .into(),
                                        ));
                                    }
                                },
                                _ => {}
                            }
                            push_checked(out, "#", max_bytes)?;
                            push_checked(out, tag.as_str(), max_bytes)?;
                            if stack.len().saturating_add(2) > max_stack_frames {
                                return Err(IIError::MemoryLimit(max_bytes));
                            }
                            if needs_prefix_parens_data(&items[1]) {
                                push_checked(out, " (", max_bytes)?;
                                stack.push(Task::Literal(")"));
                                stack.push(Task::Val(&items[1], level));
                            } else {
                                push_checked(out, " ", max_bytes)?;
                                stack.push(Task::Val(&items[1], level));
                            }
                        }
                        other => {
                            return Err(IIError::type_error(format!(
                                "`II-Tag` expects `(String, II)` payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-List" => match &lbl.1 {
                        Data::List(xs) => {
                            if xs.is_empty() {
                                push_checked(out, "[]", max_bytes)?;
                            } else {
                                push_checked(out, if pretty { "[\n" } else { "[" }, max_bytes)?;
                                if stack.len().saturating_add(1) > max_stack_frames {
                                    return Err(IIError::MemoryLimit(max_bytes));
                                }
                                stack.push(Task::ListItems {
                                    items: xs.as_slice(),
                                    idx: 0,
                                    level,
                                });
                            }
                        }
                        other => {
                            return Err(IIError::type_error(format!(
                                "`II-List` expects List payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Set" => match &lbl.1 {
                        Data::Set(s) => {
                            if s.is_empty() {
                                push_checked(out, "#{}", max_bytes)?;
                            } else {
                                push_checked(
                                    out,
                                    if pretty { "#{\n" } else { "#{" },
                                    max_bytes,
                                )?;
                                if stack.len().saturating_add(1) > max_stack_frames {
                                    return Err(IIError::MemoryLimit(max_bytes));
                                }
                                stack.push(Task::SetItems {
                                    iter: s.iter(),
                                    first: true,
                                    level,
                                });
                            }
                        }
                        other => {
                            return Err(IIError::type_error(format!(
                                "`II-Set` expects Set payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Map" => match &lbl.1 {
                        Data::Map(m) => {
                            if m.is_empty() {
                                push_checked(out, "{}", max_bytes)?;
                            } else {
                                push_checked(
                                    out,
                                    if pretty { "{\n" } else { "{ " },
                                    max_bytes,
                                )?;
                                if stack.len().saturating_add(1) > max_stack_frames {
                                    return Err(IIError::MemoryLimit(max_bytes));
                                }
                                stack.push(Task::MapItems {
                                    iter: m.iter(),
                                    first: true,
                                    level,
                                });
                            }
                        }
                        other => {
                            return Err(IIError::type_error(format!(
                                "`II-Map` expects Map payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    "II-Record" => match &lbl.1 {
                        Data::Tuple(items) if items.len() == 2 => {
                            let (Data::String(name), Data::Map(fields)) = (&items[0], &items[1])
                            else {
                                return Err(IIError::type_error(
                                    "`II-Record` expects `(String, Map[String, II])` payload".into(),
                                ));
                            };
                            charge_steps(steps, name.len(), max_steps)?;
                            if !is_valid_record_name(name.as_str()) {
                                return Err(IIError::type_error(format!(
                                    "Invalid `II-Record` name `{}`",
                                    preview_str(name.as_str(), MAX_ERROR_PREVIEW_BYTES)
                                )));
                            }
                            push_checked(out, name.as_str(), max_bytes)?;
                            if fields.is_empty() {
                                push_checked(out, " {}", max_bytes)?;
                            } else {
                                push_checked(
                                    out,
                                    if pretty { " {\n" } else { " { " },
                                    max_bytes,
                                )?;
                                if stack.len().saturating_add(1) > max_stack_frames {
                                    return Err(IIError::MemoryLimit(max_bytes));
                                }
                                stack.push(Task::RecFields {
                                    iter: fields.iter(),
                                    first: true,
                                    level,
                                });
                            }
                        }
                        other => {
                            return Err(IIError::type_error(format!(
                                "`II-Record` expects `(String, Map[String, II])` payload, found '{}'",
                                other.format_preview(128)
                            )));
                        }
                    },
                    other => {
                        return Err(IIError::type_error(format!(
                            "`ii-stringify` encountered unknown `II` constructor `{}`",
                            preview_str(other, MAX_ERROR_PREVIEW_BYTES)
                        )));
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::OpaqueTag;

    #[test]
    fn stringify_ii_data_opaque_label_does_not_leak_constructor_via_memory_limit_oracle() {
        let tag = OpaqueTag::new("Sealed", 7);
        let ctors = ["II-Some", "II-Record", "II-Tag", "Other"];

        // Under a 5-byte cap, `"Some "` fits (5 bytes) while `"Some ("` would
        // trigger `IIError::MemoryLimit(5)`. All opaque payloads must take the
        // identical path and fail with the exact same `IIError::Type` and step count.
        let mut expected_some: Option<(IIError, usize)> = None;
        for ctor in ctors {
            let opaque_inner = Data::label_opaque(ctor, Data::Unit, tag.clone());
            let wrapped = Data::label("II-Some", opaque_inner);
            let mut spent = 0usize;
            let err = stringify_ii_data(&wrapped, false, 5, 10_000, &mut spent)
                .expect_err("opaque payload inside II-Some must fail");
            assert!(
                matches!(err, IIError::Type(_)),
                "expected IIError::Type for hidden ctor `{}` under 5-byte cap, got {:?}",
                ctor,
                err
            );
            match &expected_some {
                None => expected_some = Some((err, spent)),
                Some((exp_err, exp_spent)) => {
                    assert_eq!(&err, exp_err);
                    assert_eq!(spent, *exp_spent);
                }
            }
        }

        // Same invariant for `II-Tag ("x", opaque_label)` under a 3-byte cap
        // (`"#x "` is 3 bytes vs `"#x ("` at 4 bytes).
        let mut expected_tag: Option<(IIError, usize)> = None;
        for ctor in ctors {
            let opaque_inner = Data::label_opaque(ctor, Data::Unit, tag.clone());
            let wrapped = Data::label(
                "II-Tag",
                Data::tuple(vec![Data::string("x"), opaque_inner]),
            );
            let mut spent = 0usize;
            let err = stringify_ii_data(&wrapped, false, 3, 10_000, &mut spent)
                .expect_err("opaque payload inside II-Tag must fail");
            assert!(
                matches!(err, IIError::Type(_)),
                "expected IIError::Type for hidden ctor `{}` under 3-byte cap, got {:?}",
                ctor,
                err
            );
            match &expected_tag {
                None => expected_tag = Some((err, spent)),
                Some((exp_err, exp_spent)) => {
                    assert_eq!(&err, exp_err);
                    assert_eq!(spent, *exp_spent);
                }
            }
        }
    }
}
