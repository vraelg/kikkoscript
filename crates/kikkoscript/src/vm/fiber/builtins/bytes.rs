use crate::{
    common::{
        Builtin, Data,
        Span,
    },
    compat::*,
    vm::trace::Trace,
};

use super::{
    helpers::{
        expect_bytes, expect_float, expect_int, expect_secret_bytes, expect_str_ref,
        expect_tuple2, expect_tuple3, simple_condition, type_err,
    },
    BuiltinOutcome,
};
use crate::vm::fiber::Fiber;

impl Fiber {
    /// Budget-metered O(N + M) forward or reverse byte-slice search using
    /// Two-Way search from `kikkoscript-common`.
    fn find_bytes_slice_budgeted(
        &mut self,
        hay: &[u8],
        needle: &[u8],
        reverse: bool,
        op: &str,
        span: &Span,
    ) -> Result<Option<usize>, Trace> {
        if self.remaining_step_budget().is_some() {
            let (_, init_budget) = self.take_op_step_budget(usize::MAX);
            let mut budget = init_budget;
            let res = if reverse {
                crate::common::unicode::grapheme::rfind_bytes_budgeted(hay, needle, &mut budget)
            } else {
                crate::common::unicode::grapheme::find_bytes_budgeted(hay, needle, &mut budget)
            };
            self.commit_op_step_budget(init_budget, budget);
            match res {
                Ok(found) => Ok(found),
                Err(_) => Err(Trace::error(
                    "Budget",
                    &format!("`{}` exceeded VM step budget", op),
                    vec![span.clone()],
                )),
            }
        } else {
            let mut unlimited = usize::MAX;
            let res = if reverse {
                crate::common::unicode::grapheme::rfind_bytes_budgeted(hay, needle, &mut unlimited)
            } else {
                crate::common::unicode::grapheme::find_bytes_budgeted(hay, needle, &mut unlimited)
            };
            Ok(res.expect("unlimited byte search cannot exceed budget"))
        }
    }
    pub(super) fn call_builtin_bytes(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<BuiltinOutcome, Trace> {
        match builtin {
            Builtin::BytesEmpty => match arg {
                Data::Unit => Ok(BuiltinOutcome::Value(Data::bytes(Vec::new()))),
                other => Err(type_err(span, &format!(
                    "`bytes-empty` expects `()`, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::BytesFromList => match arg {
                Data::List(items) => {
                    self.charge_work_steps(items.len())?;
                    self.charge_bytes(items.len())?;
                    let mut out = Vec::with_capacity(items.len());
                    for item in items.iter() {
                        match item {
                            Data::Integer(n) if (0..=255).contains(n) => out.push(*n as u8),
                            Data::Integer(n) => {
                                return Ok(BuiltinOutcome::Condition(simple_condition(
                                    "std/invalid-byte",
                                    "bytes-from-list",
                                    format!("Byte value {} is outside 0..=255", n),
                                )));
                            }
                            other => {
                                return Err(type_err(span, &format!(
                                    "`bytes-from-list` expects a list of Int, found '{}'",
                                    other.format_preview(256)
                                )));
                            }
                        }
                    }
                    Ok(BuiltinOutcome::Value(Data::bytes(out)))
                }
                other => Err(type_err(span, &format!(
                    "`bytes-from-list` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::BytesToList => {
                let buf = expect_bytes(span, arg, "bytes-to-list")?;
                self.charge_work_steps(buf.len())?;
                self.charge_bytes(buf.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(BuiltinOutcome::Value(Data::list(
                    buf.iter().map(|&b| Data::Integer(b as i64)).collect(),
                )))
            }
            Builtin::BytesFromStr => {
                let s = expect_str_ref(span, &arg, "bytes-from-str")?;
                self.charge_work_steps(s.len())?;
                self.charge_bytes(s.len())?;
                Ok(BuiltinOutcome::Value(Data::bytes(s.as_bytes().to_vec())))
            }
            Builtin::BytesToStr => {
                let buf = expect_bytes(span, arg, "bytes-to-str")?;
                self.charge_work_steps(buf.len())?;
                match core::str::from_utf8(&buf) {
                    Ok(s) => {
                        self.charge_bytes(s.len())?;
                        Ok(BuiltinOutcome::Value(Data::label(
                            "Ok",
                            Data::string(s),
                        )))
                    }
                    Err(e) => Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(format!("Invalid UTF-8: {}", e)),
                    ))),
                }
            }
            Builtin::BytesLen => {
                let buf = expect_bytes(span, arg, "bytes-len")?;
                Ok(BuiltinOutcome::Value(Data::Integer(buf.len() as i64)))
            }
            Builtin::BytesGet => {
                let (idx_data, b_data) = expect_tuple2(span, arg, "bytes-get")?;
                let idx = expect_int(span, idx_data, "bytes-get")?;
                let buf = expect_bytes(span, b_data, "bytes-get")?;
                match usize::try_from(idx) {
                    Ok(i) if i < buf.len() => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer(buf[i] as i64),
                    ))),
                    _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                }
            }
            Builtin::BytesSet => {
                let (idx_data, val_data, b_data) = expect_tuple3(span, arg, "bytes-set")?;
                let idx = expect_int(span, idx_data, "bytes-set")?;
                let val = expect_int(span, val_data, "bytes-set")?;
                let mut buf = expect_bytes(span, b_data, "bytes-set")?;
                if !(0..=255).contains(&val) {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-byte",
                        "bytes-set",
                        format!("Byte value {} is outside 0..=255", val),
                    )));
                }
                let Ok(i) = usize::try_from(idx) else {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/index-out-of-bounds",
                        "bytes-set",
                        format!("Byte index {} out of bounds for length {}", idx, buf.len()),
                    )));
                };
                if i >= buf.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/index-out-of-bounds",
                        "bytes-set",
                        format!("Byte index {} out of bounds for length {}", idx, buf.len()),
                    )));
                }
                if !buf.is_unique_owned() {
                    self.charge_work_steps(buf.len())?;
                    self.charge_bytes(buf.len())?;
                }
                buf.make_mut()[i] = val as u8;
                Ok(BuiltinOutcome::Value(Data::Bytes(buf)))
            }
            Builtin::BytesPush => {
                let (val_data, b_data) = expect_tuple2(span, arg, "bytes-push")?;
                let val = expect_int(span, val_data, "bytes-push")?;
                let mut buf = expect_bytes(span, b_data, "bytes-push")?;
                if !(0..=255).contains(&val) {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-byte",
                        "bytes-push",
                        format!("Byte value {} is outside 0..=255", val),
                    )));
                }
                let charge = if buf.is_unique_owned() {
                    1
                } else {
                    self.charge_work_steps(buf.len())?;
                    buf.len().saturating_add(1)
                };
                self.charge_bytes(charge)?;
                buf.make_mut().push(val as u8);
                Ok(BuiltinOutcome::Value(Data::Bytes(buf)))
            }
            Builtin::BytesSlice => {
                let (start_data, end_data, b_data) = expect_tuple3(span, arg, "bytes-slice")?;
                let start = usize::try_from(expect_int(span, start_data, "bytes-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let end = usize::try_from(expect_int(span, end_data, "bytes-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let buf = expect_bytes(span, b_data, "bytes-slice")?;
                let (sliced, alloc_b) = buf.slice_with_alloc(start, end);
                if alloc_b > 0 {
                    self.charge_work_steps(alloc_b)?;
                    self.charge_bytes(alloc_b)?;
                }
                Ok(BuiltinOutcome::Value(Data::Bytes(sliced)))
            }
            Builtin::BytesXor => {
                let (a_data, b_data) = expect_tuple2(span, arg, "bytes-xor")?;
                let a = expect_bytes(span, a_data, "bytes-xor")?;
                let b = expect_bytes(span, b_data, "bytes-xor")?;
                if a.len() != b.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/length-mismatch",
                        "bytes-xor",
                        format!("Cannot XOR byte buffers of length {} and {}", a.len(), b.len()),
                    )));
                }
                self.charge_work_steps(a.len())?;
                self.charge_bytes(a.len())?;
                let out: Vec<u8> = a.iter().zip(b.iter()).map(|(x, y)| x ^ y).collect();
                Ok(BuiltinOutcome::Value(Data::bytes(out)))
            }
            Builtin::BytesCtEq => {
                let (a_data, b_data) = expect_tuple2(span, arg, "bytes-ct-eq")?;
                let a = expect_bytes(span, a_data, "bytes-ct-eq")?;
                let b = expect_bytes(span, b_data, "bytes-ct-eq")?;
                self.charge_work_steps(a.len().min(b.len()).saturating_add(64))?;
                Ok(BuiltinOutcome::Value(Data::Boolean(
                    crate::common::sha256::ct_eq(&a, &b),
                )))
            }
            Builtin::BytesToHex => {
                let buf = expect_bytes(span, arg, "bytes-to-hex")?;
                self.charge_work_steps(buf.len())?;
                self.charge_bytes(buf.len().saturating_mul(2))?;
                Ok(BuiltinOutcome::Value(Data::string(
                    crate::common::crypto::encode_hex_lower(&buf),
                )))
            }
            Builtin::Base64Encode => {
                let buf = expect_bytes(span, arg, "base64-encode")?;
                self.charge_work_steps(buf.len())?;
                let Some(out_len) = buf.len().div_ceil(3).checked_mul(4) else {
                    return Err(Trace::error(
                        "Resource",
                        "`base64-encode` output length overflowed",
                        vec![span.clone()],
                    ));
                };
                self.charge_bytes(out_len)?;
                let out = encode_base64_rfc4648(&buf, out_len);
                Ok(BuiltinOutcome::Value(Data::string(out)))
            }
            Builtin::Base64Decode => {
                let s = expect_str_ref(span, &arg, "base64-decode")?;
                self.charge_work_steps(s.len())?;
                match validate_base64_rfc4648(s.as_bytes()) {
                    Ok(decoded_len) => {
                        self.charge_bytes(decoded_len)?;
                        let out = decode_base64_rfc4648_unchecked(s.as_bytes(), decoded_len);
                        Ok(BuiltinOutcome::Value(Data::label("Ok", Data::bytes(out))))
                    }
                    Err(msg) => {
                        self.charge_bytes(msg.len())?;
                        Ok(BuiltinOutcome::Value(Data::label("Err", Data::string(msg))))
                    }
                }
            }
            Builtin::Sha256Bytes => {
                let buf = expect_bytes(span, arg, "sha256-bytes")?;
                self.charge_work_steps(buf.len().saturating_add(64))?;
                self.charge_bytes(32)?;
                let digest = crate::common::sha256::Sha256::digest_bytes(&buf);
                Ok(BuiltinOutcome::Value(Data::bytes(digest.to_vec())))
            }
            Builtin::Sha256Hex => {
                let buf = expect_bytes(span, arg, "sha256-hex")?;
                self.charge_work_steps(buf.len().saturating_add(64))?;
                self.charge_bytes(64)?;
                let hex = crate::common::sha256::Sha256::digest_hex(&buf);
                Ok(BuiltinOutcome::Value(Data::string(hex)))
            }
            Builtin::HmacSha256 => {
                let (key_data, msg_data) = expect_tuple2(span, arg, "hmac-sha256")?;
                let key = expect_bytes(span, key_data, "hmac-sha256")?;
                let msg = expect_bytes(span, msg_data, "hmac-sha256")?;
                let work = key.len().saturating_add(msg.len()).saturating_add(128);
                self.charge_work_steps(work)?;
                self.charge_bytes(32)?;
                let mac = crate::common::sha256::hmac_sha256(&key, &msg);
                Ok(BuiltinOutcome::Value(Data::bytes(mac.to_vec())))
            }
            Builtin::BytesFromHex => {
                let op = builtin.name();
                let s = expect_str_ref(span, &arg, op)?;
                self.charge_work_steps(s.len())?;
                let raw = s.as_bytes();
                if raw.len() % 2 != 0 {
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string("Hex string must have an even number of characters"),
                    )));
                }
                self.charge_bytes(raw.len() / 2)?;
                let hex_val = |b: u8| -> Option<u8> {
                    match b {
                        b'0'..=b'9' => Some(b - b'0'),
                        b'a'..=b'f' => Some(b - b'a' + 10),
                        b'A'..=b'F' => Some(b - b'A' + 10),
                        _ => None,
                    }
                };
                let mut out = Vec::with_capacity(raw.len() / 2);
                let mut i = 0;
                while i < raw.len() {
                    match (hex_val(raw[i]), hex_val(raw[i + 1])) {
                        (Some(hi), Some(lo)) => out.push((hi << 4) | lo),
                        _ => {
                            return Ok(BuiltinOutcome::Value(Data::label(
                                "Err",
                                Data::string(format!("Invalid hex character at offset {}", i)),
                            )));
                        }
                    }
                    i += 2;
                }
                Ok(BuiltinOutcome::Value(Data::label("Ok", Data::bytes(out))))
            }
            Builtin::BytesReadU16Be | Builtin::BytesReadU16Le => {
                let op = builtin.name();
                let (off_data, b_data) = expect_tuple2(span, arg, op)?;
                let off = expect_int(span, off_data, op)?;
                let buf = expect_bytes(span, b_data, op)?;
                match usize::try_from(off) {
                    Ok(o) if o.checked_add(2).is_some_and(|e| e <= buf.len()) => {
                        let raw = [buf[o], buf[o + 1]];
                        let v = if builtin == Builtin::BytesReadU16Be {
                            u16::from_be_bytes(raw)
                        } else {
                            u16::from_le_bytes(raw)
                        };
                        Ok(BuiltinOutcome::Value(Data::label(
                            "Some",
                            Data::Integer(v as i64),
                        )))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesWriteU16Be | Builtin::BytesWriteU16Le => {
                let op = builtin.name();
                let n = expect_int(span, arg, op)?;
                if !(0..=(u16::MAX as i64)).contains(&n) {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-range",
                        op,
                        format!("Value {} is outside unsigned 16-bit range 0..=65535", n),
                    )));
                }
                self.charge_bytes(2)?;
                let bytes = if builtin == Builtin::BytesWriteU16Be {
                    (n as u16).to_be_bytes()
                } else {
                    (n as u16).to_le_bytes()
                };
                Ok(BuiltinOutcome::Value(Data::bytes(bytes.to_vec())))
            }
            Builtin::BytesReadU32Be | Builtin::BytesReadU32Le => {
                let op = builtin.name();
                let (off_data, b_data) = expect_tuple2(span, arg, op)?;
                let off = expect_int(span, off_data, op)?;
                let buf = expect_bytes(span, b_data, op)?;
                match usize::try_from(off) {
                    Ok(o) if o.checked_add(4).is_some_and(|e| e <= buf.len()) => {
                        let raw = [buf[o], buf[o + 1], buf[o + 2], buf[o + 3]];
                        let v = if builtin == Builtin::BytesReadU32Be {
                            u32::from_be_bytes(raw)
                        } else {
                            u32::from_le_bytes(raw)
                        };
                        Ok(BuiltinOutcome::Value(Data::label(
                            "Some",
                            Data::Integer(v as i64),
                        )))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesWriteU32Be | Builtin::BytesWriteU32Le => {
                let op = builtin.name();
                let n = expect_int(span, arg, op)?;
                if !(0..=(u32::MAX as i64)).contains(&n) {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-range",
                        op,
                        format!("Value {} is outside unsigned 32-bit range 0..=4294967295", n),
                    )));
                }
                self.charge_bytes(4)?;
                let bytes = if builtin == Builtin::BytesWriteU32Be {
                    (n as u32).to_be_bytes()
                } else {
                    (n as u32).to_le_bytes()
                };
                Ok(BuiltinOutcome::Value(Data::bytes(bytes.to_vec())))
            }
            Builtin::BytesReadU64Be | Builtin::BytesReadU64Le => {
                let op = builtin.name();
                let (off_data, b_data) = expect_tuple2(span, arg, op)?;
                let off = expect_int(span, off_data, op)?;
                let buf = expect_bytes(span, b_data, op)?;
                match usize::try_from(off) {
                    Ok(o) if o.checked_add(8).is_some_and(|e| e <= buf.len()) => {
                        let raw = [
                            buf[o],
                            buf[o + 1],
                            buf[o + 2],
                            buf[o + 3],
                            buf[o + 4],
                            buf[o + 5],
                            buf[o + 6],
                            buf[o + 7],
                        ];
                        let v = if builtin == Builtin::BytesReadU64Be {
                            i64::from_be_bytes(raw)
                        } else {
                            i64::from_le_bytes(raw)
                        };
                        Ok(BuiltinOutcome::Value(Data::label("Some", Data::Integer(v))))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesWriteU64Be | Builtin::BytesWriteU64Le => {
                let op = builtin.name();
                let n = expect_int(span, arg, op)?;
                self.charge_bytes(8)?;
                let bytes = if builtin == Builtin::BytesWriteU64Be {
                    n.to_be_bytes()
                } else {
                    n.to_le_bytes()
                };
                Ok(BuiltinOutcome::Value(Data::bytes(bytes.to_vec())))
            }
            Builtin::BytesReadF32Be | Builtin::BytesReadF32Le => {
                let op = builtin.name();
                let (off_data, b_data) = expect_tuple2(span, arg, op)?;
                let off = expect_int(span, off_data, op)?;
                let buf = expect_bytes(span, b_data, op)?;
                match usize::try_from(off) {
                    Ok(o) if o.checked_add(4).is_some_and(|e| e <= buf.len()) => {
                        let raw = [buf[o], buf[o + 1], buf[o + 2], buf[o + 3]];
                        let v = if builtin == Builtin::BytesReadF32Be {
                            f32::from_be_bytes(raw)
                        } else {
                            f32::from_le_bytes(raw)
                        };
                        Ok(BuiltinOutcome::Value(Data::label(
                            "Some",
                            Data::Float(v as f64),
                        )))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesWriteF32Be | Builtin::BytesWriteF32Le => {
                let op = builtin.name();
                let f = expect_float(span, arg, op)?;
                self.charge_bytes(4)?;
                let bytes = if builtin == Builtin::BytesWriteF32Be {
                    (f as f32).to_be_bytes()
                } else {
                    (f as f32).to_le_bytes()
                };
                Ok(BuiltinOutcome::Value(Data::bytes(bytes.to_vec())))
            }
            Builtin::BytesReadF64Be | Builtin::BytesReadF64Le => {
                let op = builtin.name();
                let (off_data, b_data) = expect_tuple2(span, arg, op)?;
                let off = expect_int(span, off_data, op)?;
                let buf = expect_bytes(span, b_data, op)?;
                match usize::try_from(off) {
                    Ok(o) if o.checked_add(8).is_some_and(|e| e <= buf.len()) => {
                        let raw = [
                            buf[o],
                            buf[o + 1],
                            buf[o + 2],
                            buf[o + 3],
                            buf[o + 4],
                            buf[o + 5],
                            buf[o + 6],
                            buf[o + 7],
                        ];
                        let v = if builtin == Builtin::BytesReadF64Be {
                            f64::from_be_bytes(raw)
                        } else {
                            f64::from_le_bytes(raw)
                        };
                        Ok(BuiltinOutcome::Value(Data::label("Some", Data::Float(v))))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesWriteF64Be | Builtin::BytesWriteF64Le => {
                let op = builtin.name();
                let f = expect_float(span, arg, op)?;
                self.charge_bytes(8)?;
                let bytes = if builtin == Builtin::BytesWriteF64Be {
                    f.to_be_bytes()
                } else {
                    f.to_le_bytes()
                };
                Ok(BuiltinOutcome::Value(Data::bytes(bytes.to_vec())))
            }
            Builtin::BytesIndexOf => {
                let (needle_data, hay_data) = expect_tuple2(span, arg, "bytes-index-of")?;
                let needle = expect_bytes(span, needle_data, "bytes-index-of")?;
                let hay = expect_bytes(span, hay_data, "bytes-index-of")?;
                match self.find_bytes_slice_budgeted(&hay, &needle, false, "bytes-index-of", span)? {
                    Some(pos) => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer(pos as i64),
                    ))),
                    None => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesIndexOfFrom => {
                let (needle_data, off_data, hay_data) =
                    expect_tuple3(span, arg, "bytes-index-of-from")?;
                let needle = expect_bytes(span, needle_data, "bytes-index-of-from")?;
                let off = expect_int(span, off_data, "bytes-index-of-from")?;
                let hay = expect_bytes(span, hay_data, "bytes-index-of-from")?;
                let Ok(offset) = usize::try_from(off) else {
                    return Ok(BuiltinOutcome::Value(Data::none_shared()));
                };
                if offset > hay.len() {
                    return Ok(BuiltinOutcome::Value(Data::none_shared()));
                }
                if needle.is_empty() {
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer(offset as i64),
                    )));
                }
                match self.find_bytes_slice_budgeted(
                    &hay[offset..],
                    &needle,
                    false,
                    "bytes-index-of-from",
                    span,
                )? {
                    Some(rel) => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer((offset + rel) as i64),
                    ))),
                    None => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesLastIndexOf => {
                let (needle_data, hay_data) = expect_tuple2(span, arg, "bytes-last-index-of")?;
                let needle = expect_bytes(span, needle_data, "bytes-last-index-of")?;
                let hay = expect_bytes(span, hay_data, "bytes-last-index-of")?;
                match self.find_bytes_slice_budgeted(
                    &hay,
                    &needle,
                    true,
                    "bytes-last-index-of",
                    span,
                )? {
                    Some(pos) => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer(pos as i64),
                    ))),
                    None => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesLastIndexOfFrom => {
                let (needle_data, off_data, hay_data) =
                    expect_tuple3(span, arg, "bytes-last-index-of-from")?;
                let needle = expect_bytes(span, needle_data, "bytes-last-index-of-from")?;
                let off = expect_int(span, off_data, "bytes-last-index-of-from")?;
                let hay = expect_bytes(span, hay_data, "bytes-last-index-of-from")?;
                let Ok(offset) = usize::try_from(off) else {
                    return Ok(BuiltinOutcome::Value(Data::none_shared()));
                };
                if offset > hay.len() {
                    return Ok(BuiltinOutcome::Value(Data::none_shared()));
                }
                if needle.is_empty() {
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer(offset as i64),
                    )));
                }
                let window_end = hay.len().min(offset.saturating_add(needle.len()));
                match self.find_bytes_slice_budgeted(
                    &hay[..window_end],
                    &needle,
                    true,
                    "bytes-last-index-of-from",
                    span,
                )? {
                    Some(pos) => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer(pos as i64),
                    ))),
                    None => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::BytesIndexOfByte | Builtin::BytesLastIndexOfByte => {
                let op = builtin.name();
                let (byte_data, hay_data) = expect_tuple2(span, arg, op)?;
                let byte_int = expect_int(span, byte_data, op)?;
                let hay = expect_bytes(span, hay_data, op)?;
                let Ok(b) = u8::try_from(byte_int) else {
                    return Ok(BuiltinOutcome::Value(Data::none_shared()));
                };
                let reverse = builtin == Builtin::BytesLastIndexOfByte;
                match self.find_bytes_slice_budgeted(&hay, &[b], reverse, op, span)? {
                    Some(pos) => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Integer(pos as i64),
                    ))),
                    None => Ok(BuiltinOutcome::Value(Data::none_shared())),
                }
            }
            Builtin::SecretFromBytes => {
                let buf = expect_bytes(span, arg, "secret-from-bytes")?;
                self.charge_work_steps(buf.len().saturating_add(64))?;
                self.charge_bytes(buf.len())?;
                Ok(BuiltinOutcome::Value(Data::SecretBytes(
                    crate::common::SecretBytes::from_slice(&buf),
                )))
            }
            Builtin::SecretFromStr => {
                let s = expect_str_ref(span, &arg, "secret-from-str")?;
                self.charge_work_steps(s.len().saturating_add(64))?;
                self.charge_bytes(s.len())?;
                Ok(BuiltinOutcome::Value(Data::SecretBytes(
                    crate::common::SecretBytes::from_slice(s.as_bytes()),
                )))
            }
            Builtin::SecretExpose => {
                let sec = expect_secret_bytes(span, arg, "secret-expose")?;
                self.charge_work_steps(sec.len().saturating_add(64))?;
                self.charge_bytes(sec.len())?;
                Ok(BuiltinOutcome::Value(Data::bytes(sec.as_bytes().to_vec())))
            }
            Builtin::SecretLen => {
                let sec = expect_secret_bytes(span, arg, "secret-len")?;
                Ok(BuiltinOutcome::Value(Data::Integer(sec.len() as i64)))
            }
            Builtin::SecretCtEq => {
                let (a_data, b_data) = expect_tuple2(span, arg, "secret-ct-eq")?;
                let a = expect_secret_bytes(span, a_data, "secret-ct-eq")?;
                let b = expect_secret_bytes(span, b_data, "secret-ct-eq")?;
                self.charge_work_steps(a.len().min(b.len()).saturating_add(64))?;
                Ok(BuiltinOutcome::Value(Data::Boolean(a.ct_eq(&b))))
            }
            Builtin::Sha512Bytes => {
                let buf = expect_bytes(span, arg, "sha512-bytes")?;
                self.charge_work_steps(buf.len().saturating_add(128))?;
                self.charge_bytes(64)?;
                let digest = crate::common::crypto::sha512_bytes(&buf);
                Ok(BuiltinOutcome::Value(Data::bytes(digest.to_vec())))
            }
            Builtin::Sha512Hex => {
                let buf = expect_bytes(span, arg, "sha512-hex")?;
                self.charge_work_steps(buf.len().saturating_add(128))?;
                self.charge_bytes(128)?;
                let hex = crate::common::crypto::sha512_hex(&buf);
                Ok(BuiltinOutcome::Value(Data::string(hex)))
            }
            Builtin::HmacSha512 => {
                let (key_data, msg_data) = expect_tuple2(span, arg, "hmac-sha512")?;
                let key = expect_bytes(span, key_data, "hmac-sha512")?;
                let msg = expect_bytes(span, msg_data, "hmac-sha512")?;
                self.charge_work_steps(key.len().saturating_add(msg.len()).saturating_add(256))?;
                self.charge_bytes(64)?;
                let mac = crate::common::crypto::hmac_sha512(&key, &msg);
                Ok(BuiltinOutcome::Value(Data::bytes(mac.to_vec())))
            }
            Builtin::Blake2bBytes => {
                let (len_data, msg_data) = expect_tuple2(span, arg, "blake2b-bytes")?;
                let out_len_i = expect_int(span, len_data, "blake2b-bytes")?;
                let msg = expect_bytes(span, msg_data, "blake2b-bytes")?;
                if !(1..=64).contains(&out_len_i) {
                    self.charge_bytes(72)?;
                    let err_msg = format!(
                        "BLAKE2b output length must be in 1..=64, got {}",
                        out_len_i
                    );
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err_msg),
                    )));
                }
                let out_len = out_len_i as usize;
                self.charge_work_steps(msg.len().saturating_add(128))?;
                self.charge_bytes(out_len)?;
                let digest = crate::common::crypto::blake2b_keyed(out_len, &[], &msg)
                    .expect("validated BLAKE2b output length");
                Ok(BuiltinOutcome::Value(Data::label("Ok", Data::bytes(digest))))
            }
            Builtin::Blake2bHex => {
                let (len_data, msg_data) = expect_tuple2(span, arg, "blake2b-hex")?;
                let out_len_i = expect_int(span, len_data, "blake2b-hex")?;
                let msg = expect_bytes(span, msg_data, "blake2b-hex")?;
                if !(1..=64).contains(&out_len_i) {
                    self.charge_bytes(72)?;
                    let err_msg = format!(
                        "BLAKE2b output length must be in 1..=64, got {}",
                        out_len_i
                    );
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err_msg),
                    )));
                }
                let out_len = out_len_i as usize;
                self.charge_work_steps(msg.len().saturating_add(128))?;
                self.charge_bytes(out_len.saturating_mul(2))?;
                let digest = crate::common::crypto::blake2b_keyed(out_len, &[], &msg)
                    .expect("validated BLAKE2b output length");
                Ok(BuiltinOutcome::Value(Data::label(
                    "Ok",
                    Data::string(crate::common::crypto::encode_hex_lower(&digest)),
                )))
            }
            Builtin::Blake2bKeyed => {
                let (len_data, key_data, msg_data) = expect_tuple3(span, arg, "blake2b-keyed")?;
                let out_len_i = expect_int(span, len_data, "blake2b-keyed")?;
                let key = expect_bytes(span, key_data, "blake2b-keyed")?;
                let msg = expect_bytes(span, msg_data, "blake2b-keyed")?;
                if !(1..=64).contains(&out_len_i) {
                    self.charge_bytes(72)?;
                    let err_msg = format!(
                        "BLAKE2b output length must be in 1..=64, got {}",
                        out_len_i
                    );
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err_msg),
                    )));
                }
                if key.len() > 64 {
                    self.charge_bytes(72)?;
                    let err_msg =
                        format!("BLAKE2b key length must be in 0..=64, got {}", key.len());
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err_msg),
                    )));
                }
                let out_len = out_len_i as usize;
                self.charge_work_steps(msg.len().saturating_add(key.len()).saturating_add(128))?;
                self.charge_bytes(out_len)?;
                let mac = crate::common::crypto::blake2b_keyed(out_len, &key, &msg)
                    .expect("validated BLAKE2b parameters");
                Ok(BuiltinOutcome::Value(Data::label("Ok", Data::bytes(mac))))
            }
            Builtin::Blake3Bytes => {
                let msg = expect_bytes(span, arg, "blake3-bytes")?;
                self.charge_work_steps(msg.len().saturating_add(64))?;
                self.charge_bytes(32)?;
                let digest = crate::common::crypto::blake3_bytes(&msg);
                Ok(BuiltinOutcome::Value(Data::bytes(digest.to_vec())))
            }
            Builtin::Blake3Hex => {
                let msg = expect_bytes(span, arg, "blake3-hex")?;
                self.charge_work_steps(msg.len().saturating_add(64))?;
                self.charge_bytes(64)?;
                let hex = crate::common::crypto::blake3_hex(&msg);
                Ok(BuiltinOutcome::Value(Data::string(hex)))
            }
            Builtin::Blake3Keyed => {
                let (key_data, msg_data) = expect_tuple2(span, arg, "blake3-keyed")?;
                let key = expect_bytes(span, key_data, "blake3-keyed")?;
                let msg = expect_bytes(span, msg_data, "blake3-keyed")?;
                if key.len() != 32 {
                    self.charge_bytes(80)?;
                    let err_msg = format!(
                        "BLAKE3 keyed hash requires a 32-byte key, got {} bytes",
                        key.len()
                    );
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err_msg),
                    )));
                }
                self.charge_work_steps(msg.len().saturating_add(64))?;
                self.charge_bytes(32)?;
                let mut key_arr = [0u8; 32];
                key_arr.copy_from_slice(key.as_slice());
                let mac = crate::common::crypto::blake3_keyed(&key_arr, &msg);
                crate::common::crypto::zeroize_bytes(&mut key_arr);
                Ok(BuiltinOutcome::Value(Data::label(
                    "Ok",
                    Data::bytes(mac.to_vec()),
                )))
            }
            Builtin::Blake3DeriveKey => {
                let (ctx_data, mat_data) = expect_tuple2(span, arg, "blake3-derive-key")?;
                let ctx = expect_str_ref(span, &ctx_data, "blake3-derive-key")?;
                let mat = expect_bytes(span, mat_data, "blake3-derive-key")?;
                self.charge_work_steps(ctx.len().saturating_add(mat.len()).saturating_add(128))?;
                self.charge_bytes(32)?;
                let dk = crate::common::crypto::blake3_derive_key(ctx, &mat);
                Ok(BuiltinOutcome::Value(Data::bytes(dk.to_vec())))
            }
            Builtin::HmacSha256Secret => {
                let (key_data, msg_data) = expect_tuple2(span, arg, "hmac-sha256-secret")?;
                let key = expect_secret_bytes(span, key_data, "hmac-sha256-secret")?;
                let msg = expect_bytes(span, msg_data, "hmac-sha256-secret")?;
                let work = key.len().saturating_add(msg.len()).saturating_add(128);
                self.charge_work_steps(work)?;
                self.charge_bytes(32)?;
                let mac = crate::common::sha256::hmac_sha256(key.as_bytes(), &msg);
                Ok(BuiltinOutcome::Value(Data::bytes(mac.to_vec())))
            }
            Builtin::HmacSha512Secret => {
                let (key_data, msg_data) = expect_tuple2(span, arg, "hmac-sha512-secret")?;
                let key = expect_secret_bytes(span, key_data, "hmac-sha512-secret")?;
                let msg = expect_bytes(span, msg_data, "hmac-sha512-secret")?;
                self.charge_work_steps(key.len().saturating_add(msg.len()).saturating_add(256))?;
                self.charge_bytes(64)?;
                let mac = crate::common::crypto::hmac_sha512(key.as_bytes(), &msg);
                Ok(BuiltinOutcome::Value(Data::bytes(mac.to_vec())))
            }
            Builtin::Blake2bKeyedSecret => {
                let (len_data, key_data, msg_data) =
                    expect_tuple3(span, arg, "blake2b-keyed-secret")?;
                let out_len_i = expect_int(span, len_data, "blake2b-keyed-secret")?;
                let key = expect_secret_bytes(span, key_data, "blake2b-keyed-secret")?;
                let msg = expect_bytes(span, msg_data, "blake2b-keyed-secret")?;
                if !(1..=64).contains(&out_len_i) {
                    self.charge_bytes(72)?;
                    let err_msg = format!(
                        "BLAKE2b output length must be in 1..=64, got {}",
                        out_len_i
                    );
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err_msg),
                    )));
                }
                if key.len() > 64 {
                    self.charge_bytes(72)?;
                    let err_msg =
                        format!("BLAKE2b key length must be in 0..=64, got {}", key.len());
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err_msg),
                    )));
                }
                let out_len = out_len_i as usize;
                self.charge_work_steps(msg.len().saturating_add(key.len()).saturating_add(128))?;
                self.charge_bytes(out_len)?;
                let mac = crate::common::crypto::blake2b_keyed(out_len, key.as_bytes(), &msg)
                    .expect("validated BLAKE2b parameters");
                Ok(BuiltinOutcome::Value(Data::label("Ok", Data::bytes(mac))))
            }
            Builtin::Blake3KeyedSecret => {
                let (key_data, msg_data) = expect_tuple2(span, arg, "blake3-keyed-secret")?;
                let key = expect_secret_bytes(span, key_data, "blake3-keyed-secret")?;
                let msg = expect_bytes(span, msg_data, "blake3-keyed-secret")?;
                if key.len() != 32 {
                    self.charge_bytes(80)?;
                    let err_msg = format!(
                        "BLAKE3 keyed hash requires a 32-byte key, got {} bytes",
                        key.len()
                    );
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string(err_msg),
                    )));
                }
                self.charge_work_steps(msg.len().saturating_add(64))?;
                self.charge_bytes(32)?;
                let mut key_arr = [0u8; 32];
                key_arr.copy_from_slice(key.as_bytes());
                let mac = crate::common::crypto::blake3_keyed(&key_arr, &msg);
                crate::common::crypto::zeroize_bytes(&mut key_arr);
                Ok(BuiltinOutcome::Value(Data::label(
                    "Ok",
                    Data::bytes(mac.to_vec()),
                )))
            }
            Builtin::Blake3DeriveKeySecret => {
                let (ctx_data, mat_data) = expect_tuple2(span, arg, "blake3-derive-key-secret")?;
                let ctx = expect_str_ref(span, &ctx_data, "blake3-derive-key-secret")?;
                let mat = expect_secret_bytes(span, mat_data, "blake3-derive-key-secret")?;
                if ctx.is_empty() {
                    self.charge_bytes(64)?;
                    return Ok(BuiltinOutcome::Value(Data::label(
                        "Err",
                        Data::string("BLAKE3 key derivation context must be non-empty"),
                    )));
                }
                self.charge_work_steps(ctx.len().saturating_add(mat.len()).saturating_add(128))?;
                self.charge_bytes(32)?;
                let mut dk = crate::common::crypto::blake3_derive_key(ctx, mat.as_bytes());
                let secret = crate::common::SecretBytes::from_slice(&dk);
                crate::common::crypto::zeroize_bytes(&mut dk);
                Ok(BuiltinOutcome::Value(Data::label(
                    "Ok",
                    Data::SecretBytes(secret),
                )))
            }
            Builtin::Ed25519Verify => {
                let (pk_data, sig_data, msg_data) = expect_tuple3(span, arg, "ed25519-verify")?;
                let pk = expect_bytes(span, pk_data, "ed25519-verify")?;
                let sig = expect_bytes(span, sig_data, "ed25519-verify")?;
                let msg = expect_bytes(span, msg_data, "ed25519-verify")?;
                self.charge_work_steps(msg.len().saturating_add(262_144))?;
                Ok(BuiltinOutcome::Value(Data::Boolean(
                    crate::common::crypto::ed25519_verify(&pk, &msg, &sig),
                )))
            }

            _ => unreachable!("non-bytes builtin routed to bytes"),
        }
    }
}

const BASE64_ALPHABET: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

const BASE64_INVALID: u8 = 0xff;

const BASE64_DECODE_LUT: [u8; 256] = {
    let mut lut = [BASE64_INVALID; 256];
    let mut i = 0usize;
    while i < 64 {
        lut[BASE64_ALPHABET[i] as usize] = i as u8;
        i += 1;
    }
    lut
};

fn encode_base64_rfc4648(input: &[u8], out_len: usize) -> String {
    let mut out = String::with_capacity(out_len);
    let mut chunks = input.chunks_exact(3);
    for c in &mut chunks {
        let n = ((c[0] as u32) << 16) | ((c[1] as u32) << 8) | (c[2] as u32);
        out.push(BASE64_ALPHABET[((n >> 18) & 0x3f) as usize] as char);
        out.push(BASE64_ALPHABET[((n >> 12) & 0x3f) as usize] as char);
        out.push(BASE64_ALPHABET[((n >> 6) & 0x3f) as usize] as char);
        out.push(BASE64_ALPHABET[(n & 0x3f) as usize] as char);
    }
    match chunks.remainder() {
        [] => {}
        [b0] => {
            let n = (*b0 as u32) << 16;
            out.push(BASE64_ALPHABET[((n >> 18) & 0x3f) as usize] as char);
            out.push(BASE64_ALPHABET[((n >> 12) & 0x3f) as usize] as char);
            out.push('=');
            out.push('=');
        }
        [b0, b1] => {
            let n = ((*b0 as u32) << 16) | ((*b1 as u32) << 8);
            out.push(BASE64_ALPHABET[((n >> 18) & 0x3f) as usize] as char);
            out.push(BASE64_ALPHABET[((n >> 12) & 0x3f) as usize] as char);
            out.push(BASE64_ALPHABET[((n >> 6) & 0x3f) as usize] as char);
            out.push('=');
        }
        _ => unreachable!("chunks_exact(3) remainder length is strictly < 3"),
    }
    debug_assert_eq!(out.len(), out_len);
    out
}

/// Validates strict RFC 4648 standard Base64 without allocating any output
/// buffer, returning the exact decoded byte length on success.
fn validate_base64_rfc4648(raw: &[u8]) -> Result<usize, String> {
    if raw.is_empty() {
        return Ok(0);
    }
    if raw.len() % 4 != 0 {
        return Err(format!(
            "Invalid Base64 input length {} (must be a multiple of 4)",
            raw.len()
        ));
    }
    let last_offset = raw.len() - 4;
    let mut pad = 0usize;
    let mut i = 0usize;
    while i < raw.len() {
        let is_last = i == last_offset;
        if BASE64_DECODE_LUT[raw[i] as usize] == BASE64_INVALID {
            return Err(format!("Invalid Base64 character at offset {}", i));
        }
        let b1 = BASE64_DECODE_LUT[raw[i + 1] as usize];
        if b1 == BASE64_INVALID {
            return Err(format!("Invalid Base64 character at offset {}", i + 1));
        }
        if raw[i + 2] == b'=' {
            if !is_last || raw[i + 3] != b'=' {
                return Err(format!("Invalid Base64 padding at offset {}", i + 2));
            }
            if (b1 & 0x0f) != 0 {
                return Err(format!(
                    "Non-canonical Base64 trailing bits before `==` at offset {}",
                    i + 1
                ));
            }
            pad = 2;
        } else {
            let b2 = BASE64_DECODE_LUT[raw[i + 2] as usize];
            if b2 == BASE64_INVALID {
                return Err(format!("Invalid Base64 character at offset {}", i + 2));
            }
            if raw[i + 3] == b'=' {
                if !is_last {
                    return Err(format!("Invalid Base64 padding at offset {}", i + 3));
                }
                if (b2 & 0x03) != 0 {
                    return Err(format!(
                        "Non-canonical Base64 trailing bits before `=` at offset {}",
                        i + 2
                    ));
                }
                pad = 1;
            } else if BASE64_DECODE_LUT[raw[i + 3] as usize] == BASE64_INVALID {
                return Err(format!("Invalid Base64 character at offset {}", i + 3));
            }
        }
        i += 4;
    }
    Ok((raw.len() / 4) * 3 - pad)
}

/// Decodes a pre-validated RFC 4648 Base64 byte slice into `Vec<u8>` of exact
/// pre-computed length `decoded_len`.
fn decode_base64_rfc4648_unchecked(raw: &[u8], decoded_len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(decoded_len);
    for chunk in raw.chunks_exact(4) {
        let b0 = BASE64_DECODE_LUT[chunk[0] as usize];
        let b1 = BASE64_DECODE_LUT[chunk[1] as usize];
        debug_assert_ne!(b0, BASE64_INVALID);
        debug_assert_ne!(b1, BASE64_INVALID);
        if chunk[2] == b'=' {
            out.push((b0 << 2) | (b1 >> 4));
        } else if chunk[3] == b'=' {
            let b2 = BASE64_DECODE_LUT[chunk[2] as usize];
            debug_assert_ne!(b2, BASE64_INVALID);
            out.push((b0 << 2) | (b1 >> 4));
            out.push((b1 << 4) | (b2 >> 2));
        } else {
            let b2 = BASE64_DECODE_LUT[chunk[2] as usize];
            let b3 = BASE64_DECODE_LUT[chunk[3] as usize];
            debug_assert_ne!(b2, BASE64_INVALID);
            debug_assert_ne!(b3, BASE64_INVALID);
            out.push((b0 << 2) | (b1 >> 4));
            out.push((b1 << 4) | (b2 >> 2));
            out.push((b2 << 6) | b3);
        }
    }
    debug_assert_eq!(out.len(), decoded_len);
    out
}
