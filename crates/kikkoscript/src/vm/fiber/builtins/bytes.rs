use crate::{
    common::{
        data::{Builtin, Data},
        span::Span,
    },
    compat::*,
    vm::trace::Trace,
};

use super::{
    helpers::{
        expect_bytes, expect_int, expect_str_ref, expect_tuple2, expect_tuple3, simple_condition,
        type_err,
    },
    BuiltinOutcome,
};
use crate::vm::fiber::Fiber;

impl Fiber {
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
                if Arc::strong_count(&buf) > 1 {
                    self.charge_work_steps(buf.len())?;
                    self.charge_bytes(buf.len())?;
                }
                Arc::make_mut(&mut buf)[i] = val as u8;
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
                let charge = if Arc::strong_count(&buf) == 1 {
                    1
                } else {
                    self.charge_work_steps(buf.len())?;
                    buf.len().saturating_add(1)
                };
                self.charge_bytes(charge)?;
                Arc::make_mut(&mut buf).push(val as u8);
                Ok(BuiltinOutcome::Value(Data::Bytes(buf)))
            }
            Builtin::BytesSlice => {
                let (start_data, end_data, b_data) = expect_tuple3(span, arg, "bytes-slice")?;
                let start = usize::try_from(expect_int(span, start_data, "bytes-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let end = usize::try_from(expect_int(span, end_data, "bytes-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let buf = expect_bytes(span, b_data, "bytes-slice")?;
                let s = start.min(buf.len());
                let e = end.min(buf.len()).max(s);
                self.charge_work_steps(e - s)?;
                self.charge_bytes(e - s)?;
                Ok(BuiltinOutcome::Value(Data::bytes(buf[s..e].to_vec())))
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
            Builtin::BytesToHex => {
                let buf = expect_bytes(span, arg, "bytes-to-hex")?;
                self.charge_work_steps(buf.len())?;
                self.charge_bytes(buf.len().saturating_mul(2))?;
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let mut out = String::with_capacity(buf.len().saturating_mul(2));
                for &b in buf.iter() {
                    out.push(HEX[(b >> 4) as usize] as char);
                    out.push(HEX[(b & 0x0f) as usize] as char);
                }
                Ok(BuiltinOutcome::Value(Data::string(out)))
            }
            Builtin::Sha256Bytes => {
                let buf = expect_bytes(span, arg, "sha256-bytes")?;
                self.charge_work_steps((buf.len() / 64).saturating_add(1).saturating_mul(8))?;
                self.charge_bytes(32)?;
                let digest = crate::common::sha256::Sha256::digest_bytes(&buf);
                Ok(BuiltinOutcome::Value(Data::bytes(digest.to_vec())))
            }
            Builtin::Sha256Hex => {
                let buf = expect_bytes(span, arg, "sha256-hex")?;
                self.charge_work_steps((buf.len() / 64).saturating_add(1).saturating_mul(8))?;
                self.charge_bytes(64)?;
                let hex = crate::common::sha256::Sha256::digest_hex(&buf);
                Ok(BuiltinOutcome::Value(Data::string(hex)))
            }
            Builtin::BytesFromHex => {
                let s = expect_str_ref(span, &arg, "bytes-from-hex")?;
                self.charge_work_steps(s.len())?;
                let raw = s.trim().as_bytes();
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
            Builtin::BytesReadU32Be => {
                let (off_data, b_data) = expect_tuple2(span, arg, "bytes-read-u32-be")?;
                let off = expect_int(span, off_data, "bytes-read-u32-be")?;
                let buf = expect_bytes(span, b_data, "bytes-read-u32-be")?;
                match usize::try_from(off) {
                    Ok(o) if o.saturating_add(4) <= buf.len() => {
                        let v = u32::from_be_bytes([buf[o], buf[o + 1], buf[o + 2], buf[o + 3]]);
                        Ok(BuiltinOutcome::Value(Data::label(
                            "Some",
                            Data::Integer(v as i64),
                        )))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                }
            }
            Builtin::BytesWriteU32Be => {
                let n = expect_int(span, arg, "bytes-write-u32-be")?;
                if !(0..=(u32::MAX as i64)).contains(&n) {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-range",
                        "bytes-write-u32-be",
                        format!("Value {} is outside unsigned 32-bit range 0..=4294967295", n),
                    )));
                }
                self.charge_bytes(4)?;
                Ok(BuiltinOutcome::Value(Data::bytes(
                    (n as u32).to_be_bytes().to_vec(),
                )))
            }
            Builtin::BytesReadU64Be => {
                let (off_data, b_data) = expect_tuple2(span, arg, "bytes-read-u64-be")?;
                let off = expect_int(span, off_data, "bytes-read-u64-be")?;
                let buf = expect_bytes(span, b_data, "bytes-read-u64-be")?;
                match usize::try_from(off) {
                    Ok(o) if o.saturating_add(8) <= buf.len() => {
                        let v = i64::from_be_bytes([
                            buf[o],
                            buf[o + 1],
                            buf[o + 2],
                            buf[o + 3],
                            buf[o + 4],
                            buf[o + 5],
                            buf[o + 6],
                            buf[o + 7],
                        ]);
                        Ok(BuiltinOutcome::Value(Data::label("Some", Data::Integer(v))))
                    }
                    _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                }
            }
            Builtin::BytesWriteU64Be => {
                let n = expect_int(span, arg, "bytes-write-u64-be")?;
                self.charge_bytes(8)?;
                Ok(BuiltinOutcome::Value(Data::bytes(n.to_be_bytes().to_vec())))
            }

            _ => unreachable!("non-bytes builtin routed to bytes"),
        }
    }
}
