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
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let mut out = String::with_capacity(buf.len().saturating_mul(2));
                for &b in buf.iter() {
                    out.push(HEX[(b >> 4) as usize] as char);
                    out.push(HEX[(b & 0x0f) as usize] as char);
                }
                Ok(BuiltinOutcome::Value(Data::string(out)))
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
            Builtin::BytesFromHex | Builtin::BytesFromHexStrict => {
                let op = builtin.name();
                let s = expect_str_ref(span, &arg, op)?;
                self.charge_work_steps(s.len())?;
                let raw = if builtin == Builtin::BytesFromHexStrict {
                    s.as_bytes()
                } else {
                    s.trim().as_bytes()
                };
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
