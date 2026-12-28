//! Deterministic, `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`,
//! zero-dependency binary bytecode codec (`.kkb` v2) for verified KikkoScript
//! [`Lambda`] chunks.
//!
//! ## Wire Format (`.kkb` v2, big-endian container + fixed-width LE instruction stream)
//! - `0..4`: magic bytes `b"KKB\0"`
//! - `4..8`: format version `u32` (`2`)
//! - `8..12`: reserved flags `u32` (`0`; non-zero rejected)
//! - `12..16`: payload length `u32` (`<= MAX_BYTECODE_BYTES`)
//! - `16..16+payload_len`: deterministic big-endian payload:
//!   - `expected_globals: Vec<String>` (host lexical globals fingerprint)
//!   - interned `sources: Vec<(path, contents)>` table (user-provenance only)
//!   - root [`Lambda`] tree (decls, arity, fixed-width LE code, captures, spans, constants)
//! - final 32 bytes: FIPS 180-4 SHA-256 digest over `header || payload`
//!
//! ## Security Guarantees
//! 1. Full 32-byte SHA-256 integrity verification (constant-time) runs BEFORE
//!    parsing any payload byte.
//! 2. Strict length, nesting depth, element count, and preallocation bounds
//!    prevent OOM amplification and stack overflow on adversarial `.kkb` inputs.
//! 3. Reserved built-in [`EffectId`] constants (`< 100`) are cross-checked
//!    against `CONDITION_EFFECT_ID`, `WARNING_EFFECT_ID`, and
//!    [`builtin_std_effect_id`]; bogus reserved IDs are rejected.
//! 4. Every decoded [`Lambda`] MUST pass full [`Lambda::verify_detailed`]
//!    instruction, operand, capture, and CFG stack-height verification before
//!    being returned.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};

use crate::{
    data::{Builtin, Data},
    effect::{builtin_std_effect_id, EffectId, CONDITION_EFFECT_ID, WARNING_EFFECT_ID},
    error::BytecodeError,
    lambda::{Captured, Lambda},
    rat::Rat,
    regex::{RegexFlags, RegexProgram},
    sha256::Sha256,
    source::Source,
    span::Span,
};

/// 4-byte `.kkb` magic prefix.
pub const BYTECODE_MAGIC: [u8; 4] = *b"KKB\0";
/// Current `.kkb` wire format version.
pub const BYTECODE_VERSION: u32 = 2;
const HEADER_LEN: usize = 16;
const SHA256_LEN: usize = 32;

/// Hard security caps protecting decoders against adversarial `.kkb` inputs.
pub const MAX_BYTECODE_BYTES: usize = 32 * 1024 * 1024;
const MAX_DEPTH: usize = 64;
const MAX_SOURCES: usize = 4_096;
const MAX_GLOBALS: usize = 4_096;
const MAX_CONSTANTS: usize = u16::MAX as usize;
const MAX_CAPTURES: usize = u16::MAX as usize;
const MAX_SPANS: usize = 262_144;
const MAX_COLLECTION_ELEMS: usize = u16::MAX as usize;
const MAX_STRING_BYTES: usize = 16 * 1024 * 1024;
const MAX_CODE_BYTES: usize = 16 * 1024 * 1024;
const MAX_PREALLOC: usize = 1_024;

// Constant pool type tags.
const TAG_UNIT: u8 = 0;
const TAG_BOOL: u8 = 1;
const TAG_INT: u8 = 2;
const TAG_FLOAT: u8 = 3;
const TAG_RAT: u8 = 4;
const TAG_STRING: u8 = 5;
const TAG_KEYWORD: u8 = 6;
const TAG_BYTES: u8 = 7;
const TAG_FLOAT_ARRAY: u8 = 8;
const TAG_REGEX: u8 = 9;
const TAG_LAMBDA: u8 = 10;
const TAG_BUILTIN: u8 = 11;
const TAG_PARTIAL_BUILTIN: u8 = 12;
const TAG_EFFECT: u8 = 13;
const TAG_KIND: u8 = 14;
const TAG_LABEL: u8 = 15;
const TAG_TUPLE: u8 = 16;
const TAG_LIST: u8 = 17;
const TAG_RECORD: u8 = 18;
const TAG_MAP: u8 = 19;
const TAG_SET: u8 = 20;

/// Returns `true` when `bytes` begins with the `.kkb` magic header.
#[inline]
pub fn has_bytecode_magic(bytes: &[u8]) -> bool {
    bytes.len() >= 4 && bytes[..4] == BYTECODE_MAGIC
}

/// Deterministically encodes a verified [`Lambda`] with an empty host-globals
/// list into `.kkb` v2 bytes with a 32-byte SHA-256 integrity trailer.
pub fn encode_lambda(lambda: &Lambda) -> Result<Vec<u8>, BytecodeError> {
    encode_host_bytecode(lambda, &[])
}

/// Decodes, integrity-verifies (SHA-256), and CFG-verifies
/// ([`Lambda::verify_detailed`]) a `.kkb` v2 bytecode buffer into an immutable
/// `Arc<Lambda>`.
pub fn decode_lambda(bytes: &[u8]) -> Result<Arc<Lambda>, BytecodeError> {
    let (lambda, _) = decode_host_bytecode(bytes)?;
    Ok(lambda)
}

/// Deterministically encodes a verified [`Lambda`] together with its sorted
/// `expected_globals` host fingerprint into `.kkb` v2 bytes with a SHA-256
/// integrity trailer.
pub fn encode_host_bytecode(
    lambda: &Lambda,
    expected_globals: &[String],
) -> Result<Vec<u8>, BytecodeError> {
    lambda
        .verify_detailed()
        .map_err(|e| BytecodeError::new(format!("Cannot serialize unverified bytecode: {}", e)))?;

    if expected_globals.len() > MAX_GLOBALS {
        return Err(BytecodeError::new(format!(
            "Bytecode expected_globals count {} exceeds maximum {}",
            expected_globals.len(),
            MAX_GLOBALS
        )));
    }

    // Collect deduplicated sources across the entire lambda tree so `prelude.kk`
    // and user source files are serialized at most once.
    let mut source_index: BTreeMap<(String, String), u32> = BTreeMap::new();
    let mut sources: Vec<(String, String)> = Vec::new();
    collect_sources_lambda(lambda, &mut source_index, &mut sources, 0)?;

    let mut payload = Vec::new();
    write_u32(&mut payload, expected_globals.len() as u32);
    for g in expected_globals {
        write_str(&mut payload, g)?;
    }

    write_u32(&mut payload, sources.len() as u32);
    for (path, contents) in &sources {
        write_str(&mut payload, path)?;
        write_str(&mut payload, contents)?;
    }

    encode_lambda_body(lambda, &source_index, &mut payload, 0)?;

    let total_len = HEADER_LEN
        .checked_add(payload.len())
        .and_then(|n| n.checked_add(SHA256_LEN))
        .ok_or_else(|| BytecodeError::new("Encoded bytecode size overflow"))?;
    if total_len > MAX_BYTECODE_BYTES {
        return Err(BytecodeError::new(format!(
            "Encoded bytecode size {} exceeds maximum {} bytes",
            total_len, MAX_BYTECODE_BYTES
        )));
    }

    let mut out = Vec::with_capacity(total_len);
    out.extend_from_slice(&BYTECODE_MAGIC);
    out.extend_from_slice(&BYTECODE_VERSION.to_be_bytes());
    out.extend_from_slice(&0u32.to_be_bytes());
    out.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    out.extend_from_slice(&payload);
    let digest = Sha256::digest_bytes(&out);
    out.extend_from_slice(&digest);
    Ok(out)
}

struct DecodeCtx<'a> {
    sources: &'a [Arc<Source>],
    allow_builtin_std_effects: bool,
    user_effect_remap: BTreeMap<u64, EffectId>,
}

/// Decodes, verifies the SHA-256 trailer in constant time, validates all
/// structural bounds and reserved effect IDs, remaps all generative user
/// [`EffectId`]s (`>= 100`) to fresh per-load IDs, and runs full
/// [`Lambda::verify_detailed`] verification before returning
/// `(Arc<Lambda>, expected_globals)`.
pub fn decode_host_bytecode(bytes: &[u8]) -> Result<(Arc<Lambda>, Vec<String>), BytecodeError> {
    decode_host_bytecode_with_policy(bytes, true)
}

/// Like [`decode_host_bytecode`], additionally rejecting any reserved built-in
/// `std.*` [`EffectId`] (`< 100`, other than core `Condition` and `Warning`) so
/// untrusted `.kkb` v2 payloads cannot forge authenticated capability tokens.
pub fn decode_host_bytecode_untrusted(
    bytes: &[u8],
) -> Result<(Arc<Lambda>, Vec<String>), BytecodeError> {
    decode_host_bytecode_with_policy(bytes, false)
}

fn decode_host_bytecode_with_policy(
    bytes: &[u8],
    allow_builtin_std_effects: bool,
) -> Result<(Arc<Lambda>, Vec<String>), BytecodeError> {
    if bytes.len() < HEADER_LEN + SHA256_LEN {
        return Err(BytecodeError::new("Truncated .kkb bytecode buffer"));
    }
    if bytes.len() > MAX_BYTECODE_BYTES {
        return Err(BytecodeError::new(format!(
            ".kkb bytecode buffer length {} exceeds maximum {} bytes",
            bytes.len(),
            MAX_BYTECODE_BYTES
        )));
    }
    if bytes[0..4] != BYTECODE_MAGIC {
        return Err(BytecodeError::new("Invalid .kkb bytecode magic header"));
    }
    let version = u32::from_be_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
    if version != BYTECODE_VERSION {
        return Err(BytecodeError::new(format!(
            "Unsupported .kkb bytecode version {} (expected {})",
            version, BYTECODE_VERSION
        )));
    }
    let flags = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if flags != 0 {
        return Err(BytecodeError::new(format!(
            "Unsupported .kkb bytecode flags 0x{:08x}",
            flags
        )));
    }
    let payload_len = u32::from_be_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]) as usize;
    let expected_total = HEADER_LEN
        .checked_add(payload_len)
        .and_then(|n| n.checked_add(SHA256_LEN))
        .ok_or_else(|| BytecodeError::new("Corrupted .kkb payload length"))?;
    if expected_total != bytes.len() {
        return Err(BytecodeError::new(format!(
            "Corrupted .kkb length: header declares {} payload bytes (total {}), buffer has {} bytes",
            payload_len,
            expected_total,
            bytes.len()
        )));
    }

    let body_end = HEADER_LEN + payload_len;
    let computed = Sha256::digest_bytes(&bytes[..body_end]);
    let trailer = &bytes[body_end..];
    if !ct_eq_32(&computed, trailer) {
        return Err(BytecodeError::new(
            "SHA-256 integrity check failed on .kkb bytecode",
        ));
    }

    let mut cur = Cursor::new(&bytes[HEADER_LEN..body_end]);

    let globals_len = cur.read_u32()? as usize;
    if globals_len > MAX_GLOBALS {
        return Err(BytecodeError::new(format!(
            ".kkb expected_globals count {} exceeds maximum {}",
            globals_len, MAX_GLOBALS
        )));
    }
    let mut expected_globals = Vec::with_capacity(globals_len.min(MAX_PREALLOC));
    for _ in 0..globals_len {
        expected_globals.push(cur.read_str(4_096)?);
    }

    let src_len = cur.read_u32()? as usize;
    if src_len > MAX_SOURCES {
        return Err(BytecodeError::new(format!(
            ".kkb source table size {} exceeds maximum {}",
            src_len, MAX_SOURCES
        )));
    }
    let mut sources: Vec<Arc<Source>> = Vec::with_capacity(src_len.min(MAX_PREALLOC));
    for _ in 0..src_len {
        let path = cur.read_str(4_096)?;
        let contents = cur.read_str(MAX_STRING_BYTES)?;
        // Always instantiate decoded sources with User provenance (never BuiltinStd).
        sources.push(Source::named(&contents, &path));
    }

    let mut ctx = DecodeCtx {
        sources: &sources,
        allow_builtin_std_effects,
        user_effect_remap: BTreeMap::new(),
    };
    let mut lambda = decode_lambda_body(&mut cur, &mut ctx, 0)?;
    if !cur.is_eof() {
        return Err(BytecodeError::new(format!(
            ".kkb payload has {} unexpected trailing byte(s)",
            cur.remaining()
        )));
    }

    // Strictly verify the decoded chunk against the normative portable Core ISA
    // (rejecting any VM-internal superinstructions on disk), then perform
    // interpreter-local peephole superinstruction fusion at load time.
    lambda
        .verify_portable_core()
        .map_err(|e| BytecodeError::new(format!("Decoded .kkb bytecode failed verification: {}", e)))?;
    lambda.fuse_superinstructions();

    Ok((Arc::new(lambda), expected_globals))
}

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8]) -> bool {
    if b.len() != 32 {
        return false;
    }
    let mut diff: u8 = 0;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn intern_source(
    src: &Arc<Source>,
    index: &mut BTreeMap<(String, String), u32>,
    table: &mut Vec<(String, String)>,
) -> Result<u32, String> {
    let key = (src.path_display(), src.contents.clone());
    if let Some(&id) = index.get(&key) {
        return Ok(id);
    }
    if table.len() >= MAX_SOURCES {
        return Err(format!(
            "Bytecode references more than {} distinct sources",
            MAX_SOURCES
        ));
    }
    let id = table.len() as u32;
    table.push(key.clone());
    index.insert(key, id);
    Ok(id)
}

fn collect_sources_lambda(
    lambda: &Lambda,
    index: &mut BTreeMap<(String, String), u32>,
    table: &mut Vec<(String, String)>,
    depth: usize,
) -> Result<(), String> {
    if depth > MAX_DEPTH {
        return Err("Bytecode lambda nesting depth exceeds limit".to_string());
    }
    for (_, sp) in &lambda.spans {
        let _ = intern_source(sp.source(), index, table)?;
    }
    for c in &lambda.constants {
        collect_sources_data(c, index, table, depth + 1)?;
    }
    Ok(())
}

fn collect_sources_data(
    data: &Data,
    index: &mut BTreeMap<(String, String), u32>,
    table: &mut Vec<(String, String)>,
    depth: usize,
) -> Result<(), String> {
    if depth > MAX_DEPTH {
        return Err("Bytecode constant nesting depth exceeds limit".to_string());
    }
    match data {
        Data::Lambda(lam) => collect_sources_lambda(lam, index, table, depth + 1),
        Data::PartialBuiltin(pb) => {
            for arg in &pb.0.args {
                collect_sources_data(arg, index, table, depth + 1)?;
            }
            Ok(())
        }
        Data::Label(lbl) => collect_sources_data(&lbl.1, index, table, depth + 1),
        Data::Tuple(items) => {
            for x in items.iter() {
                collect_sources_data(x, index, table, depth + 1)?;
            }
            Ok(())
        }
        Data::List(items) => {
            for x in items.iter() {
                collect_sources_data(x, index, table, depth + 1)?;
            }
            Ok(())
        }
        Data::Record(rec) => {
            for (_, v) in rec.iter() {
                collect_sources_data(v, index, table, depth + 1)?;
            }
            Ok(())
        }
        Data::Map(m) => {
            for (k, v) in m.iter() {
                collect_sources_data(k, index, table, depth + 1)?;
                collect_sources_data(v, index, table, depth + 1)?;
            }
            Ok(())
        }
        Data::Set(s) => {
            for x in s.iter() {
                collect_sources_data(x, index, table, depth + 1)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn write_u16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_be_bytes());
}

fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_be_bytes());
}

fn write_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_be_bytes());
}

fn write_str(out: &mut Vec<u8>, s: &str) -> Result<(), String> {
    if s.len() > MAX_STRING_BYTES {
        return Err(format!(
            "String length {} exceeds bytecode limit {}",
            s.len(),
            MAX_STRING_BYTES
        ));
    }
    write_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn encode_lambda_body(
    lambda: &Lambda,
    source_index: &BTreeMap<(String, String), u32>,
    out: &mut Vec<u8>,
    depth: usize,
) -> Result<(), String> {
    if depth > MAX_DEPTH {
        return Err("Bytecode lambda nesting depth exceeds limit".to_string());
    }
    // Emit strictly the normative portable Core ISA onto the `.kkb` wire format
    // by expanding any interpreter-internal peephole superinstructions first.
    let core_owned;
    let frame = if lambda.has_vm_superinstructions() {
        core_owned = lambda.defuse_frame_superinstructions()?;
        &core_owned
    } else {
        lambda
    };
    if frame.code.len() > MAX_CODE_BYTES {
        return Err(format!(
            "Lambda code size {} exceeds limit {}",
            frame.code.len(),
            MAX_CODE_BYTES
        ));
    }
    if frame.constants.len() > MAX_CONSTANTS {
        return Err(format!(
            "Lambda constants count {} exceeds limit {}",
            frame.constants.len(),
            MAX_CONSTANTS
        ));
    }
    if frame.captures.len() > MAX_CAPTURES {
        return Err(format!(
            "Lambda captures count {} exceeds limit {}",
            frame.captures.len(),
            MAX_CAPTURES
        ));
    }
    if frame.spans.len() > MAX_SPANS {
        return Err(format!(
            "Lambda spans count {} exceeds limit {}",
            frame.spans.len(),
            MAX_SPANS
        ));
    }

    write_u32(out, frame.decls as u32);
    write_u16(out, frame.arity);
    write_u32(out, frame.code.len() as u32);
    out.extend_from_slice(&frame.code);

    write_u32(out, frame.captures.len() as u32);
    for cap in &frame.captures {
        match *cap {
            Captured::Local(idx) => {
                out.push(0);
                write_u32(out, idx as u32);
            }
            Captured::Nonlocal(idx) => {
                out.push(1);
                write_u32(out, idx as u32);
            }
        }
    }

    write_u32(out, frame.spans.len() as u32);
    for (ip, sp) in &frame.spans {
        write_u32(out, *ip as u32);
        let key = (sp.source().path_display(), sp.source().contents.clone());
        let src_id = *source_index
            .get(&key)
            .ok_or_else(|| "Internal error: missing interned source for span".to_string())?;
        write_u32(out, src_id);
        write_u32(out, sp.start() as u32);
        write_u32(out, sp.len() as u32);
    }

    write_u32(out, frame.constants.len() as u32);
    for constant in &frame.constants {
        encode_data(constant, source_index, out, depth + 1)?;
    }
    Ok(())
}

fn encode_data(
    data: &Data,
    source_index: &BTreeMap<(String, String), u32>,
    out: &mut Vec<u8>,
    depth: usize,
) -> Result<(), String> {
    if depth > MAX_DEPTH {
        return Err("Bytecode constant nesting depth exceeds limit".to_string());
    }
    match data {
        Data::Unit => out.push(TAG_UNIT),
        Data::Boolean(b) => {
            out.push(TAG_BOOL);
            out.push(u8::from(*b));
        }
        Data::Integer(n) => {
            out.push(TAG_INT);
            out.extend_from_slice(&n.to_be_bytes());
        }
        Data::Float(f) => {
            out.push(TAG_FLOAT);
            out.extend_from_slice(&f.to_bits().to_be_bytes());
        }
        Data::Rat(r) => {
            out.push(TAG_RAT);
            out.extend_from_slice(&r.num().to_be_bytes());
            out.extend_from_slice(&r.den().to_be_bytes());
        }
        Data::String(s) => {
            out.push(TAG_STRING);
            write_str(out, s.as_str())?;
        }
        Data::Keyword(k) => {
            out.push(TAG_KEYWORD);
            write_str(out, k.as_str())?;
        }
        Data::Bytes(b) => {
            if b.len() > MAX_STRING_BYTES {
                return Err("Bytecode Bytes constant exceeds limit".to_string());
            }
            out.push(TAG_BYTES);
            write_u32(out, b.len() as u32);
            out.extend_from_slice(b.as_slice());
        }
        Data::FloatArray(arr) => {
            if arr.len() > MAX_COLLECTION_ELEMS {
                return Err("Bytecode FloatArray constant exceeds limit".to_string());
            }
            out.push(TAG_FLOAT_ARRAY);
            write_u32(out, arr.len() as u32);
            for &f in arr.iter() {
                out.extend_from_slice(&f.to_bits().to_be_bytes());
            }
        }
        Data::Regex(rx) => {
            out.push(TAG_REGEX);
            let flags = rx.flags();
            let mut flags_bits = 0u8;
            if flags.ignore_case {
                flags_bits |= 1 << 0;
            }
            if flags.ratchet {
                flags_bits |= 1 << 1;
            }
            if flags.sigspace {
                flags_bits |= 1 << 2;
            }
            if flags.ascii {
                flags_bits |= 1 << 3;
            }
            if rx.sym_literal().is_some() {
                flags_bits |= 1 << 4;
            }
            if !rx.params().is_empty() {
                flags_bits |= 1 << 5;
            }
            out.push(flags_bits);
            write_str(out, rx.source())?;
            if let Some(sym) = rx.sym_literal() {
                write_str(out, sym)?;
            }
            if !rx.params().is_empty() {
                if rx.params().len() > 32 {
                    return Err("Regex parameter count exceeds .kkb limit (32)".to_string());
                }
                write_u16(out, rx.params().len() as u16);
                for p in rx.params() {
                    write_str(out, p)?;
                }
            }
        }
        Data::Lambda(lam) => {
            out.push(TAG_LAMBDA);
            encode_lambda_body(lam, source_index, out, depth + 1)?;
        }
        Data::Builtin(b) => {
            out.push(TAG_BUILTIN);
            write_str(out, b.name())?;
        }
        Data::PartialBuiltin(pb) => {
            if pb.0.args.len() > MAX_COLLECTION_ELEMS {
                return Err("Bytecode PartialBuiltin args exceed limit".to_string());
            }
            out.push(TAG_PARTIAL_BUILTIN);
            write_str(out, pb.0.builtin.name())?;
            write_u32(out, pb.0.args.len() as u32);
            for arg in &pb.0.args {
                encode_data(arg, source_index, out, depth + 1)?;
            }
        }
        Data::Effect(eff) => {
            out.push(TAG_EFFECT);
            write_u64(out, eff.0.raw());
            write_str(out, &eff.1)?;
        }
        Data::Kind(k) => {
            out.push(TAG_KIND);
            write_str(out, k.as_str())?;
        }
        Data::Label(lbl) => {
            if lbl.opaque().is_some() {
                return Err("Cannot serialize opaque `Label` into .kkb bytecode".to_string());
            }
            out.push(TAG_LABEL);
            write_str(out, &lbl.0)?;
            encode_data(&lbl.1, source_index, out, depth + 1)?;
        }
        Data::Tuple(items) => {
            if items.len() > MAX_COLLECTION_ELEMS {
                return Err("Bytecode Tuple constant exceeds limit".to_string());
            }
            out.push(TAG_TUPLE);
            write_u32(out, items.len() as u32);
            for x in items.iter() {
                encode_data(x, source_index, out, depth + 1)?;
            }
        }
        Data::List(items) => {
            if items.len() > MAX_COLLECTION_ELEMS {
                return Err("Bytecode List constant exceeds limit".to_string());
            }
            out.push(TAG_LIST);
            write_u32(out, items.len() as u32);
            for x in items.iter() {
                encode_data(x, source_index, out, depth + 1)?;
            }
        }
        Data::Record(rec) => {
            if rec.opaque().is_some() {
                return Err("Cannot serialize opaque `Record` into .kkb bytecode".to_string());
            }
            if rec.len() > MAX_COLLECTION_ELEMS {
                return Err("Bytecode Record constant exceeds limit".to_string());
            }
            out.push(TAG_RECORD);
            // Sort fields deterministically by key.
            let mut entries: Vec<(&str, &Data)> =
                rec.iter().map(|(k, v)| (k.as_str(), v)).collect();
            entries.sort_by(|a, b| a.0.cmp(b.0));
            write_u32(out, entries.len() as u32);
            for (k, v) in entries {
                write_str(out, k)?;
                encode_data(v, source_index, out, depth + 1)?;
            }
        }
        Data::Map(m) => {
            if m.len() > MAX_COLLECTION_ELEMS {
                return Err("Bytecode Map constant exceeds limit".to_string());
            }
            out.push(TAG_MAP);
            write_u32(out, m.len() as u32);
            for (k, v) in m.iter() {
                encode_data(k, source_index, out, depth + 1)?;
                encode_data(v, source_index, out, depth + 1)?;
            }
        }
        Data::Set(s) => {
            if s.len() > MAX_COLLECTION_ELEMS {
                return Err("Bytecode Set constant exceeds limit".to_string());
            }
            out.push(TAG_SET);
            write_u32(out, s.len() as u32);
            for x in s.iter() {
                encode_data(x, source_index, out, depth + 1)?;
            }
        }
        Data::SecretBytes(_) => {
            return Err("Cannot serialize `Secret-Bytes` into .kkb bytecode".to_string());
        }
        other => {
            return Err(format!(
                "Cannot serialize runtime-only `{}` value into .kkb bytecode",
                other.kind_name()
            ));
        }
    }
    Ok(())
}

struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.data.len()
    }

    fn read_bytes(&mut self, len: usize) -> Result<&'a [u8], String> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| "Bytecode offset overflow".to_string())?;
        if end > self.data.len() {
            return Err("Unexpected EOF decoding .kkb bytecode".to_string());
        }
        let slice = &self.data[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, String> {
        Ok(self.read_bytes(1)?[0])
    }

    fn read_u16(&mut self) -> Result<u16, String> {
        let b = self.read_bytes(2)?;
        Ok(u16::from_be_bytes([b[0], b[1]]))
    }

    fn read_u32(&mut self) -> Result<u32, String> {
        let b = self.read_bytes(4)?;
        Ok(u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn read_u64(&mut self) -> Result<u64, String> {
        let b = self.read_bytes(8)?;
        Ok(u64::from_be_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    fn read_i64(&mut self) -> Result<i64, String> {
        let b = self.read_bytes(8)?;
        Ok(i64::from_be_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    fn read_i128(&mut self) -> Result<i128, String> {
        let b = self.read_bytes(16)?;
        let mut arr = [0u8; 16];
        arr.copy_from_slice(b);
        Ok(i128::from_be_bytes(arr))
    }

    fn read_u128(&mut self) -> Result<u128, String> {
        let b = self.read_bytes(16)?;
        let mut arr = [0u8; 16];
        arr.copy_from_slice(b);
        Ok(u128::from_be_bytes(arr))
    }

    fn read_str(&mut self, max_len: usize) -> Result<String, String> {
        let len = self.read_u32()? as usize;
        if len > max_len {
            return Err(format!(
                "Bytecode string length {} exceeds limit {}",
                len, max_len
            ));
        }
        let raw = self.read_bytes(len)?;
        let s = core::str::from_utf8(raw)
            .map_err(|_| "Invalid UTF-8 string in .kkb bytecode".to_string())?;
        Ok(s.to_string())
    }
}

fn decode_lambda_body(
    cur: &mut Cursor<'_>,
    ctx: &mut DecodeCtx<'_>,
    depth: usize,
) -> Result<Lambda, String> {
    if depth > MAX_DEPTH {
        return Err("Bytecode lambda nesting depth exceeds maximum".to_string());
    }
    let decls = cur.read_u32()? as usize;
    let arity = cur.read_u16()?;
    let code_len = cur.read_u32()? as usize;
    if code_len > MAX_CODE_BYTES {
        return Err(format!(
            "Bytecode code length {} exceeds maximum {}",
            code_len, MAX_CODE_BYTES
        ));
    }
    let code = cur.read_bytes(code_len)?.to_vec();

    let cap_len = cur.read_u32()? as usize;
    if cap_len > MAX_CAPTURES {
        return Err(format!(
            "Bytecode capture count {} exceeds maximum {}",
            cap_len, MAX_CAPTURES
        ));
    }
    let mut captures = Vec::with_capacity(cap_len.min(MAX_PREALLOC));
    for _ in 0..cap_len {
        let kind = cur.read_u8()?;
        let idx = cur.read_u32()? as usize;
        match kind {
            0 => captures.push(Captured::Local(idx)),
            1 => captures.push(Captured::Nonlocal(idx)),
            other => return Err(format!("Invalid capture tag {} in .kkb bytecode", other)),
        }
    }

    let spans_len = cur.read_u32()? as usize;
    if spans_len > MAX_SPANS {
        return Err(format!(
            "Bytecode span count {} exceeds maximum {}",
            spans_len, MAX_SPANS
        ));
    }
    let mut spans = Vec::with_capacity(spans_len.min(MAX_PREALLOC));
    for _ in 0..spans_len {
        let ip = cur.read_u32()? as usize;
        let src_id = cur.read_u32()? as usize;
        let start = cur.read_u32()? as usize;
        let len = cur.read_u32()? as usize;
        let src = ctx
            .sources
            .get(src_id)
            .ok_or_else(|| format!("Invalid source index {} in .kkb span table", src_id))?;
        let end = start
            .checked_add(len)
            .ok_or_else(|| "Span offset overflow in .kkb bytecode".to_string())?;
        if end > src.contents.len()
            || !src.contents.is_char_boundary(start)
            || !src.contents.is_char_boundary(end)
        {
            return Err("Invalid UTF-8 span bounds in .kkb bytecode".to_string());
        }
        spans.push((ip, Span::new(src, start, len)));
    }

    let consts_len = cur.read_u32()? as usize;
    if consts_len > MAX_CONSTANTS {
        return Err(format!(
            "Bytecode constant pool length {} exceeds maximum {}",
            consts_len, MAX_CONSTANTS
        ));
    }
    let mut constants = Vec::with_capacity(consts_len.min(MAX_PREALLOC));
    for _ in 0..consts_len {
        constants.push(decode_data(cur, ctx, depth + 1)?);
    }

    Ok(Lambda {
        decls,
        arity,
        code,
        spans,
        constants,
        captures,
    })
}

fn decode_data(
    cur: &mut Cursor<'_>,
    ctx: &mut DecodeCtx<'_>,
    depth: usize,
) -> Result<Data, String> {
    if depth > MAX_DEPTH {
        return Err("Bytecode constant nesting depth exceeds maximum".to_string());
    }
    let tag = cur.read_u8()?;
    match tag {
        TAG_UNIT => Ok(Data::Unit),
        TAG_BOOL => match cur.read_u8()? {
            0 => Ok(Data::Boolean(false)),
            1 => Ok(Data::Boolean(true)),
            other => Err(format!("Invalid boolean byte {} in .kkb bytecode", other)),
        },
        TAG_INT => Ok(Data::Integer(cur.read_i64()?)),
        TAG_FLOAT => Ok(Data::Float(f64::from_bits(cur.read_u64()?))),
        TAG_RAT => {
            let num = cur.read_i128()?;
            let den = cur.read_u128()?;
            let rat = Rat::from_raw_parts(num, den)
                .map_err(|e| format!("Invalid Rat constant in .kkb bytecode: {}", e))?;
            Ok(Data::rat(rat))
        }
        TAG_STRING => Ok(Data::string(cur.read_str(MAX_STRING_BYTES)?)),
        TAG_KEYWORD => Ok(Data::keyword(cur.read_str(4_096)?)),
        TAG_BYTES => {
            let len = cur.read_u32()? as usize;
            if len > MAX_STRING_BYTES {
                return Err("Bytecode Bytes constant exceeds limit".to_string());
            }
            Ok(Data::bytes(cur.read_bytes(len)?.to_vec()))
        }
        TAG_FLOAT_ARRAY => {
            let len = cur.read_u32()? as usize;
            if len > MAX_COLLECTION_ELEMS {
                return Err("Bytecode FloatArray constant exceeds limit".to_string());
            }
            let mut vals = Vec::with_capacity(len.min(MAX_PREALLOC));
            for _ in 0..len {
                vals.push(f64::from_bits(cur.read_u64()?));
            }
            Ok(Data::float_array(vals))
        }
        TAG_REGEX => {
            let flags_bits = cur.read_u8()?;
            if (flags_bits & !0x3F) != 0 {
                return Err(format!(
                    "Invalid regex flag bits 0x{:02x} in .kkb bytecode",
                    flags_bits
                ));
            }
            let flags = RegexFlags {
                ignore_case: (flags_bits & (1 << 0)) != 0,
                ratchet: (flags_bits & (1 << 1)) != 0,
                sigspace: (flags_bits & (1 << 2)) != 0,
                ascii: (flags_bits & (1 << 3)) != 0,
            };
            let has_sym = (flags_bits & (1 << 4)) != 0;
            let has_params = (flags_bits & (1 << 5)) != 0;
            let source = cur.read_str(crate::regex::MAX_REGEX_PATTERN_BYTES)?;
            let sym_literal = if has_sym {
                Some(cur.read_str(1_024)?)
            } else {
                None
            };
            let params = if has_params {
                let count = cur.read_u16()? as usize;
                if count == 0 || count > 32 {
                    return Err(format!(
                        "Invalid regex parameter count {} in .kkb bytecode",
                        count
                    ));
                }
                let mut ps = Vec::with_capacity(count);
                for _ in 0..count {
                    ps.push(cur.read_str(128)?);
                }
                ps
            } else {
                Vec::new()
            };
            let prog =
                RegexProgram::compile_full(&source, flags, sym_literal.as_deref(), &params)
                    .map_err(|e| format!("Invalid regex in .kkb bytecode: {}", e))?;
            Ok(Data::Regex(Arc::new(prog)))
        }
        TAG_LAMBDA => {
            let lam = decode_lambda_body(cur, ctx, depth + 1)?;
            Ok(Data::Lambda(Arc::new(lam)))
        }
        TAG_BUILTIN => {
            let name = cur.read_str(256)?;
            let builtin = Builtin::from_bytecode_name(&name)
                .ok_or_else(|| format!("Unknown builtin `{}` in .kkb bytecode", name))?;
            Ok(Data::Builtin(builtin))
        }
        TAG_PARTIAL_BUILTIN => {
            let name = cur.read_str(256)?;
            let builtin = Builtin::from_bytecode_name(&name)
                .ok_or_else(|| format!("Unknown builtin `{}` in .kkb bytecode", name))?;
            let arg_len = cur.read_u32()? as usize;
            let arity = builtin.arity();
            if arg_len == 0 || arg_len >= arity || arg_len > MAX_COLLECTION_ELEMS {
                return Err(format!(
                    "Bytecode PartialBuiltin `{}` arg count {} invalid for arity {}",
                    name, arg_len, arity
                ));
            }
            let mut args = Vec::with_capacity(arg_len.min(MAX_PREALLOC));
            for _ in 0..arg_len {
                args.push(decode_data(cur, ctx, depth + 1)?);
            }
            Ok(Data::partial_builtin(builtin, args))
        }
        TAG_EFFECT => {
            let raw_id = cur.read_u64()?;
            let name = cur.read_str(256)?;
            let id = EffectId::from_raw_unchecked(raw_id);
            let final_id = if raw_id < 100 {
                // Core Condition/Warning must match their exact canonical names;
                // reserved built-in std.* capability IDs are permitted only when
                // the caller's decode policy explicitly allows them.
                let is_core_cond = id == CONDITION_EFFECT_ID && name == "Condition";
                let is_core_warn = id == WARNING_EFFECT_ID && name == "Warning";
                let is_std = ctx.allow_builtin_std_effects
                    && builtin_std_effect_id(&name) == Some(id);
                if !(is_core_cond || is_core_warn || is_std) {
                    return Err(format!(
                        "Invalid reserved EffectId {} for effect `{}` in .kkb bytecode",
                        raw_id, name
                    ));
                }
                id
            } else {
                // Remap generative user EffectIds (>= 100) to fresh per-load
                // IDs so untrusted .kkb modules cannot collide with or forge
                // private user effects from other modules in the same process.
                *ctx.user_effect_remap
                    .entry(raw_id)
                    .or_insert_with(EffectId::fresh)
            };
            Ok(Data::effect(final_id, name))
        }
        TAG_KIND => Ok(Data::kind(cur.read_str(256)?)),
        TAG_LABEL => {
            let tag_name = cur.read_str(256)?;
            let inner = decode_data(cur, ctx, depth + 1)?;
            Ok(Data::label(tag_name, inner))
        }
        TAG_TUPLE => {
            let len = cur.read_u32()? as usize;
            if len > MAX_COLLECTION_ELEMS {
                return Err("Bytecode Tuple constant exceeds limit".to_string());
            }
            let mut items = Vec::with_capacity(len.min(MAX_PREALLOC));
            for _ in 0..len {
                items.push(decode_data(cur, ctx, depth + 1)?);
            }
            Ok(Data::tuple(items))
        }
        TAG_LIST => {
            let len = cur.read_u32()? as usize;
            if len > MAX_COLLECTION_ELEMS {
                return Err("Bytecode List constant exceeds limit".to_string());
            }
            let mut items = Vec::with_capacity(len.min(MAX_PREALLOC));
            for _ in 0..len {
                items.push(decode_data(cur, ctx, depth + 1)?);
            }
            Ok(Data::list(items))
        }
        TAG_RECORD => {
            let len = cur.read_u32()? as usize;
            if len > MAX_COLLECTION_ELEMS {
                return Err("Bytecode Record constant exceeds limit".to_string());
            }
            let mut map = BTreeMap::new();
            for _ in 0..len {
                let k = cur.read_str(4_096)?;
                let v = decode_data(cur, ctx, depth + 1)?;
                map.insert(k, v);
            }
            Ok(Data::record(map))
        }
        TAG_MAP => {
            let len = cur.read_u32()? as usize;
            if len > MAX_COLLECTION_ELEMS {
                return Err("Bytecode Map constant exceeds limit".to_string());
            }
            let mut map = BTreeMap::new();
            for _ in 0..len {
                let k = decode_data(cur, ctx, depth + 1)?;
                let v = decode_data(cur, ctx, depth + 1)?;
                map.insert(k, v);
            }
            Ok(Data::map(map))
        }
        TAG_SET => {
            let len = cur.read_u32()? as usize;
            if len > MAX_COLLECTION_ELEMS {
                return Err("Bytecode Set constant exceeds limit".to_string());
            }
            let mut set = BTreeSet::new();
            for _ in 0..len {
                set.insert(decode_data(cur, ctx, depth + 1)?);
            }
            Ok(Data::set(set))
        }
        other => Err(format!("Unknown constant tag {} in .kkb bytecode", other)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{effect::OS_ARGS_EFFECT_ID, opcode::Opcode};

    fn sample_verified_lambda() -> Lambda {
        let src = Source::named("x = 42\nx", "sample.kk");
        let mut child = Lambda::with_arity(1);
        child.decls = 1;
        child.captures = alloc::vec![Captured::Local(0)];
        child.constants.push(Data::Integer(7));
        child.emit(Opcode::Save);
        child.emit_u16(0);
        child.emit(Opcode::Load);
        child.emit_u16(0);
        child.emit(Opcode::LoadCap);
        child.emit_u16(0);
        child.emit(Opcode::Add);
        child.emit(Opcode::Return);
        child.emit_u16(1);
        child.spans.push((0, Span::new(&src, 0, 6)));

        let mut root = Lambda::empty();
        root.decls = 1;
        root.constants.push(Data::Unit);
        root.constants.push(Data::Boolean(true));
        root.constants.push(Data::Integer(-12345));
        root.constants.push(Data::Float(3.5));
        root.constants.push(Data::rat(Rat::new(1, 3).unwrap()));
        root.constants.push(Data::string("hello".to_string()));
        root.constants.push(Data::keyword("ok".to_string()));
        root.constants.push(Data::bytes(alloc::vec![0xDE, 0xAD, 0xBE, 0xEF]));
        root.constants.push(Data::float_array(alloc::vec![1.0, 2.5]));
        root.constants.push(Data::Regex(Arc::new(
            RegexProgram::compile("<digit>+", RegexFlags { ascii: true, ..RegexFlags::default() })
                .unwrap(),
        )));
        root.constants.push(Data::Builtin(Builtin::SmartMatch));
        root.constants.push(Data::Builtin(Builtin::StrConcat));
        root.constants.push(Data::effect(OS_ARGS_EFFECT_ID, "Os-Args".to_string()));
        root.constants.push(Data::kind("Some".to_string()));
        root.constants.push(Data::label("Some".to_string(), Data::Integer(9)));
        root.constants.push(Data::tuple(alloc::vec![Data::Integer(1), Data::Integer(2)]));
        root.constants.push(Data::list(alloc::vec![Data::string("a".to_string())]));
        let mut rec = BTreeMap::new();
        rec.insert("k".to_string(), Data::Integer(10));
        root.constants.push(Data::record(rec));
        let mut m = BTreeMap::new();
        m.insert(Data::string("a".to_string()), Data::Integer(1));
        root.constants.push(Data::map(m));
        let mut s = BTreeSet::new();
        s.insert(Data::Integer(42));
        root.constants.push(Data::set(s));
        root.constants.push(Data::Lambda(Arc::new(child)));

        root.emit(Opcode::Con);
        root.emit_u16(2);
        root.emit(Opcode::Save);
        root.emit_u16(0);
        root.emit(Opcode::Closure);
        root.emit_u16(20);
        root.emit(Opcode::Del);
        root.emit(Opcode::Load);
        root.emit_u16(0);
        root.spans.push((0, Span::new(&src, 0, 6)));
        root
    }

    #[test]
    fn round_trip_deterministic_encoding_and_sha256_tamper_detection() {
        let lam = sample_verified_lambda();
        let globals = alloc::vec!["repo".to_string(), "out".to_string()];
        let bytes_a = encode_host_bytecode(&lam, &globals).expect("encode_host_bytecode");
        let bytes_b = encode_host_bytecode(&lam, &globals).expect("deterministic re-encode");
        assert_eq!(bytes_a, bytes_b, ".kkb encoding must be byte-for-byte deterministic");
        assert!(has_bytecode_magic(&bytes_a));

        let (decoded, dec_globals) =
            decode_host_bytecode(&bytes_a).expect("decode_host_bytecode");
        assert_eq!(dec_globals, globals);
        assert_eq!(*decoded, lam);

        // Reject legacy v1 version header cleanly even with valid SHA-256.
        let mut v1_frame = bytes_a[..bytes_a.len() - SHA256_LEN].to_vec();
        v1_frame[4..8].copy_from_slice(&1u32.to_be_bytes());
        v1_frame.extend_from_slice(&Sha256::digest_bytes(&v1_frame));
        let v1_err = decode_host_bytecode(&v1_frame).expect_err("v1 .kkb must be rejected");
        assert!(v1_err.message().contains("Unsupported .kkb bytecode version 1"));

        // Flip 1 bit anywhere in header, payload, or digest -> SHA-256 must reject.
        for idx in [0, 4, 15, 20, bytes_a.len() / 2, bytes_a.len() - 1] {
            let mut tampered = bytes_a.clone();
            tampered[idx] ^= 0x01;
            assert!(
                decode_host_bytecode(&tampered).is_err(),
                "flipping byte {} must fail decode",
                idx
            );
        }

        // Truncated buffers must fail cleanly without panicking.
        for cut in [0, 3, 16, 47, bytes_a.len() - 1] {
            assert!(decode_host_bytecode(&bytes_a[..cut]).is_err());
        }
    }

    #[test]
    fn rejects_forged_reserved_effect_id_and_crafted_length_bombs() {
        // Forge a `.kkb` with valid SHA-256 whose payload claims a bogus reserved EffectId 99.
        let mut payload = Vec::new();
        write_u32(&mut payload, 0); // 0 globals
        write_u32(&mut payload, 0); // 0 sources
        write_u32(&mut payload, 0); // decls
        write_u16(&mut payload, 0); // arity
        write_u32(&mut payload, 3); // code len
        payload.push(Opcode::Con as u8);
        payload.extend_from_slice(&0u16.to_le_bytes());
        write_u32(&mut payload, 0); // captures
        write_u32(&mut payload, 0); // spans
        write_u32(&mut payload, 1); // 1 constant
        payload.push(TAG_EFFECT);
        write_u64(&mut payload, 99); // bogus reserved ID < 100
        write_str(&mut payload, "Evil-Effect").unwrap();

        let mut frame = Vec::new();
        frame.extend_from_slice(&BYTECODE_MAGIC);
        frame.extend_from_slice(&BYTECODE_VERSION.to_be_bytes());
        frame.extend_from_slice(&0u32.to_be_bytes());
        frame.extend_from_slice(&(payload.len() as u32).to_be_bytes());
        frame.extend_from_slice(&payload);
        frame.extend_from_slice(&Sha256::digest_bytes(&frame));

        let err = decode_lambda(&frame).expect_err("bogus reserved EffectId must be rejected");
        assert!(err.message().contains("Invalid reserved EffectId"));

        // Crafted huge collection count with valid SHA-256 must fail on EOF, never OOM.
        let mut bomb = Vec::new();
        write_u32(&mut bomb, 0);
        write_u32(&mut bomb, 0);
        write_u32(&mut bomb, 0);
        write_u16(&mut bomb, 0);
        write_u32(&mut bomb, 0);
        write_u32(&mut bomb, 0);
        write_u32(&mut bomb, 0);
        write_u32(&mut bomb, 65_000); // claims 65,000 constants in empty stream
        let mut bomb_frame = Vec::new();
        bomb_frame.extend_from_slice(&BYTECODE_MAGIC);
        bomb_frame.extend_from_slice(&BYTECODE_VERSION.to_be_bytes());
        bomb_frame.extend_from_slice(&0u32.to_be_bytes());
        bomb_frame.extend_from_slice(&(bomb.len() as u32).to_be_bytes());
        bomb_frame.extend_from_slice(&bomb);
        bomb_frame.extend_from_slice(&Sha256::digest_bytes(&bomb_frame));
        assert!(decode_lambda(&bomb_frame).is_err());
    }

    #[test]
    fn round_trip_regex_sym_literal_preserves_multi_sym_dispatch() {
        let sym_rx = RegexProgram::compile_with_sym(
            "<sym>",
            RegexFlags {
                ratchet: true,
                ascii: true,
                ..RegexFlags::default()
            },
            Some("true"),
        )
        .expect("compile_with_sym");
        assert_eq!(sym_rx.sym_literal(), Some("true"));

        let mut lam = Lambda::empty();
        lam.constants.push(Data::Regex(Arc::new(sym_rx)));
        lam.emit(Opcode::Con);
        lam.emit_u16(0);

        let encoded = encode_host_bytecode(&lam, &[]).expect("encode sym regex");
        let (decoded, _) = decode_host_bytecode(&encoded).expect("decode sym regex");
        assert_eq!(*decoded, lam);

        let Data::Regex(decoded_rx) = &decoded.constants[0] else {
            panic!("expected Data::Regex constant");
        };
        assert_eq!(decoded_rx.sym_literal(), Some("true"));
        let mut budget = 10_000;
        let hit = decoded_rx
            .find_first("true", &mut budget)
            .expect("decoded <sym> regex must not fail with MissingRule(\"sym\")")
            .expect("decoded <sym> regex must match \"true\"");
        assert_eq!(hit.text, "true");
        assert_eq!(hit.captures.get("sym").map(String::as_str), Some("true"));
        assert!(decoded_rx.find_first("false", &mut budget).unwrap().is_none());
    }

    #[test]
    fn round_trip_regex_named_params_preserves_parameterized_rules() {
        let param_rx = RegexProgram::compile_with_params(
            "^^ <hspace>* $delim $$",
            RegexFlags {
                ratchet: true,
                ascii: true,
                ..RegexFlags::default()
            },
            &["delim"],
        )
        .expect("compile_with_params");
        assert_eq!(param_rx.params(), &["delim".to_string()]);

        let mut lam = Lambda::empty();
        lam.constants.push(Data::Regex(Arc::new(param_rx)));
        lam.emit(Opcode::Con);
        lam.emit_u16(0);

        let encoded = encode_host_bytecode(&lam, &[]).expect("encode parameterized regex");
        let (decoded, _) = decode_host_bytecode(&encoded).expect("decode parameterized regex");
        assert_eq!(*decoded, lam);
        let Data::Regex(decoded_rx) = &decoded.constants[0] else {
            panic!("expected Data::Regex constant");
        };
        assert_eq!(decoded_rx.params(), &["delim".to_string()]);
    }

    #[test]
    fn kkb_wire_format_excludes_vm_superinstructions_and_refuses_at_load_time() {
        // Build a valid lambda containing fused superinstructions across jumps and constants.
        let src = Source::named("x + 1", "super.kk");
        let mut lam = Lambda::empty();
        lam.decls = 2;
        lam.constants.push(Data::Integer(10));
        lam.constants.push(Data::Integer(1));
        lam.constants.push(Data::string("field_a"));

        // pc 0: Con 0; Save 0; Con 1; Save 1
        lam.emit(Opcode::Con);
        lam.emit_u16(0);
        lam.emit(Opcode::Save);
        lam.emit_u16(0);
        lam.emit(Opcode::Con);
        lam.emit_u16(1);
        lam.emit(Opcode::Save);
        lam.emit_u16(1);
        // pc 12: LoadConLtJump(0, 1, end_pc) -> 9 bytes -> pc 21
        let jmp_pc = lam.code.len();
        lam.emit(Opcode::LoadConLtJump);
        lam.emit_u16(0);
        lam.emit_u16(1);
        lam.emit_u32(0); // patched below
        // pc 21: LoadAdd(0, 1); Del -> 6 bytes -> pc 27
        lam.emit(Opcode::LoadAdd);
        lam.emit_u16(0);
        lam.emit_u16(1);
        lam.emit(Opcode::Del);
        // pc 27: MoveAddCon(0, 1) -> 5 bytes -> pc 32
        lam.emit(Opcode::MoveAddCon);
        lam.emit_u16(0);
        lam.emit_u16(1);
        // pc 32: Jump(end) -> 5 bytes -> pc 37
        let jump2_pc = lam.code.len();
        lam.emit(Opcode::Jump);
        lam.emit_u32(0);
        // pc 37: Con 0 (false branch)
        let false_pc = lam.code.len() as u32;
        lam.emit(Opcode::Con);
        lam.emit_u16(0);
        // pc 40: end
        let end_pc = lam.code.len() as u32;
        lam.code[jmp_pc + 5..jmp_pc + 9].copy_from_slice(&false_pc.to_le_bytes());
        lam.code[jump2_pc + 1..jump2_pc + 5].copy_from_slice(&end_pc.to_le_bytes());
        lam.spans.push((0, Span::new(&src, 0, 5)));

        assert!(lam.has_vm_superinstructions());
        assert!(lam.verify_detailed().is_ok());
        assert!(lam.verify_portable_core().is_err());

        // 1. Defused portable core passes verify_portable_core with zero superinstructions.
        let core = lam.defuse_frame_superinstructions().expect("defuse");
        assert!(!core.has_vm_superinstructions());
        assert!(core.verify_portable_core().is_ok());

        // 2. Wire `.kkb` encoding emits strictly portable Core ISA and round-trips deterministically.
        let encoded_a = encode_host_bytecode(&lam, &[]).expect("encode fused lambda");
        let (decoded, _) = decode_host_bytecode(&encoded_a).expect("decode + load-time fuse");
        assert!(decoded.has_vm_superinstructions(), "load-time fusion must re-fuse hot windows");
        assert!(decoded.verify_detailed().is_ok());
        assert_eq!(*decoded, lam);
        let encoded_b = encode_host_bytecode(&decoded, &[]).expect("re-encode");
        assert_eq!(encoded_a, encoded_b);

        // 3. Forged `.kkb` containing a raw VM-internal superinstruction (with valid SHA-256)
        // must be rejected by `decode_lambda`.
        let mut forged_payload = Vec::new();
        write_u32(&mut forged_payload, 0); // globals
        write_u32(&mut forged_payload, 0); // sources
        write_u32(&mut forged_payload, 2); // decls
        write_u16(&mut forged_payload, 0); // arity
        let mut raw_code = Vec::new();
        raw_code.push(Opcode::Con as u8);
        raw_code.extend_from_slice(&0u16.to_le_bytes());
        raw_code.push(Opcode::Save as u8);
        raw_code.extend_from_slice(&0u16.to_le_bytes());
        raw_code.push(Opcode::LoadAddCon as u8);
        raw_code.extend_from_slice(&0u16.to_le_bytes());
        raw_code.extend_from_slice(&0u16.to_le_bytes());
        write_u32(&mut forged_payload, raw_code.len() as u32);
        forged_payload.extend_from_slice(&raw_code);
        write_u32(&mut forged_payload, 0); // captures
        write_u32(&mut forged_payload, 0); // spans
        write_u32(&mut forged_payload, 1); // 1 constant
        forged_payload.push(TAG_INT);
        forged_payload.extend_from_slice(&1i64.to_be_bytes());

        let mut frame = Vec::new();
        frame.extend_from_slice(&BYTECODE_MAGIC);
        frame.extend_from_slice(&BYTECODE_VERSION.to_be_bytes());
        frame.extend_from_slice(&0u32.to_be_bytes());
        frame.extend_from_slice(&(forged_payload.len() as u32).to_be_bytes());
        frame.extend_from_slice(&forged_payload);
        frame.extend_from_slice(&Sha256::digest_bytes(&frame));

        let err = decode_lambda(&frame)
            .expect_err("raw VM-internal superinstruction in .kkb must be rejected");
        assert!(
            err.message().contains("forbidden in portable .kkb core ISA"),
            "unexpected error: {}",
            err
        );
    }

    #[test]
    fn legacy_bytes_from_hex_strict_decodes_to_bytes_from_hex_and_round_trips() {
        let mut payload = Vec::new();
        write_u32(&mut payload, 0); // globals
        write_u32(&mut payload, 0); // sources
        write_u32(&mut payload, 0); // decls
        write_u16(&mut payload, 0); // arity
        write_u32(&mut payload, 3); // code len
        payload.push(Opcode::Con as u8);
        payload.extend_from_slice(&0u16.to_le_bytes());
        write_u32(&mut payload, 0); // captures
        write_u32(&mut payload, 0); // spans
        write_u32(&mut payload, 1); // 1 constant
        payload.push(TAG_BUILTIN);
        write_str(&mut payload, "bytes-from-hex-strict").unwrap();

        let mut frame = Vec::new();
        frame.extend_from_slice(&BYTECODE_MAGIC);
        frame.extend_from_slice(&BYTECODE_VERSION.to_be_bytes());
        frame.extend_from_slice(&0u32.to_be_bytes());
        frame.extend_from_slice(&(payload.len() as u32).to_be_bytes());
        frame.extend_from_slice(&payload);
        frame.extend_from_slice(&Sha256::digest_bytes(&frame));

        let decoded = decode_lambda(&frame)
            .expect("legacy .kkb v2 TAG_BUILTIN bytes-from-hex-strict must decode cleanly");
        assert_eq!(
            decoded.constants,
            alloc::vec![Data::Builtin(Builtin::BytesFromHex)]
        );

        let (untrusted_decoded, _) = decode_host_bytecode_untrusted(&frame)
            .expect("untrusted .kkb v2 decode must also accept legacy bytes-from-hex-strict");
        assert_eq!(
            untrusted_decoded.constants,
            alloc::vec![Data::Builtin(Builtin::BytesFromHex)]
        );

        // Canonical re-encoding writes `bytes-from-hex` and round-trips cleanly.
        let reencoded = encode_lambda(&decoded).expect("canonical re-encode must succeed");
        let round_tripped = decode_lambda(&reencoded).expect("canonical re-decode must succeed");
        assert_eq!(
            round_tripped.constants,
            alloc::vec![Data::Builtin(Builtin::BytesFromHex)]
        );
    }

    #[test]
    fn secret_bytes_refused_in_kkb_constant_pool() {
        let mut lam = Lambda::empty();
        lam.constants
            .push(Data::secret_bytes(b"never-write-to-disk".to_vec()));
        lam.code = alloc::vec![Opcode::Con as u8, 0, 0];
        let err = encode_lambda(&lam).expect_err(".kkb v2 must refuse Secret-Bytes constants");
        assert!(
            err.message().contains("Secret-Bytes"),
            "unexpected error: {}",
            err
        );
    }

    #[test]
    fn opaque_record_and_label_refused_in_kkb_constant_pool() {
        use crate::data::{OpaqueTag, RecordData};
        use alloc::sync::Arc;

        let sealed_rec = Data::Record(Arc::new(
            RecordData::from_pairs(alloc::vec![(
                String::from("pin"),
                Data::Integer(1234),
            )])
            .with_opaque(OpaqueTag::new("Token", 7)),
        ));
        let mut lam_rec = Lambda::empty();
        lam_rec.constants.push(sealed_rec);
        lam_rec.code = alloc::vec![Opcode::Con as u8, 0, 0];
        let rec_err = encode_lambda(&lam_rec).expect_err(".kkb v2 must refuse opaque Record");
        assert!(
            rec_err.message().contains("opaque"),
            "unexpected error: {}",
            rec_err
        );

        let sealed_lbl = Data::label_opaque(
            "Wrap",
            Data::string("secret"),
            OpaqueTag::new("SecretBox", 9),
        );
        let mut lam_lbl = Lambda::empty();
        lam_lbl.constants.push(Data::list(alloc::vec![sealed_lbl]));
        lam_lbl.code = alloc::vec![Opcode::Con as u8, 0, 0];
        let lbl_err = encode_lambda(&lam_lbl).expect_err(".kkb v2 must refuse opaque Label");
        assert!(
            lbl_err.message().contains("opaque"),
            "unexpected error: {}",
            lbl_err
        );
    }
}
