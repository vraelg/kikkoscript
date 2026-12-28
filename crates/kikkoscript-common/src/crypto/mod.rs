//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero-dependency
//! cryptographic primitives shared across KikkoScript VM builtins and `std.crypto`.
//!
//! Includes:
//! - FIPS 180-4 SHA-512 and RFC 2104 HMAC-SHA512 (`sha512`)
//! - RFC 7693 BLAKE2b with configurable output length and optional key (`blake2b`)
//! - Official BLAKE3 streaming hash, keyed MAC, and key derivation (`blake3`)
//! - Strict RFC 8032 Ed25519 signature verification (`ed25519`)

use alloc::string::String;
use core::sync::atomic::{compiler_fence, Ordering};

pub mod blake2b;
pub mod blake3;
pub mod ed25519;
pub mod sha512;

pub use blake2b::{blake2b_bytes, blake2b_hex, blake2b_keyed, Blake2b};
pub use blake3::{
    blake3_bytes, blake3_derive_key, blake3_hex, blake3_keyed, Blake3,
};
pub use ed25519::ed25519_verify;
pub use sha512::{hmac_sha512, sha512_bytes, sha512_hex, Sha512};

/// Overwrites every byte in `buf` with `0` behind `black_box` and a `SeqCst`
/// compiler fence to resist dead-store elimination.
#[inline]
pub(crate) fn zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        *b = 0;
    }
    core::hint::black_box(buf);
    compiler_fence(Ordering::SeqCst);
}

/// Overwrites every `u32` word in `words` with `0` behind `black_box` and a
/// `SeqCst` compiler fence.
#[inline]
pub(crate) fn zeroize_u32s(words: &mut [u32]) {
    for w in words.iter_mut() {
        *w = 0;
    }
    core::hint::black_box(words);
    compiler_fence(Ordering::SeqCst);
}

/// Overwrites every `u64` word in `words` with `0` behind `black_box` and a
/// `SeqCst` compiler fence.
#[inline]
pub(crate) fn zeroize_u64s(words: &mut [u64]) {
    for w in words.iter_mut() {
        *w = 0;
    }
    core::hint::black_box(words);
    compiler_fence(Ordering::SeqCst);
}

/// Encodes `bytes` as lowercase hexadecimal ASCII.
pub(crate) fn encode_hex_lower(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}
