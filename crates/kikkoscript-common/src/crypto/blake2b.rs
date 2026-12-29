//! Zero-dependency, `#![no_std]`, `#![forbid(unsafe_code)]` RFC 7693 BLAKE2b
//! implementation supporting configurable digest lengths (`1..=64` bytes) and
//! optional secret keys (`0..=64` bytes) with zeroize-on-finalize and
//! zeroize-on-drop state cleanup.

#[cfg(test)]
use alloc::string::String;
use alloc::vec::Vec;

#[cfg(test)]
use super::encode_hex_lower;
use super::{zeroize_bytes, zeroize_u64s};

/// RFC 7693 BLAKE2b IV (same fractional square-root constants as SHA-512).
const BLAKE2B_IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

/// RFC 7693 message word schedule permutation table (12 rounds index `r % 10`).
const SIGMA: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

/// Streaming RFC 7693 BLAKE2b hasher.
#[derive(Clone)]
pub struct Blake2b {
    h: [u64; 8],
    buf: [u8; 128],
    buf_len: usize,
    total_len: u128,
    out_len: usize,
}

impl core::fmt::Debug for Blake2b {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Blake2b")
            .field("out_len", &self.out_len)
            .finish_non_exhaustive()
    }
}

impl Drop for Blake2b {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.buf);
        zeroize_u64s(&mut self.h);
        self.buf_len = 0;
        self.total_len = 0;
    }
}

#[inline(always)]
fn mix_g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(63);
}

impl Blake2b {
    /// Creates a BLAKE2b hasher with configurable digest length `out_len`
    /// (`1..=64`) and optional `key` (`0..=64` bytes). Returns `None` if either
    /// parameter is outside its RFC 7693 bounds.
    pub fn new(out_len: usize, key: &[u8]) -> Option<Self> {
        if !(1..=64).contains(&out_len) || key.len() > 64 {
            return None;
        }
        let mut h = BLAKE2B_IV;
        // Parameter block word 0: digest_len | (key_len << 8) | (fanout=1 << 16) | (depth=1 << 24)
        h[0] ^= 0x0101_0000u64 ^ ((key.len() as u64) << 8) ^ (out_len as u64);

        let mut buf = [0u8; 128];
        let buf_len = if !key.is_empty() {
            buf[..key.len()].copy_from_slice(key);
            128
        } else {
            0
        };
        Some(Blake2b {
            h,
            buf,
            buf_len,
            total_len: 0,
            out_len,
        })
    }

    /// Creates a standard unkeyed 64-byte BLAKE2b-512 hasher.
    #[cfg(test)]
    pub fn new_512() -> Self {
        Self::new(64, &[]).expect("valid 64-byte unkeyed BLAKE2b")
    }

    /// Feeds raw bytes into the BLAKE2b state.
    pub fn update(&mut self, data: &[u8]) {
        if data.is_empty() {
            return;
        }
        let mut offset = 0usize;
        // Compress buffered block only when additional bytes remain so the
        // very last block is always finalized with the `last` flag set.
        if self.buf_len == 128 {
            self.total_len = self.total_len.wrapping_add(128);
            Self::compress_block(&mut self.h, self.total_len, &self.buf, false);
            self.buf_len = 0;
        }
        if self.buf_len > 0 {
            let take = (128 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            offset += take;
            if self.buf_len == 128 && offset < data.len() {
                self.total_len = self.total_len.wrapping_add(128);
                Self::compress_block(&mut self.h, self.total_len, &self.buf, false);
                self.buf_len = 0;
            }
        }
        while offset + 128 < data.len() {
            let block: &[u8; 128] = data[offset..offset + 128]
                .try_into()
                .expect("128-byte BLAKE2b block");
            self.total_len = self.total_len.wrapping_add(128);
            Self::compress_block(&mut self.h, self.total_len, block, false);
            offset += 128;
        }
        if offset < data.len() {
            let rem = data.len() - offset;
            self.buf[..rem].copy_from_slice(&data[offset..]);
            self.buf_len = rem;
        }
    }

    /// Finalizes the digest, zeroizes internal state, and returns `out_len`
    /// digest bytes.
    pub fn finalize_vec(mut self) -> Vec<u8> {
        let mut full = self.finalize_64_inner();
        let out = full[..self.out_len].to_vec();
        zeroize_bytes(&mut full);
        out
    }

    /// Finalizes a 64-byte BLAKE2b digest into a fixed array, zeroizing
    /// internal state.
    #[cfg(test)]
    pub fn finalize_64(mut self) -> [u8; 64] {
        self.finalize_64_inner()
    }

    fn finalize_64_inner(&mut self) -> [u8; 64] {
        self.total_len = self.total_len.wrapping_add(self.buf_len as u128);
        self.buf[self.buf_len..128].fill(0);
        Self::compress_block(&mut self.h, self.total_len, &self.buf, true);

        let mut out = [0u8; 64];
        for (i, word) in self.h.iter().enumerate() {
            out[i * 8..i * 8 + 8].copy_from_slice(&word.to_le_bytes());
        }
        zeroize_bytes(&mut self.buf);
        zeroize_u64s(&mut self.h);
        self.buf_len = 0;
        self.total_len = 0;
        out
    }

    fn compress_block(h: &mut [u64; 8], total_len: u128, block: &[u8; 128], last: bool) {
        let mut m = [0u64; 16];
        for i in 0..16 {
            m[i] = u64::from_le_bytes([
                block[i * 8],
                block[i * 8 + 1],
                block[i * 8 + 2],
                block[i * 8 + 3],
                block[i * 8 + 4],
                block[i * 8 + 5],
                block[i * 8 + 6],
                block[i * 8 + 7],
            ]);
        }

        let mut v = [0u64; 16];
        v[0..8].copy_from_slice(h);
        v[8..16].copy_from_slice(&BLAKE2B_IV);
        v[12] ^= total_len as u64;
        v[13] ^= (total_len >> 64) as u64;
        if last {
            v[14] = !v[14];
        }

        for r in 0..12 {
            let s = &SIGMA[r % 10];
            mix_g(&mut v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
            mix_g(&mut v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
            mix_g(&mut v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
            mix_g(&mut v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
            mix_g(&mut v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
            mix_g(&mut v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
            mix_g(&mut v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
            mix_g(&mut v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
        }

        for i in 0..8 {
            h[i] ^= v[i] ^ v[i + 8];
        }

        zeroize_u64s(&mut m);
        zeroize_u64s(&mut v);
    }
}

/// Computes the 64-byte unkeyed RFC 7693 BLAKE2b-512 digest of `data`.
#[cfg(test)]
pub fn blake2b_bytes(data: &[u8]) -> [u8; 64] {
    let mut h = Blake2b::new_512();
    h.update(data);
    h.finalize_64()
}

/// Computes the 128-character lowercase hex unkeyed BLAKE2b-512 digest of `data`.
#[cfg(test)]
pub fn blake2b_hex(data: &[u8]) -> String {
    encode_hex_lower(&blake2b_bytes(data))
}

/// Computes an RFC 7693 BLAKE2b digest or keyed MAC with `out_len` (`1..=64`)
/// and optional `key` (`0..=64` bytes). Returns `None` on invalid parameters.
pub fn blake2b_keyed(out_len: usize, key: &[u8], data: &[u8]) -> Option<Vec<u8>> {
    let mut h = Blake2b::new(out_len, key)?;
    h.update(data);
    Some(h.finalize_vec())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rfc_7693_blake2b_test_vectors() {
        // RFC 7693 Appendix A ("abc", 64 bytes unkeyed)
        assert_eq!(
            blake2b_hex(b"abc"),
            "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"
        );
        // Empty input (64 bytes unkeyed)
        assert_eq!(
            blake2b_hex(b""),
            "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce"
        );
        // 32-byte unkeyed ("abc")
        assert_eq!(
            encode_hex_lower(&blake2b_keyed(32, b"", b"abc").unwrap()),
            "bddd813c634239723171ef3fee98579b94964e3bb1cb3e427262c8c068d52319"
        );
        // Keyed MAC (64-byte key 0x00..=0x3f) over empty message and "abc"
        let mut k64 = [0u8; 64];
        for (i, b) in k64.iter_mut().enumerate() {
            *b = i as u8;
        }
        assert_eq!(
            encode_hex_lower(&blake2b_keyed(64, &k64, b"").unwrap()),
            "10ebb67700b1868efb4417987acf4690ae9d972fb7a590c2f02871799aaa4786b5e996e8f0f4eb981fc214b005f42d2ff4233499391653df7aefcbc13fc51568"
        );
        assert_eq!(
            encode_hex_lower(&blake2b_keyed(32, &k64, b"abc").unwrap()),
            "dff38c978666dff5631db35ca15535520d134f5c8060ea569c6a178ad393719f"
        );
        // Exact 128-byte and 129-byte block boundaries + multi-chunk streaming.
        let b128 = [0x42u8; 128];
        let b129 = [0x42u8; 129];
        assert_eq!(
            blake2b_hex(&b128),
            "9b91e71aed427a2e26d6106193247bd76042c214a7c0c6a0f5f529faece94289a341ec719d55f3d25310e8c9507f4697af54b0daa9235a795a3b0d63cc769e2f"
        );
        assert_eq!(
            blake2b_hex(&b129),
            "f0b50050c72a8c0b34668ae7f996beb0aa26dc20bc2676d35d8361fc5e7b51ab45348c64e6439842da5aa25aa8a5675e4764a09cfc7cfc7d3a7f426111b5eaa6"
        );
        let mut st = Blake2b::new_512();
        st.update(&b129[..64]);
        st.update(&b129[64..128]);
        st.update(&b129[128..]);
        assert_eq!(st.finalize_64(), blake2b_bytes(&b129));

        // Parameter validation
        assert!(blake2b_keyed(0, b"", b"abc").is_none());
        assert!(blake2b_keyed(65, b"", b"abc").is_none());
        assert!(blake2b_keyed(32, &[0u8; 65], b"abc").is_none());
    }
}
