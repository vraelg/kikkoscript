//! Zero-dependency, `#![no_std]`, `#![forbid(unsafe_code)]` FIPS 180-4 SHA-256,
//! RFC 2104 HMAC-SHA256, and constant-time equality primitives shared by
//! KikkoScript core VM builtins (`sha256-bytes`, `sha256-hex`, `hmac-sha256`,
//! `bytes-ct-eq`), jailed file hashing, and the Umibudo package lockfile hasher.

use alloc::string::String;

/// Incremental FIPS 180-4 SHA-256 hasher.
#[derive(Debug, Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    /// Creates a fresh SHA-256 hasher initialized with the FIPS 180-4 IV.
    pub fn new() -> Self {
        Sha256 {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    /// Feeds raw bytes into the digest state.
    pub fn update(&mut self, data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        let mut offset = 0usize;
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            offset += take;
            if self.buf_len == 64 {
                let mut block = self.buf;
                self.compress(&block);
                zeroize_slice(&mut block);
                self.buf_len = 0;
            }
        }
        while offset + 64 <= data.len() {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[offset..offset + 64]);
            self.compress(&block);
            zeroize_slice(&mut block);
            offset += 64;
        }
        if offset < data.len() {
            let rem = data.len() - offset;
            self.buf[..rem].copy_from_slice(&data[offset..]);
            self.buf_len = rem;
        }
    }

    /// Finalizes the digest and returns the 32 raw big-endian digest bytes.
    pub fn finalize_bytes(mut self) -> [u8; 32] {
        self.finalize_in_place()
    }

    /// Finalizes the digest, returns the 32 raw big-endian digest bytes, and
    /// zeroizes `self.buf`, `self.state`, `self.buf_len`, and `self.total_len`
    /// with `core::hint::black_box` before returning.
    pub fn finalize_bytes_zeroizing(mut self) -> [u8; 32] {
        let out = self.finalize_in_place();
        zeroize_slice(&mut self.buf);
        for word in self.state.iter_mut() {
            *word = 0;
        }
        core::hint::black_box(&mut self.state);
        self.buf_len = 0;
        self.total_len = 0;
        core::hint::black_box(&mut self);
        out
    }

    fn finalize_in_place(&mut self) -> [u8; 32] {
        let bit_len = self.total_len.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            self.buf[self.buf_len..64].fill(0);
            let mut block = self.buf;
            self.compress(&block);
            zeroize_slice(&mut block);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let mut block = self.buf;
        self.compress(&block);
        zeroize_slice(&mut block);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    /// Finalizes the digest and returns a 64-character lowercase hexadecimal string.
    pub fn finalize_hex(self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let bytes = self.finalize_bytes();
        let mut out = String::with_capacity(64);
        for b in bytes {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        out
    }

    /// Convenience one-shot helper returning the 32 raw SHA-256 bytes of `data`.
    pub fn digest_bytes(data: &[u8]) -> [u8; 32] {
        let mut h = Self::new();
        h.update(data);
        h.finalize_bytes()
    }

    /// Convenience one-shot helper returning the lowercase hex SHA-256 digest of `data`.
    pub fn digest_hex(data: &[u8]) -> String {
        let mut h = Self::new();
        h.update(data);
        h.finalize_hex()
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
        self.state[5] = self.state[5].wrapping_add(f);
        self.state[6] = self.state[6].wrapping_add(g);
        self.state[7] = self.state[7].wrapping_add(h);

        w.fill(0);
        core::hint::black_box(&mut w);
        a = 0;
        b = 0;
        c = 0;
        d = 0;
        e = 0;
        f = 0;
        g = 0;
        h = 0;
        core::hint::black_box((a, b, c, d, e, f, g, h));
    }
}

#[inline]
fn zeroize_slice(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        *b = 0;
    }
    core::hint::black_box(buf);
}

/// Computes RFC 2104 HMAC-SHA256 over a sequence of message slices `parts`
/// using `key` without concatenating the message in memory.
pub fn hmac_sha256_slices(key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut key_block = [0u8; 64];
    if key.len() > 64 {
        let mut key_hasher = Sha256::new();
        key_hasher.update(key);
        let mut hashed = key_hasher.finalize_bytes_zeroizing();
        key_block[..32].copy_from_slice(&hashed);
        zeroize_slice(&mut hashed);
    } else {
        key_block[..key.len()].copy_from_slice(key);
    }

    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= key_block[i];
        opad[i] ^= key_block[i];
    }

    let mut inner = Sha256::new();
    inner.update(&ipad);
    for part in parts {
        inner.update(part);
    }
    let mut inner_digest = inner.finalize_bytes_zeroizing();

    let mut outer = Sha256::new();
    outer.update(&opad);
    outer.update(&inner_digest);
    let mac = outer.finalize_bytes_zeroizing();

    zeroize_slice(&mut key_block);
    zeroize_slice(&mut ipad);
    zeroize_slice(&mut opad);
    zeroize_slice(&mut inner_digest);
    mac
}

/// Computes RFC 2104 HMAC-SHA256 over `data` using `key`.
pub fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    hmac_sha256_slices(key, &[data])
}

/// Constant-time equality comparison over two byte slices.
///
/// Returns `false` when lengths differ; otherwise accumulates bitwise XOR
/// differences across every byte without early exit.
pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff = core::hint::black_box(diff | (x ^ y));
    }
    core::hint::black_box(diff) == 0
}

#[cfg(test)]
mod tests {
    use alloc::{string::String, vec};

    use super::*;

    fn to_hex(bytes: &[u8]) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        out
    }

    #[test]
    fn fips_180_4_test_vectors() {
        assert_eq!(
            Sha256::digest_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            Sha256::digest_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            Sha256::digest_hex(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            ),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // Multi-chunk streaming produces identical digest to one-shot.
        let mut st = Sha256::new();
        st.update(b"ab");
        st.update(b"c");
        assert_eq!(st.finalize_bytes(), Sha256::digest_bytes(b"abc"));
        // Zeroizing finalization produces identical digests across empty, short, and >56-byte inputs.
        for sample in [
            &b""[..],
            &b"abc"[..],
            &b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"[..],
            &[0x42u8; 64][..],
        ] {
            let mut h = Sha256::new();
            h.update(sample);
            assert_eq!(h.finalize_bytes_zeroizing(), Sha256::digest_bytes(sample));
        }
        // Raw binary (non-UTF-8) digest round-trips cleanly.
        let raw = Sha256::digest_bytes(&[0xff, 0x00, 0xfe, 0x01]);
        assert_eq!(raw.len(), 32);
    }

    #[test]
    fn rfc_4231_hmac_sha256_test_vectors() {
        // Test Case 1
        assert_eq!(
            to_hex(&hmac_sha256(&[0x0bu8; 20], b"Hi There")),
            "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
        );
        // Test Case 2
        assert_eq!(
            to_hex(&hmac_sha256(b"Jefe", b"what do ya want for nothing?")),
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
        );
        // Test Case 3
        assert_eq!(
            to_hex(&hmac_sha256(&[0xaau8; 20], &[0xddu8; 50])),
            "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"
        );
        // Test Case 4
        let tc4_key: [u8; 25] = [
            0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e,
            0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19,
        ];
        assert_eq!(
            to_hex(&hmac_sha256(&tc4_key, &[0xcdu8; 50])),
            "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
        );
        // Test Case 6: key larger than 64-byte block size
        assert_eq!(
            to_hex(&hmac_sha256(
                &[0xaau8; 131],
                b"Test Using Larger Than Block-Size Key - Hash Key First"
            )),
            "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
        );
        // Test Case 7: key larger than 64-byte block size with multi-block data
        assert_eq!(
            to_hex(&hmac_sha256(
                &[0xaau8; 131],
                b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm."
            )),
            "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"
        );
        // Boundary: exact 64-byte key vs 65-byte key (zero-padded vs hashed)
        let k64 = vec![0x42u8; 64];
        let mut k65 = vec![0x42u8; 64];
        k65.push(0x00);
        assert_ne!(hmac_sha256(&k64, b"msg"), hmac_sha256(&k65, b"msg"));

        // Multi-slice HMAC matches one-shot HMAC for both short and >64-byte keys.
        assert_eq!(
            hmac_sha256_slices(b"Jefe", &[b"what do ", b"", b"ya want ", b"for nothing?"]),
            hmac_sha256(b"Jefe", b"what do ya want for nothing?")
        );
        assert_eq!(
            hmac_sha256_slices(
                &[0xaau8; 131],
                &[
                    b"Test Using Larger Than Block-Size Key - ",
                    b"Hash Key First",
                ]
            ),
            hmac_sha256(
                &[0xaau8; 131],
                b"Test Using Larger Than Block-Size Key - Hash Key First"
            )
        );
    }

    #[test]
    fn ct_eq_edge_cases() {
        assert!(ct_eq(b"", b""));
        assert!(ct_eq(b"kikkoscript", b"kikkoscript"));
        assert!(!ct_eq(b"", b"a"));
        assert!(!ct_eq(b"a", b""));
        assert!(!ct_eq(b"abc", b"abcd"));
        // Single-bit differences at start, middle, and end.
        assert!(!ct_eq(&[0x00, 0x55, 0xaa, 0xff], &[0x01, 0x55, 0xaa, 0xff]));
        assert!(!ct_eq(&[0x00, 0x55, 0xaa, 0xff], &[0x00, 0x55, 0xab, 0xff]));
        assert!(!ct_eq(&[0x00, 0x55, 0xaa, 0xff], &[0x00, 0x55, 0xaa, 0xfe]));
        assert!(ct_eq(&[0x00, 0x55, 0xaa, 0xff], &[0x00, 0x55, 0xaa, 0xff]));
    }
}
