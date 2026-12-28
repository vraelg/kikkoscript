//! Zero-dependency, `#![no_std]`, `#![forbid(unsafe_code)]` strict RFC 8032
//! Ed25519 signature verification over GF(2^255 - 19) using extended twisted
//! Edwards coordinates `(X, Y, Z, T)`.
//!
//! Enforces strict canonical verification:
//! - exact lengths (`pub_key.len() == 32`, `sig.len() == 64`),
//! - canonical scalar `S < L`,
//! - canonical field coordinates `y < p = 2^255 - 19` and rejection of `-0`
//!   (`x == 0 && sign == 1`),
//! - rejection of small-order (torsion) public keys `A` and commitment points `R`,
//! - strict non-cofactored verification equation `[S]B == R + [k]A`.

use super::sha512::Sha512;

const MASK51: u64 = (1u64 << 51) - 1;

/// Group order `L = 2^252 + 27742317777372353535851937790883648493` in little-endian u64 limbs.
const L_WORDS: [u64; 4] = [
    0x5812_631a_5cf5_d3ed,
    0x14de_f9de_a2f7_9cd6,
    0x0000_0000_0000_0000,
    0x1000_0000_0000_0000,
];

/// Field element modulo `p = 2^255 - 19` in 5x51-bit radix-2^51 limbs.
#[derive(Clone, Copy, Debug)]
struct Fe([u64; 5]);

impl Fe {
    const ZERO: Fe = Fe([0, 0, 0, 0, 0]);
    const ONE: Fe = Fe([1, 0, 0, 0, 0]);

    /// Curve parameter `d = -121665 / 121666 mod p`.
    const D: Fe = Fe::from_u64_words_unchecked([
        0x75eb_4dca_1359_78a3,
        0x0070_0a4d_4141_d8ab,
        0x8cc7_4079_7779_e898,
        0x5203_6cee_2b6f_fe73,
    ]);

    /// `2 * d mod p` used by Hisil-Wong-Carter-Dawson unified extended addition.
    const TWO_D: Fe = Fe::from_u64_words_unchecked([
        0xebd6_9b94_26b2_f159,
        0x00e0_149a_8283_b156,
        0x198e_80f2_eef3_d130,
        0x2406_d9dc_56df_fce7,
    ]);

    /// `sqrt(-1) = 2^((p - 1) / 4) mod p`.
    const SQRT_M1: Fe = Fe::from_u64_words_unchecked([
        0xc4ee_1b27_4a0e_a0b0,
        0x2f43_1806_ad2f_e478,
        0x2b4d_0099_3dfb_d7a7,
        0x2b83_2480_4fc1_df0b,
    ]);

    /// Base point `B` affine `x` coordinate.
    const BX: Fe = Fe::from_u64_words_unchecked([
        0xc956_2d60_8f25_d51a,
        0x692c_c760_9525_a7b2,
        0xc0a4_e231_fdd6_dc5c,
        0x2169_36d3_cd6e_53fe,
    ]);

    /// Base point `B` affine `y = 4 / 5 mod p`.
    const BY: Fe = Fe::from_u64_words_unchecked([
        0x6666_6666_6666_6658,
        0x6666_6666_6666_6666,
        0x6666_6666_6666_6666,
        0x6666_6666_6666_6666,
    ]);

    const fn from_u64_words_unchecked(w: [u64; 4]) -> Fe {
        let l0 = w[0] & MASK51;
        let l1 = ((w[0] >> 51) | (w[1] << 13)) & MASK51;
        let l2 = ((w[1] >> 38) | (w[2] << 26)) & MASK51;
        let l3 = ((w[2] >> 25) | (w[3] << 39)) & MASK51;
        let l4 = (w[3] >> 12) & MASK51;
        Fe([l0, l1, l2, l3, l4])
    }

    /// Decodes a canonical 32-byte compressed point coordinate `(y, sign_bit)`,
    /// returning `None` if `y >= 2^255 - 19`.
    fn from_point_bytes_canonical(bytes: &[u8; 32]) -> Option<(Fe, u8)> {
        let sign = bytes[31] >> 7;
        let mut y_bytes = *bytes;
        y_bytes[31] &= 0x7f;

        // Reject any non-canonical `y >= p = 2^255 - 19` (`[0xed, 0xff, ..., 0xff, 0x7f]`).
        if y_bytes[31] == 0x7f
            && y_bytes[1..31].iter().all(|&b| b == 0xff)
            && y_bytes[0] >= 0xed
        {
            return None;
        }

        let w0 = u64::from_le_bytes([
            y_bytes[0], y_bytes[1], y_bytes[2], y_bytes[3], y_bytes[4], y_bytes[5], y_bytes[6],
            y_bytes[7],
        ]);
        let w1 = u64::from_le_bytes([
            y_bytes[8], y_bytes[9], y_bytes[10], y_bytes[11], y_bytes[12], y_bytes[13],
            y_bytes[14], y_bytes[15],
        ]);
        let w2 = u64::from_le_bytes([
            y_bytes[16], y_bytes[17], y_bytes[18], y_bytes[19], y_bytes[20], y_bytes[21],
            y_bytes[22], y_bytes[23],
        ]);
        let w3 = u64::from_le_bytes([
            y_bytes[24], y_bytes[25], y_bytes[26], y_bytes[27], y_bytes[28], y_bytes[29],
            y_bytes[30], y_bytes[31],
        ]);
        Some((Self::from_u64_words_unchecked([w0, w1, w2, w3]), sign))
    }

    #[inline]
    fn carry_reduce(mut l: [u64; 5]) -> Fe {
        let c0 = l[0] >> 51;
        l[0] &= MASK51;
        l[1] += c0;
        let c1 = l[1] >> 51;
        l[1] &= MASK51;
        l[2] += c1;
        let c2 = l[2] >> 51;
        l[2] &= MASK51;
        l[3] += c2;
        let c3 = l[3] >> 51;
        l[3] &= MASK51;
        l[4] += c3;
        let c4 = l[4] >> 51;
        l[4] &= MASK51;
        l[0] += c4 * 19;
        let c0b = l[0] >> 51;
        l[0] &= MASK51;
        l[1] += c0b;
        Fe(l)
    }

    /// Fully reduces `self` into the canonical range `0..p` and encodes as 32
    /// little-endian bytes.
    fn to_bytes(self) -> [u8; 32] {
        let mut l = Self::carry_reduce(self.0).0;
        let c1 = l[1] >> 51;
        l[1] &= MASK51;
        l[2] += c1;
        let c2 = l[2] >> 51;
        l[2] &= MASK51;
        l[3] += c2;
        let c3 = l[3] >> 51;
        l[3] &= MASK51;
        l[4] += c3;
        let c4 = l[4] >> 51;
        l[4] &= MASK51;
        l[0] += c4 * 19;
        let c0 = l[0] >> 51;
        l[0] &= MASK51;
        l[1] += c0;

        // Constant-time canonical subtraction of `p` when `l >= p`.
        let mut q = (l[0] + 19) >> 51;
        q = (l[1] + q) >> 51;
        q = (l[2] + q) >> 51;
        q = (l[3] + q) >> 51;
        q = (l[4] + q) >> 51;

        l[0] += 19 * q;
        let c0 = l[0] >> 51;
        l[0] &= MASK51;
        l[1] += c0;
        let c1 = l[1] >> 51;
        l[1] &= MASK51;
        l[2] += c1;
        let c2 = l[2] >> 51;
        l[2] &= MASK51;
        l[3] += c2;
        let c3 = l[3] >> 51;
        l[3] &= MASK51;
        l[4] += c3;
        l[4] &= MASK51;

        let w0 = l[0] | (l[1] << 51);
        let w1 = (l[1] >> 13) | (l[2] << 38);
        let w2 = (l[2] >> 26) | (l[3] << 25);
        let w3 = (l[3] >> 39) | (l[4] << 12);

        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&w0.to_le_bytes());
        out[8..16].copy_from_slice(&w1.to_le_bytes());
        out[16..24].copy_from_slice(&w2.to_le_bytes());
        out[24..32].copy_from_slice(&w3.to_le_bytes());
        out
    }

    #[inline]
    fn add(self, rhs: Fe) -> Fe {
        Self::carry_reduce([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline]
    fn sub(self, rhs: Fe) -> Fe {
        // Add `4 * p` before subtracting to avoid underflow on unreduced limbs.
        const P4_0: u64 = 4 * ((1u64 << 51) - 19);
        const P4_N: u64 = 4 * ((1u64 << 51) - 1);
        Self::carry_reduce([
            self.0[0] + P4_0 - rhs.0[0],
            self.0[1] + P4_N - rhs.0[1],
            self.0[2] + P4_N - rhs.0[2],
            self.0[3] + P4_N - rhs.0[3],
            self.0[4] + P4_N - rhs.0[4],
        ])
    }

    #[inline]
    fn neg(self) -> Fe {
        Fe::ZERO.sub(self)
    }

    #[inline]
    fn mul(self, rhs: Fe) -> Fe {
        let a = [
            self.0[0] as u128,
            self.0[1] as u128,
            self.0[2] as u128,
            self.0[3] as u128,
            self.0[4] as u128,
        ];
        let b = [
            rhs.0[0] as u128,
            rhs.0[1] as u128,
            rhs.0[2] as u128,
            rhs.0[3] as u128,
            rhs.0[4] as u128,
        ];
        let b1_19 = b[1] * 19;
        let b2_19 = b[2] * 19;
        let b3_19 = b[3] * 19;
        let b4_19 = b[4] * 19;

        let mut t0 = a[0] * b[0] + a[1] * b4_19 + a[2] * b3_19 + a[3] * b2_19 + a[4] * b1_19;
        let mut t1 = a[0] * b[1] + a[1] * b[0] + a[2] * b4_19 + a[3] * b3_19 + a[4] * b2_19;
        let mut t2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0] + a[3] * b4_19 + a[4] * b3_19;
        let mut t3 = a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0] + a[4] * b4_19;
        let mut t4 = a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0];

        let mask = MASK51 as u128;
        t1 += t0 >> 51;
        t0 &= mask;
        t2 += t1 >> 51;
        t1 &= mask;
        t3 += t2 >> 51;
        t2 &= mask;
        t4 += t3 >> 51;
        t3 &= mask;
        t0 += (t4 >> 51) * 19;
        t4 &= mask;
        t1 += t0 >> 51;
        t0 &= mask;

        Fe([t0 as u64, t1 as u64, t2 as u64, t3 as u64, t4 as u64])
    }

    #[inline]
    fn square(self) -> Fe {
        self.mul(self)
    }

    #[inline]
    fn square_n(mut self, n: usize) -> Fe {
        for _ in 0..n {
            self = self.square();
        }
        self
    }

    /// Computes `self^((p - 5) / 8) = self^(2^252 - 3)`.
    fn pow22523(self) -> Fe {
        let t0 = self.square(); // 2
        let t1 = t0.square_n(2); // 8
        let t2 = self.mul(t1); // 9
        let t3 = t0.mul(t2); // 11
        let t4 = t3.square(); // 22
        let t5 = t2.mul(t4); // 31 = 2^5 - 1
        let t6 = t5.square_n(5); // 2^10 - 2^5
        let t7 = t6.mul(t5); // 2^10 - 1
        let t8 = t7.square_n(10); // 2^20 - 2^10
        let t9 = t8.mul(t7); // 2^20 - 1
        let t10 = t9.square_n(20); // 2^40 - 2^20
        let t11 = t10.mul(t9); // 2^40 - 1
        let t12 = t11.square_n(10); // 2^50 - 2^10
        let t13 = t12.mul(t7); // 2^50 - 1
        let t14 = t13.square_n(50); // 2^100 - 2^50
        let t15 = t14.mul(t13); // 2^100 - 1
        let t16 = t15.square_n(100); // 2^200 - 2^100
        let t17 = t16.mul(t15); // 2^200 - 1
        let t18 = t17.square_n(50); // 2^250 - 2^50
        let t19 = t18.mul(t13); // 2^250 - 1
        let t20 = t19.square_n(2); // 2^252 - 4
        t20.mul(self) // 2^252 - 3
    }

    fn eq_canonical(self, other: Fe) -> bool {
        self.to_bytes() == other.to_bytes()
    }
}

/// Extended twisted Edwards point `(X, Y, Z, T)` on `-x^2 + y^2 = 1 + d*x^2*y^2`.
#[derive(Clone, Copy)]
struct ExtPoint {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

impl ExtPoint {
    const IDENTITY: ExtPoint = ExtPoint {
        x: Fe::ZERO,
        y: Fe::ONE,
        z: Fe::ONE,
        t: Fe::ZERO,
    };

    fn basepoint() -> ExtPoint {
        ExtPoint {
            x: Fe::BX,
            y: Fe::BY,
            z: Fe::ONE,
            t: Fe::BX.mul(Fe::BY),
        }
    }

    #[inline]
    fn neg(self) -> ExtPoint {
        ExtPoint {
            x: self.x.neg(),
            y: self.y,
            z: self.z,
            t: self.t.neg(),
        }
    }

    /// Decompresses a 32-byte Ed25519 point per RFC 8032 §5.1.3 with strict
    /// canonical `y < p` and `-0` rejection.
    fn from_bytes_canonical(bytes: &[u8; 32]) -> Option<ExtPoint> {
        let (y, sign) = Fe::from_point_bytes_canonical(bytes)?;
        let y2 = y.square();
        let u = y2.sub(Fe::ONE);
        let v = Fe::D.mul(y2).add(Fe::ONE);

        // Candidate root: `x = u * v^3 * (u * v^7)^((p - 5) / 8)`.
        let v2 = v.square();
        let v3 = v2.mul(v);
        let v6 = v3.square();
        let v7 = v6.mul(v);
        let uv3 = u.mul(v3);
        let uv7 = u.mul(v7);
        let mut x = uv3.mul(uv7.pow22523());

        let vx2 = v.mul(x.square());
        if !vx2.eq_canonical(u) {
            if vx2.eq_canonical(u.neg()) {
                x = x.mul(Fe::SQRT_M1);
            } else {
                return None;
            }
        }

        let x_bytes = x.to_bytes();
        let is_zero = x_bytes.iter().all(|&b| b == 0);
        if is_zero && sign == 1 {
            // RFC 8032 §5.1.3: reject non-canonical negative zero.
            return None;
        }
        if (x_bytes[0] & 1) != sign {
            x = x.neg();
        }
        Some(ExtPoint {
            x,
            y,
            z: Fe::ONE,
            t: x.mul(y),
        })
    }

    /// Complete unified extended twisted Edwards addition (`a = -1`).
    fn add(self, other: ExtPoint) -> ExtPoint {
        let a = self.y.sub(self.x).mul(other.y.sub(other.x));
        let b = self.y.add(self.x).mul(other.y.add(other.x));
        let c = self.t.mul(Fe::TWO_D).mul(other.t);
        let d = self.z.mul(other.z);
        let d = d.add(d);
        let e = b.sub(a);
        let f = d.sub(c);
        let g = d.add(c);
        let h = b.add(a);
        ExtPoint {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    /// Extended twisted Edwards point doubling (`a = -1`).
    fn double(self) -> ExtPoint {
        let a = self.x.square();
        let b = self.y.square();
        let z2 = self.z.square();
        let c = z2.add(z2);
        let d = a.neg();
        let xy = self.x.add(self.y);
        let e = xy.square().sub(a).sub(b);
        let g = d.add(b);
        let f = g.sub(c);
        let h = d.sub(b);
        ExtPoint {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    /// Projective equality check (`X1 * Z2 == X2 * Z1` and `Y1 * Z2 == Y2 * Z1`).
    fn eq_point(self, other: ExtPoint) -> bool {
        self.x.mul(other.z).eq_canonical(other.x.mul(self.z))
            && self.y.mul(other.z).eq_canonical(other.y.mul(self.z))
    }

    /// Returns `true` if `self` is a small-order (torsion) point (`[8]self == 0`).
    fn is_small_order(self) -> bool {
        let p8 = self.double().double().double();
        p8.eq_point(ExtPoint::IDENTITY)
    }

    /// Computes `[s]p + [k]q` via Strauss-Shamir simultaneous double-scalar
    /// multiplication.
    fn double_scalar_mul(s: &[u64; 4], p: ExtPoint, k: &[u64; 4], q: ExtPoint) -> ExtPoint {
        let pq = p.add(q);
        let mut acc = ExtPoint::IDENTITY;
        for word_idx in (0..4).rev() {
            let sw = s[word_idx];
            let kw = k[word_idx];
            for bit_idx in (0..64).rev() {
                acc = acc.double();
                let sb = ((sw >> bit_idx) & 1) != 0;
                let kb = ((kw >> bit_idx) & 1) != 0;
                match (sb, kb) {
                    (false, false) => {}
                    (true, false) => acc = acc.add(p),
                    (false, true) => acc = acc.add(q),
                    (true, true) => acc = acc.add(pq),
                }
            }
        }
        acc
    }
}

/// Returns `true` iff 256-bit little-endian unsigned integer `a < b`.
#[inline]
fn u256_lt(a: &[u64; 4], b: &[u64; 4]) -> bool {
    for i in (0..4).rev() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

/// Computes `a - b` assuming `a >= b` (256-bit little-endian unsigned).
#[inline]
fn u256_sub(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    let mut out = [0u64; 4];
    let mut borrow = 0u64;
    for i in 0..4 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = u64::from(b1 || b2);
    }
    out
}

/// Loads a 32-byte little-endian unsigned integer into `[u64; 4]`.
#[inline]
fn load_u256_le(bytes: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]),
        u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]),
        u64::from_le_bytes([
            bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
        ]),
        u64::from_le_bytes([
            bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
        ]),
    ]
}

/// Reduces a 512-bit little-endian integer modulo the Ed25519 group order `L`.
/// Since `2 * L < 2^254 < 2^256`, shifting `rem` left by 1 never overflows `[u64; 4]`.
fn reduce_u512_mod_l(h: &[u8; 64]) -> [u64; 4] {
    let mut rem = [0u64; 4];
    for &byte in h.iter().rev() {
        for bit_idx in (0..8).rev() {
            let bit = u64::from((byte >> bit_idx) & 1);
            let c0 = rem[0] >> 63;
            let c1 = rem[1] >> 63;
            let c2 = rem[2] >> 63;
            rem[0] = (rem[0] << 1) | bit;
            rem[1] = (rem[1] << 1) | c0;
            rem[2] = (rem[2] << 1) | c1;
            rem[3] = (rem[3] << 1) | c2;
            if !u256_lt(&rem, &L_WORDS) {
                rem = u256_sub(&rem, &L_WORDS);
            }
        }
    }
    rem
}

/// Verifies an RFC 8032 Ed25519 signature over `msg` using `pub_key` and `sig`.
///
/// Returns `false` cleanly on wrong key/signature lengths, non-canonical
/// scalar `S >= L`, non-canonical point coordinates `y >= p` or `-0`,
/// small-order public key or `R` commitment points, or signature mismatch.
pub fn ed25519_verify(pub_key: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    let Ok(pk_arr): Result<&[u8; 32], _> = pub_key.try_into() else {
        return false;
    };
    let Ok(sig_arr): Result<&[u8; 64], _> = sig.try_into() else {
        return false;
    };

    let mut r_bytes = [0u8; 32];
    let mut s_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&sig_arr[0..32]);
    s_bytes.copy_from_slice(&sig_arr[32..64]);

    // 1. Canonical scalar check `S < L`.
    let s = load_u256_le(&s_bytes);
    if !u256_lt(&s, &L_WORDS) {
        return false;
    }

    // 2. Canonical point decompression and small-order rejection for `A` and `R`.
    let Some(a_point) = ExtPoint::from_bytes_canonical(pk_arr) else {
        return false;
    };
    if a_point.is_small_order() {
        return false;
    }
    let Some(r_point) = ExtPoint::from_bytes_canonical(&r_bytes) else {
        return false;
    };
    if r_point.is_small_order() {
        return false;
    }

    // 3. Challenge scalar `k = SHA512(R || A || msg) mod L`.
    let mut hasher = Sha512::new();
    hasher.update(&r_bytes);
    hasher.update(pk_arr);
    hasher.update(msg);
    let h_digest = hasher.finalize_bytes();
    let k = reduce_u512_mod_l(&h_digest);

    // 4. Strict verification `[S]B - [k]A == R`.
    let lhs = ExtPoint::double_scalar_mul(&s, ExtPoint::basepoint(), &k, a_point.neg());
    lhs.eq_point(r_point)
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::*;

    fn decode_hex(s: &str) -> Vec<u8> {
        assert_eq!(s.len() % 2, 0);
        let bytes = s.as_bytes();
        let nibble = |b: u8| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex byte"),
        };
        let mut out = Vec::with_capacity(s.len() / 2);
        let mut i = 0;
        while i < bytes.len() {
            out.push((nibble(bytes[i]) << 4) | nibble(bytes[i + 1]));
            i += 2;
        }
        out
    }

    #[test]
    fn field_and_curve_constants_are_mathematically_consistent() {
        // Check `121666 * d + 121665 == 0 mod p` and `TWO_D == d + d`.
        let c121665 = Fe([121_665, 0, 0, 0, 0]);
        let c121666 = Fe([121_666, 0, 0, 0, 0]);
        assert!(c121666.mul(Fe::D).add(c121665).eq_canonical(Fe::ZERO));
        assert!(Fe::D.add(Fe::D).eq_canonical(Fe::TWO_D));

        // Check `SQRT_M1^2 == -1 mod p`.
        assert!(Fe::SQRT_M1.square().eq_canonical(Fe::ONE.neg()));

        // Check basepoint `B` lies on `-x^2 + y^2 = 1 + d*x^2*y^2` and `[L]B == 0`.
        let x2 = Fe::BX.square();
        let y2 = Fe::BY.square();
        let lhs = y2.sub(x2);
        let rhs = Fe::ONE.add(Fe::D.mul(x2).mul(y2));
        assert!(lhs.eq_canonical(rhs));
        let lb = ExtPoint::double_scalar_mul(&L_WORDS, ExtPoint::basepoint(), &[0; 4], ExtPoint::IDENTITY);
        assert!(lb.eq_point(ExtPoint::IDENTITY));
    }

    #[test]
    fn rfc_8032_section_7_1_test_vectors_and_strict_rejections() {
        // Test Vector 1 (empty message)
        let pk1 = decode_hex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
        let sig1 = decode_hex("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b");
        assert!(ed25519_verify(&pk1, b"", &sig1));

        // Test Vector 2 (1-byte message 0x72)
        let pk2 = decode_hex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c");
        let sig2 = decode_hex("92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00");
        assert!(ed25519_verify(&pk2, &[0x72], &sig2));

        // Test Vector 3 (2-byte message 0xaf82)
        let pk3 = decode_hex("fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025");
        let sig3 = decode_hex("6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a");
        assert!(ed25519_verify(&pk3, &[0xaf, 0x82], &sig3));

        // Negative: flipped bit in message, signature, and public key.
        assert!(!ed25519_verify(&pk2, &[0x73], &sig2));
        let mut bad_sig = sig1.clone();
        bad_sig[0] ^= 0x01;
        assert!(!ed25519_verify(&pk1, b"", &bad_sig));
        let mut bad_sig_s = sig1.clone();
        bad_sig_s[63] ^= 0x01;
        assert!(!ed25519_verify(&pk1, b"", &bad_sig_s));
        let mut bad_pk = pk1.clone();
        bad_pk[0] ^= 0x01;
        assert!(!ed25519_verify(&bad_pk, b"", &sig1));

        // Negative: wrong lengths.
        assert!(!ed25519_verify(&pk1[..31], b"", &sig1));
        assert!(!ed25519_verify(&pk1, b"", &sig1[..63]));

        // Negative: non-canonical S == L (and S > L) must be rejected.
        let mut s_eq_l = sig1.clone();
        let l_bytes: [u8; 32] = [
            0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58,
            0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10,
        ];
        s_eq_l[32..64].copy_from_slice(&l_bytes);
        assert!(!ed25519_verify(&pk1, b"", &s_eq_l));

        // Malleated S' = S + L (same residue mod L, but S' >= L) must be rejected.
        let s1_words = load_u256_le(&sig1[32..64].try_into().unwrap());
        let mut s_plus_l = [0u64; 4];
        let mut carry = 0u64;
        for i in 0..4 {
            let (sum1, c1) = s1_words[i].overflowing_add(L_WORDS[i]);
            let (sum2, c2) = sum1.overflowing_add(carry);
            s_plus_l[i] = sum2;
            carry = u64::from(c1 || c2);
        }
        let mut malleated = sig1.clone();
        for i in 0..4 {
            malleated[32 + i * 8..32 + (i + 1) * 8].copy_from_slice(&s_plus_l[i].to_le_bytes());
        }
        assert!(!ed25519_verify(&pk1, b"", &malleated));

        // Negative: non-canonical y == p (`[0xed, 0xff, ..., 0xff, 0x7f]`) and `-0` (`y = 1, sign = 1`).
        let mut non_canon_y = [0xffu8; 32];
        non_canon_y[0] = 0xed;
        non_canon_y[31] = 0x7f;
        assert!(ExtPoint::from_bytes_canonical(&non_canon_y).is_none());
        assert!(!ed25519_verify(&non_canon_y, b"", &sig1));

        let mut neg_zero_pt = [0u8; 32];
        neg_zero_pt[0] = 1;
        neg_zero_pt[31] = 0x80; // y = 1 => x = 0, sign = 1 (forbidden -0)
        assert!(ExtPoint::from_bytes_canonical(&neg_zero_pt).is_none());

        // Negative: small-order public key (identity `(0, 1)` and order-2 `(0, -1)`).
        let mut id_pt = [0u8; 32];
        id_pt[0] = 1; // (0, 1), order 1
        assert!(ExtPoint::from_bytes_canonical(&id_pt).unwrap().is_small_order());
        let mut forged_zero_sig = [0u8; 64];
        forged_zero_sig[0] = 1; // R = (0, 1), S = 0 satisfies [0]B == (0,1) + [k](0,1) without torsion check
        assert!(!ed25519_verify(&id_pt, b"anything", &forged_zero_sig));

        let order2_pt = Fe::ONE.neg().to_bytes(); // (0, -1), order 2
        assert!(ExtPoint::from_bytes_canonical(&order2_pt).unwrap().is_small_order());
        assert!(!ed25519_verify(&order2_pt, b"anything", &forged_zero_sig));

        // Order-8 torsion point `c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a`
        let order8_pt = decode_hex("c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a");
        let order8_arr: [u8; 32] = order8_pt.as_slice().try_into().unwrap();
        assert!(ExtPoint::from_bytes_canonical(&order8_arr).unwrap().is_small_order());
        assert!(!ed25519_verify(&order8_pt, b"msg", &sig1));

        // Small-order R with legitimate public key must also be rejected.
        let mut small_r_sig = sig1.clone();
        small_r_sig[0..32].copy_from_slice(&order8_pt);
        assert!(!ed25519_verify(&pk1, b"", &small_r_sig));
    }
}
