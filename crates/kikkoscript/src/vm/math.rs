//! Floating-point math helpers supporting both `std` (hardware `libm`) and
//! pure-`core`, zero-dependency `#![no_std]` builds (`#![forbid(unsafe_code)]`).

#[cfg(any(not(feature = "std"), test))]
mod pure_core {
    #[inline]
    pub fn floor(x: f64) -> f64 {
        if !x.is_finite() || x.abs() >= 4503599627370496.0 {
            return x;
        }
        let i = x as i64 as f64;
        if x < i {
            i - 1.0
        } else {
            i
        }
    }

    #[inline]
    pub fn ceil(x: f64) -> f64 {
        -floor(-x)
    }

    #[inline]
    pub fn round(x: f64) -> f64 {
        if !x.is_finite() || x.abs() >= 4503599627370496.0 {
            return x;
        }
        if x >= 0.0 {
            let t = floor(x);
            if x - t >= 0.5 {
                t + 1.0
            } else {
                t
            }
        } else {
            let t = ceil(x);
            if t - x >= 0.5 {
                t - 1.0
            } else {
                t
            }
        }
    }

    pub fn sqrt(x: f64) -> f64 {
        if x < 0.0 || x.is_nan() {
            return f64::NAN;
        }
        if x == 0.0 || x.is_infinite() {
            return x;
        }
        // Normalize subnormals before exponent halving so the initial seed is accurate.
        let mut x_work = x;
        let mut scale = 1.0;
        if (x_work.to_bits() >> 52) == 0 {
            x_work *= f64::from_bits((1023 + 54u64) << 52);
            scale = f64::from_bits((1023 - 27u64) << 52);
        }
        let bits = x_work.to_bits();
        let guess_bits = (bits >> 1) + (0x3ff0_0000_0000_0000 >> 1);
        let mut g = f64::from_bits(guess_bits);
        for _ in 0..8 {
            g = 0.5 * (g + x_work / g);
        }
        g * scale
    }

    fn scale_pow2(mut x: f64, mut k: i32) -> f64 {
        while k > 512 {
            x *= f64::from_bits((1023 + 512u64) << 52);
            k -= 512;
        }
        while k < -512 {
            x *= f64::from_bits((1023 - 512u64) << 52);
            k += 512;
        }
        let factor = f64::from_bits(((1023 + k) as u64) << 52);
        x * factor
    }

    pub fn exp(x: f64) -> f64 {
        if x.is_nan() {
            return f64::NAN;
        }
        if x > 709.782_712_893_384 {
            return f64::INFINITY;
        }
        if x < -745.133_219_101_941_2 {
            return 0.0;
        }
        const LN2: f64 = core::f64::consts::LN_2;
        let k = round(x / LN2) as i32;
        let r = x - (k as f64) * LN2;
        let mut sum = 1.0;
        let mut term = 1.0;
        for n in 1..=20 {
            term *= r / (n as f64);
            sum += term;
        }
        scale_pow2(sum, k)
    }

    pub fn ln(x: f64) -> f64 {
        if x.is_nan() || x < 0.0 {
            return f64::NAN;
        }
        if x == 0.0 {
            return f64::NEG_INFINITY;
        }
        if x.is_infinite() {
            return f64::INFINITY;
        }
        // Normalize subnormals before extracting the IEEE-754 exponent.
        let mut x_work = x;
        let mut exp_bias = 0i32;
        if (x_work.to_bits() >> 52) == 0 {
            x_work *= f64::from_bits((1023 + 54u64) << 52);
            exp_bias = -54;
        }
        let bits = x_work.to_bits();
        let mut k = ((bits >> 52) & 0x7ff) as i32 - 1023 + exp_bias;
        let mut m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | (1023u64 << 52));
        if m > core::f64::consts::SQRT_2 {
            m *= 0.5;
            k += 1;
        }
        let y = (m - 1.0) / (m + 1.0);
        let y2 = y * y;
        let mut term = y;
        let mut sum = 0.0;
        for n in 0..16 {
            sum += term / ((2 * n + 1) as f64);
            term *= y2;
        }
        2.0 * sum + (k as f64) * core::f64::consts::LN_2
    }

    /// Pure-`core` power function matching IEEE-754 / C99 special values
    /// (`pow(1.0, NaN) == 1.0`, `pow(x, 0.0) == 1.0`, `pow(-1.0, ±inf) == 1.0`,
    /// infinite bases & exponents, and exact parity for negative bases up to
    /// and above `2^53`).
    pub fn powf(base: f64, exponent: f64) -> f64 {
        if exponent == 0.0 || base == 1.0 {
            return 1.0;
        }
        if base.is_nan() || exponent.is_nan() {
            return f64::NAN;
        }
        let is_odd_int = |e: f64| -> bool {
            e.abs() < 9_007_199_254_740_992.0 && e == floor(e) && ((e as i64) & 1 != 0)
        };
        if exponent.is_infinite() {
            let abs_b = base.abs();
            if abs_b == 1.0 {
                return 1.0;
            }
            return if (abs_b > 1.0) == exponent.is_sign_positive() {
                f64::INFINITY
            } else {
                0.0
            };
        }
        if base.is_infinite() {
            let neg_res = base.is_sign_negative() && is_odd_int(exponent);
            return if exponent > 0.0 {
                if neg_res {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                }
            } else if neg_res {
                -0.0
            } else {
                0.0
            };
        }
        if base == 0.0 {
            let neg_zero = base.is_sign_negative() && is_odd_int(exponent);
            return if exponent > 0.0 {
                if neg_zero { -0.0 } else { 0.0 }
            } else if neg_zero {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            };
        }
        if base < 0.0 {
            // Every IEEE-754 f64 with |e| >= 2^53 is an even integer.
            if exponent.abs() >= 9_007_199_254_740_992.0 {
                return exp(exponent * ln(-base));
            }
            let floored = floor(exponent);
            if exponent == floored {
                let mag = exp(exponent * ln(-base));
                return if ((floored as i64) & 1) != 0 { -mag } else { mag };
            }
            return f64::NAN;
        }
        exp(exponent * ln(base))
    }

    /// 1,280 fractional bits of `2 / pi` (big-endian `u64` limbs) for exact
    /// Payne-Hanek trigonometric range reduction across the entire finite
    /// IEEE-754 `f64` exponent range (`2^-1074` .. `2^+1023`).
    const TWO_OVER_PI_WORDS: [u64; 20] = [
        0xa2f9836e4e441529, 0xfc2757d1f534ddc0,
        0xdb6295993c439041, 0xfe5163abdebbc561,
        0xb7246e3a424dd2e0, 0x06492eea09d1921c,
        0xfe1deb1cb129a73e, 0xe88235f52ebb4484,
        0xe99c7026b45f7e41, 0x3991d639835339f4,
        0x9c845f8bbdf9283b, 0x1ff897ffde05980f,
        0xef2f118b5a0a6d1f, 0x6d367ecf27cb09b7,
        0x4f463f669e5fea2d, 0x7527bac7ebe5f17b,
        0x3d0739f78a5292ea, 0x6bfb5fb11f8d5d08,
        0x56033046fc7b6bab, 0xf0cfbc209af4361d,
    ];

    /// Reduces `ax = |x| >= pi/4` via multi-word Payne-Hanek multiplication by
    /// `2 / pi`, returning `(quadrant_mod_4, reduced_radians)` with
    /// `reduced_radians in [-pi/4, pi/4]`.
    fn payne_hanek_reduce(ax: f64) -> (u8, f64) {
        let bits = ax.to_bits();
        let raw_exp = ((bits >> 52) & 0x7ff) as i32;
        let mant = (bits & 0x000f_ffff_ffff_ffff) | (1u64 << 52);
        let exp2 = raw_exp - 1023 - 52;

        // First 64-bit limb of `2/pi` whose contribution can affect bits below 2^2.
        let w0 = if exp2 >= 3 {
            ((exp2 - 3) / 64) as usize
        } else {
            0
        };

        // Multiply 53-bit `mant` by 4 consecutive 64-bit limbs into a 320-bit
        // big-endian accumulator `limbs[0..5]` (MSB at index 0).
        let mut limbs = [0u64; 5];
        let mut carry = 0u128;
        for k in (0..4).rev() {
            let word = TWO_OVER_PI_WORDS.get(w0 + k).copied().unwrap_or(0);
            let prod = (mant as u128) * (word as u128) + carry;
            limbs[k + 1] = prod as u64;
            carry = prod >> 64;
        }
        limbs[0] = carry as u64;

        // Weight of LSB (`limbs[4]`) is `2^(exp2 - 64*(w0 + 4))`.
        // Scale so integer quadrant occupies bits `64..66` and fraction occupies
        // bits `0..64` (i.e. shift left by `sh = exp2 - 64*(w0 + 3)`).
        let sh = exp2 - 64 * (w0 as i32 + 3);
        let (q_word, frac_u64) = if sh >= 0 {
            let s = sh as u32;
            let word_shift = (s / 64) as usize;
            let bit_shift = s % 64;
            let get_limb = |idx: usize| -> u64 {
                let src = idx + word_shift;
                let hi = limbs.get(src).copied().unwrap_or(0);
                if bit_shift == 0 {
                    hi
                } else {
                    let lo = limbs.get(src + 1).copied().unwrap_or(0);
                    (hi << bit_shift) | (lo >> (64 - bit_shift))
                }
            };
            (get_limb(3), get_limb(4))
        } else {
            let s = (-sh) as u32;
            let word_shift = (s / 64) as usize;
            let bit_shift = s % 64;
            let get_limb = |idx: usize| -> u64 {
                if idx < word_shift {
                    return 0;
                }
                let src = idx - word_shift;
                let lo = limbs.get(src).copied().unwrap_or(0);
                if bit_shift == 0 {
                    lo
                } else {
                    let hi = if src > 0 { limbs[src - 1] } else { 0 };
                    (lo >> bit_shift) | (hi << (64 - bit_shift))
                }
            };
            (get_limb(3), get_limb(4))
        };

        let mut q = (q_word & 3) as u8;
        // Split signed fraction in [-0.5, 0.5) with full 64-bit precision.
        let signed_frac = if (frac_u64 >> 63) != 0 {
            q = (q + 1) & 3;
            -((frac_u64.wrapping_neg()) as f64)
        } else {
            frac_u64 as f64
        };
        let r = signed_frac * (core::f64::consts::FRAC_PI_2 / 18_446_744_073_709_551_616.0);
        (q, r)
    }

    #[inline]
    fn kernel_sin(r: f64) -> f64 {
        let r2 = r * r;
        let mut term = r;
        let mut sum = r;
        for n in 1..=10 {
            term *= -r2 / (((2 * n) * (2 * n + 1)) as f64);
            sum += term;
        }
        sum
    }

    #[inline]
    fn kernel_cos(r: f64) -> f64 {
        let r2 = r * r;
        let mut term = 1.0;
        let mut sum = 1.0;
        for n in 1..=10 {
            term *= -r2 / (((2 * n - 1) * (2 * n)) as f64);
            sum += term;
        }
        sum
    }

    /// Simultaneous sine and cosine using Payne-Hanek range reduction for
    /// `|x| >= pi/4`, preserving full double precision even for `|x| = 1e20`
    /// or `1e300`.
    fn sin_cos(x: f64) -> (f64, f64) {
        if !x.is_finite() {
            return (f64::NAN, f64::NAN);
        }
        let ax = x.abs();
        if ax < core::f64::consts::FRAC_PI_4 {
            return (kernel_sin(x), kernel_cos(x));
        }
        let (q, r) = payne_hanek_reduce(ax);
        let sr = kernel_sin(r);
        let cr = kernel_cos(r);
        let (mut s, c) = match q {
            0 => (sr, cr),
            1 => (cr, -sr),
            2 => (-sr, -cr),
            _ => (-cr, sr),
        };
        if x.is_sign_negative() {
            s = -s;
        }
        (s, c)
    }

    /// Pure-`core` sine with full Payne-Hanek range reduction.
    pub fn sin(x: f64) -> f64 {
        sin_cos(x).0
    }

    /// Pure-`core` cosine with full Payne-Hanek range reduction.
    pub fn cos(x: f64) -> f64 {
        sin_cos(x).1
    }

    /// Pure-`core` tangent with full Payne-Hanek range reduction.
    pub fn tan(x: f64) -> f64 {
        let (s, c) = sin_cos(x);
        s / c
    }
}

#[cfg(feature = "std")]
#[inline]
pub fn floor(x: f64) -> f64 {
    x.floor()
}
#[cfg(not(feature = "std"))]
pub use pure_core::floor;

#[cfg(feature = "std")]
#[inline]
pub fn ceil(x: f64) -> f64 {
    x.ceil()
}
#[cfg(not(feature = "std"))]
pub use pure_core::ceil;

#[cfg(feature = "std")]
#[inline]
pub fn round(x: f64) -> f64 {
    x.round()
}
#[cfg(not(feature = "std"))]
pub use pure_core::round;

#[cfg(feature = "std")]
#[inline]
pub fn sqrt(x: f64) -> f64 {
    x.sqrt()
}
#[cfg(not(feature = "std"))]
pub use pure_core::sqrt;

#[cfg(feature = "std")]
#[inline]
pub fn exp(x: f64) -> f64 {
    x.exp()
}
#[cfg(not(feature = "std"))]
pub use pure_core::exp;

#[cfg(feature = "std")]
#[inline]
pub fn ln(x: f64) -> f64 {
    x.ln()
}
#[cfg(not(feature = "std"))]
pub use pure_core::ln;

#[cfg(feature = "std")]
#[inline]
pub fn powf(base: f64, exponent: f64) -> f64 {
    base.powf(exponent)
}
#[cfg(not(feature = "std"))]
pub use pure_core::powf;

#[cfg(feature = "std")]
#[inline]
pub fn sin(x: f64) -> f64 {
    x.sin()
}
#[cfg(not(feature = "std"))]
pub use pure_core::sin;

#[cfg(feature = "std")]
#[inline]
pub fn cos(x: f64) -> f64 {
    x.cos()
}
#[cfg(not(feature = "std"))]
pub use pure_core::cos;

#[cfg(feature = "std")]
#[inline]
pub fn tan(x: f64) -> f64 {
    x.tan()
}
#[cfg(not(feature = "std"))]
pub use pure_core::tan;

/// `#![no_std]`-safe IEEE-754 Euclidean remainder (`l mod r`) for non-zero `r`.
///
/// For finite `l` and finite non-zero `r`, returns a value in `[+0.0, |r|)`.
/// Preserves IEEE-754 NaN/Inf propagation (`NaN` for NaN operands or infinite
/// dividend; `l` for non-negative finite `l` and infinite `r`; `+Inf` for
/// negative finite `l` and infinite `r`).
#[inline]
pub fn rem_euclid(l: f64, r: f64) -> f64 {
    if !l.is_finite() || !r.is_finite() {
        return if r.is_infinite() && l.is_finite() {
            if l < 0.0 {
                f64::INFINITY
            } else if l == 0.0 {
                0.0
            } else {
                l
            }
        } else {
            f64::NAN
        };
    }
    let abs_r = f64::from_bits(r.to_bits() & 0x7fff_ffff_ffff_ffff);
    let rem = l % abs_r;
    if rem < 0.0 {
        let adjusted = rem + abs_r;
        if adjusted >= abs_r {
            0.0
        } else {
            adjusted
        }
    } else if rem == 0.0 {
        0.0
    } else {
        rem
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::pure_core;

    fn assert_close(actual: f64, expected: f64, tol: f64, label: &str) {
        let diff = (actual - expected).abs();
        let scale = expected.abs().max(1.0);
        assert!(
            diff <= tol * scale,
            "{label}: actual={actual:?} expected={expected:?} diff={diff:?}"
        );
    }

    #[test]
    fn no_std_math_matches_std_across_domains() {
        for x in [-10.7, -1.5, -0.5, -0.49999999999999994, 0.0, 0.49999999999999994, 0.5, 2.3, 42.9] {
            assert_eq!(pure_core::floor(x), x.floor(), "floor({x})");
            assert_eq!(pure_core::ceil(x), x.ceil(), "ceil({x})");
            assert_eq!(pure_core::round(x), x.round(), "round({x})");
        }

        for x in [0.0, 1e-310, 1e-12, 0.25, 2.0, 9.0, 1e12] {
            assert_close(pure_core::sqrt(x), x.sqrt(), 1e-13, "sqrt");
        }
        for x in [-20.0, -1.5, 0.0, 0.7, 10.0, 50.0] {
            assert_close(pure_core::exp(x), x.exp(), 1e-13, "exp");
        }
        for x in [1e-310, 1e-9, 0.5, 1.0, core::f64::consts::E, 1e12] {
            assert_close(pure_core::ln(x), x.ln(), 1e-13, "ln");
        }
        for (b, e) in [(2.0, 10.0), (9.0, 0.5), (-2.0, 3.0), (-2.0, 4.0), (5.0, 0.0)] {
            assert_close(pure_core::powf(b, e), b.powf(e), 1e-12, "powf");
        }
        // IEEE-754 powf special cases (including infinite bases and exponents)
        assert_eq!(pure_core::powf(1.0, f64::NAN), 1.0);
        assert_eq!(pure_core::powf(f64::NAN, 0.0), 1.0);
        assert_eq!(pure_core::powf(-1.0, f64::INFINITY), 1.0);
        assert_eq!(pure_core::powf(-1.0, f64::NEG_INFINITY), 1.0);
        assert_eq!(pure_core::powf(2.0, f64::INFINITY), f64::INFINITY);
        assert_eq!(pure_core::powf(2.0, f64::NEG_INFINITY), 0.0);
        assert_eq!(pure_core::powf(0.5, f64::NEG_INFINITY), f64::INFINITY);
        assert_eq!(pure_core::powf(f64::NEG_INFINITY, 0.5), f64::INFINITY);
        assert_eq!(pure_core::powf(f64::NEG_INFINITY, -0.5), 0.0);
        assert!(pure_core::powf(f64::NEG_INFINITY, -0.5).is_sign_positive());
        assert_eq!(pure_core::powf(f64::NEG_INFINITY, 3.0), f64::NEG_INFINITY);
        assert_eq!(pure_core::powf(f64::NEG_INFINITY, -3.0), -0.0);
        assert!(pure_core::powf(f64::NEG_INFINITY, -3.0).is_sign_negative());
        assert_eq!(pure_core::powf(f64::INFINITY, 0.5), f64::INFINITY);
        assert_eq!(pure_core::powf(f64::INFINITY, -2.0), 0.0);
        assert_eq!(pure_core::powf(-2.0, 9007199254740992.0), f64::INFINITY);
        assert!(pure_core::powf(-2.0, 0.5).is_nan());
        for x in [
            -1e20,
            -10.0,
            -1.5,
            -0.25,
            0.0,
            0.5,
            1.0,
            core::f64::consts::PI,
            25.0,
            1e7,
            1e20,
            1e100,
            1e300,
        ] {
            assert_close(pure_core::sin(x), x.sin(), 1e-14, "sin");
            assert_close(pure_core::cos(x), x.cos(), 1e-14, "cos");
            assert_close(pure_core::tan(x), x.tan(), 1e-12, "tan");
        }
    }
}
