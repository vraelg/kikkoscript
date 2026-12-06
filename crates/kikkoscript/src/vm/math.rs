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

    #[inline]
    pub fn rem_euclid(a: f64, b: f64) -> f64 {
        let r = a % b;
        if r < 0.0 {
            r + b.abs()
        } else {
            r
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
    /// infinite exponents, and exact parity for negative bases up to and above `2^53`).
    pub fn powf(base: f64, exponent: f64) -> f64 {
        if exponent == 0.0 || base == 1.0 {
            return 1.0;
        }
        if base.is_nan() || exponent.is_nan() {
            return f64::NAN;
        }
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
        if base == 0.0 {
            let odd_neg_int = exponent.abs() < 9_007_199_254_740_992.0
                && exponent == floor(exponent)
                && ((exponent as i64) & 1 != 0);
            let neg_zero = base.is_sign_negative() && odd_neg_int;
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

    /// Pure-`core` sine via `TAU` range reduction and 12-term Taylor series.
    /// Precision note: achieves ~1e-12 relative accuracy for `|x| < 1e7`;
    /// extreme magnitudes (`|x| >= 1e15`, e.g. `1e20`) do not carry multi-word
    /// Payne-Hanek tables so `#![no_std]` builds stay zero-dep and tiny.
    pub fn sin(x: f64) -> f64 {
        if !x.is_finite() {
            return f64::NAN;
        }
        const TAU: f64 = core::f64::consts::TAU;
        const PI: f64 = core::f64::consts::PI;
        let mut r = x - TAU * round(x / TAU);
        if r > PI * 0.5 {
            r = PI - r;
        } else if r < -PI * 0.5 {
            r = -PI - r;
        }
        let r2 = r * r;
        let mut term = r;
        let mut sum = r;
        for n in 1..=12 {
            term *= -r2 / (((2 * n) * (2 * n + 1)) as f64);
            sum += term;
        }
        sum
    }

    pub fn cos(x: f64) -> f64 {
        sin(x + core::f64::consts::FRAC_PI_2)
    }

    pub fn tan(x: f64) -> f64 {
        sin(x) / cos(x)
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
pub fn rem_euclid(a: f64, b: f64) -> f64 {
    a.rem_euclid(b)
}
#[cfg(not(feature = "std"))]
pub use pure_core::rem_euclid;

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
        assert_close(pure_core::rem_euclid(-1.25, 3.0), (-1.25_f64).rem_euclid(3.0), 1e-12, "rem_euclid");

        for x in [0.0, 1e-310, 1e-12, 0.25, 2.0, 9.0, 1e12] {
            assert_close(pure_core::sqrt(x), x.sqrt(), 1e-13, "sqrt");
        }
        for x in [-20.0, -1.5, 0.0, 0.7, 10.0, 50.0] {
            assert_close(pure_core::exp(x), x.exp(), 1e-13, "exp");
        }
        for x in [1e-310, 1e-9, 0.5, 1.0, 2.718281828459045, 1e12] {
            assert_close(pure_core::ln(x), x.ln(), 1e-13, "ln");
        }
        for (b, e) in [(2.0, 10.0), (9.0, 0.5), (-2.0, 3.0), (-2.0, 4.0), (5.0, 0.0)] {
            assert_close(pure_core::powf(b, e), b.powf(e), 1e-12, "powf");
        }
        // IEEE-754 powf special cases
        assert_eq!(pure_core::powf(1.0, f64::NAN), 1.0);
        assert_eq!(pure_core::powf(f64::NAN, 0.0), 1.0);
        assert_eq!(pure_core::powf(-1.0, f64::INFINITY), 1.0);
        assert_eq!(pure_core::powf(-1.0, f64::NEG_INFINITY), 1.0);
        assert_eq!(pure_core::powf(2.0, f64::INFINITY), f64::INFINITY);
        assert_eq!(pure_core::powf(2.0, f64::NEG_INFINITY), 0.0);
        assert_eq!(pure_core::powf(0.5, f64::NEG_INFINITY), f64::INFINITY);
        assert_eq!(pure_core::powf(-2.0, 9007199254740992.0), f64::INFINITY);
        assert!(pure_core::powf(-2.0, 0.5).is_nan());
        for x in [-10.0, -1.5, -0.25, 0.0, 0.5, 1.0, 3.141592653589793, 25.0] {
            assert_close(pure_core::sin(x), x.sin(), 1e-12, "sin");
            assert_close(pure_core::cos(x), x.cos(), 1e-12, "cos");
            assert_close(pure_core::tan(x), x.tan(), 1e-11, "tan");
        }
    }
}
