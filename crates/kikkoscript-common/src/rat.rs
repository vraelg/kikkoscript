//! Zero-dependency, `#![no_std]` exact rational numbers (`i128 / u128`,
//! normalized by GCD with strictly positive denominator).

use core::cmp::Ordering;
use core::fmt::{self, Display, Formatter};

/// Exact rational number `num / den` maintained in lowest terms with `den > 0`
/// and `gcd(|num|, den) == 1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rat {
    num: i128,
    den: u128,
}

#[inline]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[inline]
fn signed_from_mag(mag: u128, negative: bool) -> Option<i128> {
    if mag == 0 {
        return Some(0);
    }
    if negative {
        if mag == (i128::MAX as u128) + 1 {
            Some(i128::MIN)
        } else {
            Some(-(i128::try_from(mag).ok()?))
        }
    } else {
        i128::try_from(mag).ok()
    }
}

/// Exact widening multiplication of two `u128` values into `(high, low)` 256-bit
/// product so [`Rat::cmp`] never overflows for any representable `i128 / u128`.
#[inline]
fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a as u64 as u128;
    let a_hi = a >> 64;
    let b_lo = b as u64 as u128;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid1 = (p0 >> 64) + (p1 as u64 as u128) + (p2 as u64 as u128);
    let low = (p0 & 0xffff_ffff_ffff_ffff) | (mid1 << 64);
    let high = p3 + (p1 >> 64) + (p2 >> 64) + (mid1 >> 64);
    (high, low)
}

impl Rat {
    /// Constructs a normalized rational `num / den`.
    /// Returns `Err` if `den == 0` or if negating `i128::MIN` would overflow.
    pub fn new(num: i128, den: i128) -> Result<Self, &'static str> {
        if den == 0 {
            return Err("Division by zero in Rat");
        }
        if num == 0 {
            return Ok(Rat { num: 0, den: 1 });
        }
        let negative = (num < 0) ^ (den < 0);
        Self::from_signed_mag(num.unsigned_abs(), negative, den.unsigned_abs())
            .ok_or("Arithmetic overflow constructing Rat")
    }

    fn from_signed_mag(num_mag: u128, negative: bool, den: u128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num_mag == 0 {
            return Some(Rat { num: 0, den: 1 });
        }
        let g = gcd_u128(num_mag, den);
        let red_den = den / g;
        let red_num_mag = num_mag / g;
        let red_num = signed_from_mag(red_num_mag, negative)?;
        Some(Rat {
            num: red_num,
            den: red_den,
        })
    }

    /// Constructs a normalized rational from raw `(num: i128, den: u128)`.
    /// Returns `Err` if `den == 0`.
    pub fn from_raw_parts(num: i128, den: u128) -> Result<Self, &'static str> {
        if den == 0 {
            return Err("Division by zero in Rat");
        }
        if num == 0 {
            return Ok(Rat { num: 0, den: 1 });
        }
        let mag = num.unsigned_abs();
        let g = gcd_u128(mag, den);
        let red_mag = mag / g;
        let red_den = den / g;
        let red_num = signed_from_mag(red_mag, num < 0).ok_or("Rat numerator overflow")?;
        Ok(Rat {
            num: red_num,
            den: red_den,
        })
    }

    /// Creates an exact rational from a 64-bit integer.
    #[inline]
    pub const fn from_int(n: i64) -> Self {
        Rat {
            num: n as i128,
            den: 1,
        }
    }

    /// Parses a decimal string such as `"0.1"`, `"19.99"`, `"-3.25"`, or `"42"`
    /// into an exact reduced [`Rat`] with zero floating-point rounding error.
    pub fn from_decimal_str(raw: &str) -> Result<Self, &'static str> {
        let s = raw.trim();
        let (negative, digits) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = s.strip_prefix('+') {
            (false, rest)
        } else {
            (false, s)
        };
        let (int_part, frac_part) = match digits.split_once('.') {
            Some((a, b)) => (a, b),
            None => (digits, ""),
        };
        if int_part.is_empty() && frac_part.is_empty() {
            return Err("Empty decimal literal");
        }
        let mut num_mag: u128 = 0;
        let mut den: u128 = 1;
        for b in int_part.bytes() {
            if !b.is_ascii_digit() {
                return Err("Invalid digit in decimal literal");
            }
            num_mag = num_mag
                .checked_mul(10)
                .and_then(|v| v.checked_add((b - b'0') as u128))
                .ok_or("Decimal literal exceeds 128-bit Rat precision")?;
        }
        let frac_trimmed = frac_part.trim_end_matches('0');
        for b in frac_trimmed.bytes() {
            if !b.is_ascii_digit() {
                return Err("Invalid digit in fractional part of decimal literal");
            }
            num_mag = num_mag
                .checked_mul(10)
                .and_then(|v| v.checked_add((b - b'0') as u128))
                .ok_or("Decimal literal exceeds 128-bit Rat precision")?;
            den = den
                .checked_mul(10)
                .ok_or("Decimal denominator exceeds 128-bit Rat precision")?;
        }
        Self::from_signed_mag(num_mag, negative, den)
            .ok_or("Arithmetic overflow constructing Rat from decimal literal")
    }

    /// Parses an exact rational string in either decimal/integer form
    /// (`"0.1"`, `"19.99"`, `"-3.25"`, `"42"`) or fraction form
    /// (`"1/3"`, `"-7/4"`, `"6/-8"`) with zero floating-point rounding error.
    pub fn parse_str(raw: &str) -> Result<Self, &'static str> {
        let s = raw.trim();
        if s.is_empty() {
            return Err("Empty rational literal");
        }
        if let Some((num_s, den_s)) = s.split_once('/') {
            if num_s.is_empty() || den_s.is_empty() {
                return Err("Invalid rational fraction literal");
            }
            let num: i128 = num_s.parse().map_err(|_| "Invalid rational numerator")?;
            if den_s.starts_with('-') {
                let den: i128 = den_s.parse().map_err(|_| "Invalid rational denominator")?;
                Self::new(num, den)
            } else {
                let den: u128 = den_s.parse().map_err(|_| "Invalid rational denominator")?;
                Self::from_raw_parts(num, den)
            }
        } else {
            Self::from_decimal_str(s)
        }
    }

    /// Numerator in lowest terms (carries the sign).
    #[inline]
    pub const fn num(self) -> i128 {
        self.num
    }

    /// Strictly positive denominator in lowest terms.
    #[inline]
    pub const fn den(self) -> u128 {
        self.den
    }

    /// Converts to nearest `f64` approximation.
    #[inline]
    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }

    /// Checked unary negation.
    pub fn checked_neg(self) -> Option<Self> {
        Some(Rat {
            num: self.num.checked_neg()?,
            den: self.den,
        })
    }

    /// Checked absolute value.
    pub fn checked_abs(self) -> Option<Self> {
        if self.num < 0 {
            self.checked_neg()
        } else {
            Some(self)
        }
    }

    /// Exact addition using unsigned magnitude arithmetic and `gcd(den_a, den_b)`
    /// so denominators up to `u128::MAX` (including `2^127`) do not overflow
    /// prematurely.
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.num == 0 {
            return Some(rhs);
        }
        if rhs.num == 0 {
            return Some(self);
        }
        let g = gcd_u128(self.den, rhs.den);
        let a_scale = rhs.den / g;
        let b_scale = self.den / g;
        let lhs_mag = self.num.unsigned_abs().checked_mul(a_scale)?;
        let rhs_mag = rhs.num.unsigned_abs().checked_mul(b_scale)?;
        let lhs_neg = self.num < 0;
        let rhs_neg = rhs.num < 0;
        let (sum_mag, sum_neg) = if lhs_neg == rhs_neg {
            (lhs_mag.checked_add(rhs_mag)?, lhs_neg)
        } else if lhs_mag >= rhs_mag {
            (lhs_mag - rhs_mag, lhs_neg)
        } else {
            (rhs_mag - lhs_mag, rhs_neg)
        };
        let new_den = b_scale.checked_mul(rhs.den)?;
        Self::from_signed_mag(sum_mag, sum_neg, new_den)
    }

    /// Exact subtraction.
    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        // Negate via sign flip rather than `checked_neg` so `i128::MIN` works too.
        if rhs.num == 0 {
            return Some(self);
        }
        if self.num == 0 {
            return rhs.checked_neg();
        }
        let g = gcd_u128(self.den, rhs.den);
        let a_scale = rhs.den / g;
        let b_scale = self.den / g;
        let lhs_mag = self.num.unsigned_abs().checked_mul(a_scale)?;
        let rhs_mag = rhs.num.unsigned_abs().checked_mul(b_scale)?;
        let lhs_neg = self.num < 0;
        let rhs_neg = !(rhs.num < 0);
        let (sum_mag, sum_neg) = if lhs_neg == rhs_neg {
            (lhs_mag.checked_add(rhs_mag)?, lhs_neg)
        } else if lhs_mag >= rhs_mag {
            (lhs_mag - rhs_mag, lhs_neg)
        } else {
            (rhs_mag - lhs_mag, rhs_neg)
        };
        let new_den = b_scale.checked_mul(rhs.den)?;
        Self::from_signed_mag(sum_mag, sum_neg, new_den)
    }

    /// Exact multiplication with cross-cancellation prior to multiplying.
    pub fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Some(Rat { num: 0, den: 1 });
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den);
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den);
        let a_mag = self.num.unsigned_abs() / g1;
        let c_mag = rhs.num.unsigned_abs() / g2;
        let b_red = self.den / g2;
        let d_red = rhs.den / g1;

        let num_mag = a_mag.checked_mul(c_mag)?;
        let den = b_red.checked_mul(d_red)?;
        let negative = (self.num < 0) ^ (rhs.num < 0);
        let num = signed_from_mag(num_mag, negative)?;
        Some(Rat { num, den })
    }

    /// Exact division (`Err` on zero divisor, `Ok(None)` on `i128`/`u128` overflow).
    /// Handles `rhs.den == 2^127` cleanly without premature `i128` conversion.
    pub fn checked_div(self, rhs: Self) -> Result<Option<Self>, &'static str> {
        if rhs.num == 0 {
            return Err("Division by zero in Rat");
        }
        if self.num == 0 {
            return Ok(Some(Rat { num: 0, den: 1 }));
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.num.unsigned_abs());
        let g2 = gcd_u128(rhs.den, self.den);
        let a_mag = self.num.unsigned_abs() / g1;
        let c_mag = rhs.den / g2;
        let b_red = self.den / g2;
        let d_red = rhs.num.unsigned_abs() / g1;

        let Some(num_mag) = a_mag.checked_mul(c_mag) else {
            return Ok(None);
        };
        let Some(den) = b_red.checked_mul(d_red) else {
            return Ok(None);
        };
        let negative = (self.num < 0) ^ (rhs.num < 0);
        let Some(num) = signed_from_mag(num_mag, negative) else {
            return Ok(None);
        };
        Ok(Some(Rat { num, den }))
    }

    /// Exact truncating-toward-zero remainder `self - trunc(self / rhs) * rhs`.
    /// Nonzero remainders match the sign of `self`, consistent with `Int` and
    /// `Float` `rem`.
    pub fn checked_rem(self, rhs: Self) -> Result<Option<Self>, &'static str> {
        if rhs.num == 0 {
            return Err("Division by zero in Rat remainder");
        }
        let Some(quot) = self.checked_div(rhs)? else {
            return Ok(None);
        };
        let q_mag = quot.num.unsigned_abs() / quot.den;
        let Some(q_int) = signed_from_mag(q_mag, quot.num < 0) else {
            return Ok(None);
        };
        let q_rat = Rat { num: q_int, den: 1 };
        let Some(prod) = q_rat.checked_mul(rhs) else {
            return Ok(None);
        };
        Ok(self.checked_sub(prod))
    }

    /// Exact Euclidean remainder `self - floor(self / |rhs|) * |rhs|`,
    /// guaranteed to satisfy `0 <= rem < |rhs|`.
    pub fn checked_rem_euclid(self, rhs: Self) -> Result<Option<Self>, &'static str> {
        if rhs.num == 0 {
            return Err("Division by zero in Rat remainder");
        }
        let Some(abs_rhs) = rhs.checked_abs() else {
            return Ok(None);
        };
        let Some(quot) = self.checked_div(abs_rhs)? else {
            return Ok(None);
        };
        // Floor of `quot.num / quot.den` (exact integer quotient toward -inf).
        let q_mag = quot.num.unsigned_abs();
        let q_floor = if quot.num >= 0 {
            signed_from_mag(q_mag / quot.den, false)
        } else {
            let base = q_mag / quot.den;
            let extra = u128::from(q_mag % quot.den != 0);
            base.checked_add(extra)
                .and_then(|m| signed_from_mag(m, true))
        };
        let Some(q_int) = q_floor else {
            return Ok(None);
        };
        let q_rat = Rat { num: q_int, den: 1 };
        let Some(prod) = q_rat.checked_mul(abs_rhs) else {
            return Ok(None);
        };
        Ok(self.checked_sub(prod))
    }

    /// Exact integer exponentiation `self ** exp` via binary exponentiation.
    pub fn checked_pow_i64(self, exp: i64) -> Result<Option<Self>, &'static str> {
        if exp == 0 {
            return Ok(Some(Rat::from_int(1)));
        }
        let (mut base_num, mut base_den, base_neg) = if exp < 0 {
            if self.num == 0 {
                return Err("Division by zero in Rat exponentiation");
            }
            (self.den, self.num.unsigned_abs(), self.num < 0)
        } else {
            (self.num.unsigned_abs(), self.den, self.num < 0)
        };
        let mut power = exp.unsigned_abs();
        let res_neg = base_neg && (power & 1 == 1);
        let mut acc_num: u128 = 1;
        let mut acc_den: u128 = 1;
        while power > 0 {
            if power & 1 == 1 {
                let Some(n) = acc_num.checked_mul(base_num) else {
                    return Ok(None);
                };
                let Some(d) = acc_den.checked_mul(base_den) else {
                    return Ok(None);
                };
                acc_num = n;
                acc_den = d;
            }
            power >>= 1;
            if power > 0 {
                let Some(n) = base_num.checked_mul(base_num) else {
                    return Ok(None);
                };
                let Some(d) = base_den.checked_mul(base_den) else {
                    return Ok(None);
                };
                base_num = n;
                base_den = d;
            }
        }
        Ok(Self::from_signed_mag(acc_num, res_neg, acc_den))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        let s_neg = self.num < 0;
        let o_neg = other.num < 0;
        match (s_neg, o_neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => {
                let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den);
                let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den);
                lhs.cmp(&rhs)
            }
            (true, true) => {
                let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den);
                let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den);
                rhs.cmp(&lhs)
            }
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Computes `(10 * rem) / den` and `(10 * rem) % den` for any `0 <= rem < den`
/// without overflowing `u128`, even when `den > u128::MAX / 10`.
#[inline]
fn mul10_div_rem(rem: u128, den: u128) -> (u8, u128) {
    if rem <= u128::MAX / 10 {
        let prod = rem * 10;
        return ((prod / den) as u8, prod % den);
    }
    // Slow path for huge 38-39 digit denominators: `10 * rem = 8 * rem + 2 * rem`
    // reduced modulo `den` using overflow-free conditional subtraction.
    #[inline]
    fn double_mod(x: u128, d: u128) -> (u8, u128) {
        if x >= d - x {
            (1, x - (d - x))
        } else {
            (0, x + x)
        }
    }
    let (q2, r2) = double_mod(rem, den);
    let (c4, r4) = double_mod(r2, den);
    let q4 = q2 * 2 + c4;
    let (c8, r8) = double_mod(r4, den);
    let q8 = q4 * 2 + c8;
    let (c10, r10) = if r8 >= den - r2 {
        (1, r8 - (den - r2))
    } else {
        (0, r8 + r2)
    };
    (q8 + q2 + c10, r10)
}

#[inline]
fn decimal_digits_u128(mut n: u128) -> usize {
    let mut digits = 1usize;
    while n >= 10 {
        n /= 10;
        digits += 1;
    }
    digits
}

impl Display for Rat {
    /// Raku-congruent decimal formatting for exact rationals:
    /// - Denominator `1` prints as an integer (`"0"`, `"2"`, `"-5"`).
    /// - Terminating decimals (`den = 2^a * 5^b`) print exact digits with
    ///   trailing zeros trimmed (`"1.5"`, `"0.3"`, `"-0.75"`, `"0.0078125"`).
    /// - Non-terminating decimals format to `max(6, digits(den))` fractional
    ///   places (capped at 64), rounded half-up with trailing zeros trimmed
    ///   (`1/3` -> `"0.333333"`, `2/3` -> `"0.666667"`).
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            return write!(f, "{}", self.num);
        }
        let neg = self.num < 0;
        let abs_num = self.num.unsigned_abs();
        let mut int_part = abs_num / self.den;
        let mut rem = abs_num % self.den;

        // Detect exact terminating decimals (`den = 2^a * 5^b`).
        let mut t = self.den;
        let mut twos = 0usize;
        while t % 2 == 0 {
            t /= 2;
            twos += 1;
        }
        let mut fives = 0usize;
        while t % 5 == 0 {
            t /= 5;
            fives += 1;
        }
        let is_terminating = t == 1;
        let prec = if is_terminating {
            twos.max(fives)
        } else {
            decimal_digits_u128(self.den).clamp(6, 64)
        };

        let mut frac = alloc::vec::Vec::with_capacity(prec);
        for _ in 0..prec {
            if rem == 0 {
                break;
            }
            let (digit, next_rem) = mul10_div_rem(rem, self.den);
            frac.push(digit);
            rem = next_rem;
        }

        // Half-up rounding when a non-terminating fraction was truncated.
        if !is_terminating && rem != 0 {
            let round_up = rem >= self.den - rem;
            if round_up {
                let mut carry = true;
                for d in frac.iter_mut().rev() {
                    if *d < 9 {
                        *d += 1;
                        carry = false;
                        break;
                    }
                    *d = 0;
                }
                if carry {
                    int_part += 1;
                }
            }
        }

        while frac.last() == Some(&0) {
            frac.pop();
        }

        if neg && (int_part > 0 || !frac.is_empty()) {
            f.write_str("-")?;
        }
        write!(f, "{}", int_part)?;
        if !frac.is_empty() {
            f.write_str(".")?;
            for d in frac {
                let ch = (b'0' + d) as char;
                write!(f, "{}", ch)?;
            }
        }
        Ok(())
    }
}

#[cfg(feature = "proptest")]
impl proptest::arbitrary::Arbitrary for Rat {
    type Parameters = ();
    type Strategy = proptest::strategy::BoxedStrategy<Self>;

    fn arbitrary_with(_args: Self::Parameters) -> Self::Strategy {
        use proptest::prelude::*;
        (-10_000i64..=10_000i64, 1i64..=10_000i64)
            .prop_map(|(n, d)| Rat::new(n as i128, d as i128).unwrap())
            .boxed()
    }
}

#[cfg(test)]
mod tests {
    use super::Rat;
    use alloc::format;

    #[test]
    fn exact_rational_arithmetic_and_ordering() {
        let one_tenth = Rat::new(1, 10).unwrap();
        let two_tenths = Rat::new(2, 10).unwrap();
        let three_tenths = Rat::new(3, 10).unwrap();
        assert_eq!(one_tenth.checked_add(two_tenths), Some(three_tenths));

        let neg = Rat::new(6, -8).unwrap();
        assert_eq!(neg.num(), -3);
        assert_eq!(neg.den(), 4);
        assert_eq!(format!("{}", neg), "-0.75");
        assert_eq!(format!("{}", Rat::new(8, 4).unwrap()), "2");
        assert_eq!(format!("{}", Rat::new(3, 2).unwrap()), "1.5");
        assert_eq!(format!("{}", three_tenths), "0.3");
        assert_eq!(format!("{}", Rat::new(1, 3).unwrap()), "0.333333");
        assert_eq!(format!("{}", Rat::new(2, 3).unwrap()), "0.666667");
        assert_eq!(format!("{}", Rat::new(1, 128).unwrap()), "0.0078125");
        assert_eq!(format!("{}", Rat::new(-1, 3).unwrap()), "-0.333333");

        // Cross-cancellation avoids overflow on large denominators.
        let big = Rat::new(1_000_000_000_000_000_000, 3).unwrap();
        let inv = Rat::new(3, 1_000_000_000_000_000_000).unwrap();
        assert_eq!(big.checked_mul(inv), Some(Rat::from_int(1)));

        // Denominator == 2^127 (`i128::MIN.unsigned_abs()`) works cleanly in add/div.
        let half_min = Rat::new(1, i128::MIN).unwrap();
        assert_eq!(
            half_min.checked_add(half_min),
            Some(Rat::new(-1, 1i128 << 126).unwrap())
        );
        assert_eq!(half_min.checked_div(half_min), Ok(Some(Rat::from_int(1))));

        // Exact Euclidean remainder and integer exponentiation.
        let rem = Rat::new(-1, 4)
            .unwrap()
            .checked_rem_euclid(Rat::new(1, 2).unwrap());
        assert_eq!(rem, Ok(Some(Rat::new(1, 4).unwrap())));
        assert_eq!(
            Rat::new(2, 3).unwrap().checked_pow_i64(-2),
            Ok(Some(Rat::new(9, 4).unwrap()))
        );

        // Wide 256-bit comparison never overflows.
        let a = Rat::new(i128::MAX / 2, 3).unwrap();
        let b = Rat::new(i128::MAX / 2, 4).unwrap();
        assert!(a > b);
        assert!(Rat::new(-1, 2).unwrap() < Rat::new(-1, 3).unwrap());
        assert!(Rat::new(1, 0).is_err());

        // Exact string parsing for decimals, integers, and fractions.
        assert_eq!(Rat::parse_str("19.99"), Ok(Rat::new(1999, 100).unwrap()));
        assert_eq!(Rat::parse_str("  -0.25  "), Ok(Rat::new(-1, 4).unwrap()));
        assert_eq!(Rat::parse_str("+42"), Ok(Rat::from_int(42)));
        assert_eq!(Rat::parse_str("-1/3"), Ok(Rat::new(-1, 3).unwrap()));
        assert_eq!(Rat::parse_str("6/-8"), Ok(Rat::new(-3, 4).unwrap()));
        assert_eq!(Rat::parse_str("0/7"), Ok(Rat::from_int(0)));
        assert!(Rat::parse_str("").is_err());
        assert!(Rat::parse_str("   ").is_err());
        assert!(Rat::parse_str(".").is_err());
        assert!(Rat::parse_str("1/0").is_err());
        assert!(Rat::parse_str("1/2/3").is_err());
        assert!(Rat::parse_str("1.2.3").is_err());
        assert!(Rat::parse_str("1/").is_err());
        assert!(Rat::parse_str("/2").is_err());
    }
}
