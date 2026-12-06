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
        let (signed_num, pos_den) = if den < 0 {
            let n = num
                .checked_neg()
                .ok_or("Arithmetic overflow constructing Rat")?;
            (n, den.unsigned_abs())
        } else {
            (num, den as u128)
        };
        Self::from_normalized_parts(signed_num, pos_den)
            .ok_or("Arithmetic overflow constructing Rat")
    }

    fn from_normalized_parts(num: i128, den: u128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Rat { num: 0, den: 1 });
        }
        let g = gcd_u128(num.unsigned_abs(), den);
        let red_den = den / g;
        let red_num_mag = num.unsigned_abs() / g;
        let red_num = if num < 0 {
            if red_num_mag == (i128::MAX as u128) + 1 {
                i128::MIN
            } else {
                -(i128::try_from(red_num_mag).ok()?)
            }
        } else {
            i128::try_from(red_num_mag).ok()?
        };
        Some(Rat {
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

    /// Exact addition using `gcd(den_a, den_b)` to minimize intermediate growth.
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let g = gcd_u128(self.den, rhs.den);
        let a_scale = i128::try_from(rhs.den / g).ok()?;
        let b_scale = i128::try_from(self.den / g).ok()?;
        let lhs_term = self.num.checked_mul(a_scale)?;
        let rhs_term = rhs.num.checked_mul(b_scale)?;
        let sum_num = lhs_term.checked_add(rhs_term)?;
        let new_den = (self.den / g).checked_mul(rhs.den)?;
        Self::from_normalized_parts(sum_num, new_den)
    }

    /// Exact subtraction.
    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        let neg_rhs = rhs.checked_neg()?;
        self.checked_add(neg_rhs)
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
        let num = if negative {
            if num_mag == (i128::MAX as u128) + 1 {
                i128::MIN
            } else {
                -(i128::try_from(num_mag).ok()?)
            }
        } else {
            i128::try_from(num_mag).ok()?
        };
        Some(Rat { num, den })
    }

    /// Exact division (`Err` on zero divisor, `Ok(None)` on `i128`/`u128` overflow).
    pub fn checked_div(self, rhs: Self) -> Result<Option<Self>, &'static str> {
        if rhs.num == 0 {
            return Err("Division by zero in Rat");
        }
        let inv_den = rhs.num.unsigned_abs();
        let inv_num = if rhs.num < 0 {
            let Ok(d) = i128::try_from(rhs.den) else {
                return Ok(None);
            };
            match d.checked_neg() {
                Some(v) => v,
                None => return Ok(None),
            }
        } else {
            match i128::try_from(rhs.den) {
                Ok(v) => v,
                Err(_) => return Ok(None),
            }
        };
        let inv = Rat {
            num: inv_num,
            den: inv_den,
        };
        Ok(self.checked_mul(inv))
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

impl Display for Rat {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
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
        assert_eq!(format!("{}", neg), "-3/4");
        assert_eq!(format!("{}", Rat::new(8, 4).unwrap()), "2");

        // Cross-cancellation avoids overflow on large denominators.
        let big = Rat::new(1_000_000_000_000_000_000, 3).unwrap();
        let inv = Rat::new(3, 1_000_000_000_000_000_000).unwrap();
        assert_eq!(big.checked_mul(inv), Some(Rat::from_int(1)));

        // Wide 256-bit comparison never overflows.
        let a = Rat::new(i128::MAX / 2, 3).unwrap();
        let b = Rat::new(i128::MAX / 2, 4).unwrap();
        assert!(a > b);
        assert!(Rat::new(-1, 2).unwrap() < Rat::new(-1, 3).unwrap());
        assert!(Rat::new(1, 0).is_err());
    }
}
