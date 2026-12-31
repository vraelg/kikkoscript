use crate::{
    common::{
        cmp_f64_canonical, Builtin, Data,
        Rat,
        Span,
    },
    compat::*,
    vm::{math, trace::Trace},
};

use super::{
    helpers::{expect_float, expect_int, expect_rat, expect_str_ref, expect_tuple2, expect_tuple3, simple_condition, type_err},
    BuiltinOutcome,
};
use crate::vm::fiber::Fiber;

impl Fiber {
    pub(super) fn call_builtin_numeric_tick(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<BuiltinOutcome, Trace> {
        match builtin {
            Builtin::RatNew => {
                let (a, b) = expect_tuple2(span, arg, "rat")?;
                let num = expect_int(span, a, "rat")?;
                let den = expect_int(span, b, "rat")?;
                if den == 0 {
                    return Ok(BuiltinOutcome::Condition(Fiber::zero_div_condition(
                        Data::Integer(num),
                        Data::Integer(0),
                        "rat",
                    )));
                }
                match Rat::new(num as i128, den as i128) {
                    Ok(r) => {
                        self.charge_bytes(core::mem::size_of::<Rat>())?;
                        Ok(BuiltinOutcome::Value(Data::rat(r)))
                    }
                    Err(msg) => Ok(BuiltinOutcome::Condition(
                        Fiber::arithmetic_overflow_condition("rat", msg),
                    )),
                }
            }
            Builtin::RatFromInt => {
                let n = expect_int(span, arg, "rat-from-int")?;
                self.charge_bytes(core::mem::size_of::<Rat>())?;
                Ok(BuiltinOutcome::Value(Data::rat(Rat::from_int(n))))
            }
            Builtin::RatNum => {
                let r = expect_rat(span, arg, "rat-num")?;
                match i64::try_from(r.num()) {
                    Ok(n) => Ok(BuiltinOutcome::Value(Data::Integer(n))),
                    Err(_) => Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/arithmetic-overflow",
                        "rat-num",
                        format!("Rational numerator {} does not fit in Int (i64)", r.num()),
                    ))),
                }
            }
            Builtin::RatDen => {
                let r = expect_rat(span, arg, "rat-den")?;
                match i64::try_from(r.den()) {
                    Ok(d) => Ok(BuiltinOutcome::Value(Data::Integer(d))),
                    Err(_) => Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/arithmetic-overflow",
                        "rat-den",
                        format!("Rational denominator {} does not fit in Int (i64)", r.den()),
                    ))),
                }
            }
            Builtin::RatToFloat => {
                let r = expect_rat(span, arg, "rat-to-float")?;
                Ok(BuiltinOutcome::Value(Data::Float(r.to_f64())))
            }
            Builtin::U64Div => {
                let (a_data, b_data) = expect_tuple2(span, arg, "u64-div")?;
                let a = expect_int(span, a_data, "u64-div")? as u64;
                let b = expect_int(span, b_data, "u64-div")? as u64;
                if b == 0 {
                    return Ok(BuiltinOutcome::Condition(Fiber::zero_div_condition(
                        Data::Integer(a as i64),
                        Data::Integer(0),
                        "u64-div",
                    )));
                }
                Ok(BuiltinOutcome::Value(Data::Integer((a / b) as i64)))
            }
            Builtin::U64Rem => {
                let (a_data, b_data) = expect_tuple2(span, arg, "u64-rem")?;
                let a = expect_int(span, a_data, "u64-rem")? as u64;
                let b = expect_int(span, b_data, "u64-rem")? as u64;
                if b == 0 {
                    return Ok(BuiltinOutcome::Condition(Fiber::zero_div_condition(
                        Data::Integer(a as i64),
                        Data::Integer(0),
                        "u64-rem",
                    )));
                }
                Ok(BuiltinOutcome::Value(Data::Integer((a % b) as i64)))
            }
            Builtin::DivEuclid => {
                let (a_data, b_data) = expect_tuple2(span, arg, "div-euclid")?;
                let a = expect_int(span, a_data, "div-euclid")?;
                let b = expect_int(span, b_data, "div-euclid")?;
                if b == 0 {
                    return Ok(BuiltinOutcome::Condition(Fiber::zero_div_condition(
                        Data::Integer(a),
                        Data::Integer(0),
                        "div-euclid",
                    )));
                }
                match a.checked_div_euclid(b) {
                    Some(q) => Ok(BuiltinOutcome::Value(Data::Integer(q))),
                    None => Ok(BuiltinOutcome::Condition(
                        Fiber::arithmetic_overflow_condition(
                            "div-euclid",
                            "Integer overflow in Euclidean division",
                        ),
                    )),
                }
            }
            Builtin::RemEuclid => {
                let (a_data, b_data) = expect_tuple2(span, arg, "rem-euclid")?;
                let a = expect_int(span, a_data, "rem-euclid")?;
                let b = expect_int(span, b_data, "rem-euclid")?;
                if b == 0 {
                    return Ok(BuiltinOutcome::Condition(Fiber::zero_div_condition(
                        Data::Integer(a),
                        Data::Integer(0),
                        "rem-euclid",
                    )));
                }
                match a.checked_rem_euclid(b) {
                    Some(r) => Ok(BuiltinOutcome::Value(Data::Integer(r))),
                    None => Ok(BuiltinOutcome::Condition(
                        Fiber::arithmetic_overflow_condition(
                            "rem-euclid",
                            "Integer overflow in Euclidean remainder",
                        ),
                    )),
                }
            }
            Builtin::ModEuclid => {
                let (left, right) = expect_tuple2(span, arg, "mod")?;
                match (left, right) {
                    (Data::Integer(l), Data::Integer(0)) => Ok(BuiltinOutcome::Condition(
                        Fiber::zero_div_condition(Data::Integer(l), Data::Integer(0), "mod"),
                    )),
                    (Data::Integer(l), Data::Integer(r)) => match l.checked_rem_euclid(r) {
                        Some(v) => Ok(BuiltinOutcome::Value(Data::Integer(v))),
                        None => Ok(BuiltinOutcome::Condition(
                            Fiber::arithmetic_overflow_condition(
                                "mod",
                                "Integer overflow in Euclidean remainder",
                            ),
                        )),
                    },
                    (Data::Float(l), Data::Float(r)) if r == 0.0 => Ok(BuiltinOutcome::Condition(
                        Fiber::zero_div_condition(Data::Float(l), Data::Float(r), "mod"),
                    )),
                    (Data::Float(l), Data::Float(r)) => {
                        Ok(BuiltinOutcome::Value(Data::Float(math::rem_euclid(l, r))))
                    }
                    (Data::Rat(l), Data::Rat(r)) if r.num() == 0 => Ok(BuiltinOutcome::Condition(
                        Fiber::zero_div_condition(Data::Rat(l), Data::Rat(r), "mod"),
                    )),
                    (Data::Rat(l), Data::Rat(r)) => match l.checked_rem_euclid(*r) {
                        Ok(Some(v)) => {
                            self.charge_bytes(core::mem::size_of::<Rat>())?;
                            Ok(BuiltinOutcome::Value(Data::rat(v)))
                        }
                        Ok(None) => Ok(BuiltinOutcome::Condition(
                            Fiber::arithmetic_overflow_condition(
                                "mod",
                                "Rational overflow in Euclidean remainder (exact `Rat` denominator exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                            ),
                        )),
                        Err(_) => unreachable!("zero checked above"),
                    },
                    (l, r) => Err(type_err(
                        span,
                        &format!(
                            "Cannot take Euclidean remainder of '{}' by '{}'",
                            l.format_preview(256),
                            r.format_preview(256)
                        ),
                    )),
                }
            }
            Builtin::Abs => match arg {
                Data::Integer(n) => match n.checked_abs() {
                    Some(v) => Ok(BuiltinOutcome::Value(Data::Integer(v))),
                    None => Ok(BuiltinOutcome::Condition(
                        Fiber::arithmetic_overflow_condition("abs", "Integer overflow in `abs`"),
                    )),
                },
                Data::Float(f) => Ok(BuiltinOutcome::Value(Data::Float(f.abs()))),
                Data::Rat(r) => match r.checked_abs() {
                    Some(v) => {
                        self.charge_bytes(core::mem::size_of::<Rat>())?;
                        Ok(BuiltinOutcome::Value(Data::rat(v)))
                    }
                    None => Ok(BuiltinOutcome::Condition(
                        Fiber::arithmetic_overflow_condition(
                            "abs",
                            "Rational overflow in `abs` (exact `Rat` value exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                        ),
                    )),
                },
                other => Err(type_err(
                    span,
                    &format!(
                        "`abs` expects an Int, Float, or Rat, found '{}'",
                        other.format_preview(256)
                    ),
                )),
            },
            Builtin::Floor | Builtin::Ceil | Builtin::Round | Builtin::FloatToInt => {
                let op = builtin.name();
                let f = expect_float(span, arg, op)?;
                let v = match builtin {
                    Builtin::Floor => math::floor(f),
                    Builtin::Ceil => math::ceil(f),
                    Builtin::Round => math::round(f),
                    Builtin::FloatToInt => f,
                    _ => unreachable!(),
                };
                // `i64::MIN as f64 == -2^63` (exact); `i64::MAX as f64` rounds up to `2^63`.
                const TWO_POW_63: f64 = 9223372036854775808.0;
                if !v.is_finite() || v < (i64::MIN as f64) || v >= TWO_POW_63 {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-float",
                        op,
                        format!(
                            "`{}` cannot convert non-finite or out-of-range Float '{}' to Int (i64)",
                            op, f
                        ),
                    )));
                }
                Ok(BuiltinOutcome::Value(Data::Integer(v as i64)))
            }
            _ => unreachable!("non-tick numeric builtin routed to numeric_tick"),
        }
    }

    pub(super) fn call_builtin_numeric_pure(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<Data, Trace> {
        match builtin {
            Builtin::Min => {
                let (a, b) = expect_tuple2(span, arg, "min")?;
                match (a, b) {
                    (Data::Integer(x), Data::Integer(y)) => Ok(Data::Integer(x.min(y))),
                    (Data::Float(x), Data::Float(y)) => {
                        let chosen = if cmp_f64_canonical(x, y) != core::cmp::Ordering::Greater {
                            x
                        } else {
                            y
                        };
                        Ok(Data::Float(chosen))
                    }
                    (Data::Rat(x), Data::Rat(y)) => Ok(Data::rat((*x).min(*y))),
                    (x, y) => Err(type_err(span, &format!(
                        "`min` expects matching Int, Float, or Rat pair, found '{}' and '{}'",
                        x.format_preview(128),
                        y.format_preview(128)
                    ))),
                }
            }
            Builtin::Max => {
                let (a, b) = expect_tuple2(span, arg, "max")?;
                match (a, b) {
                    (Data::Integer(x), Data::Integer(y)) => Ok(Data::Integer(x.max(y))),
                    (Data::Float(x), Data::Float(y)) => {
                        let chosen = if cmp_f64_canonical(x, y) != core::cmp::Ordering::Less {
                            x
                        } else {
                            y
                        };
                        Ok(Data::Float(chosen))
                    }
                    (Data::Rat(x), Data::Rat(y)) => Ok(Data::rat((*x).max(*y))),
                    (x, y) => Err(type_err(span, &format!(
                        "`max` expects matching Int, Float, or Rat pair, found '{}' and '{}'",
                        x.format_preview(128),
                        y.format_preview(128)
                    ))),
                }
            }
            Builtin::Clamp => {
                let (lo, hi, v) = expect_tuple3(span, arg, "clamp")?;
                match (v, lo, hi) {
                    (Data::Integer(x), Data::Integer(a), Data::Integer(b)) => {
                        let (min_b, max_b) = if a <= b { (a, b) } else { (b, a) };
                        Ok(Data::Integer(x.clamp(min_b, max_b)))
                    }
                    (Data::Float(x), Data::Float(a), Data::Float(b)) => {
                        let (min_b, max_b) =
                            if cmp_f64_canonical(a, b) != core::cmp::Ordering::Greater {
                                (a, b)
                            } else {
                                (b, a)
                            };
                        let clamped =
                            if cmp_f64_canonical(x, min_b) == core::cmp::Ordering::Less {
                                min_b
                            } else if cmp_f64_canonical(x, max_b) == core::cmp::Ordering::Greater {
                                max_b
                            } else {
                                x
                            };
                        Ok(Data::Float(clamped))
                    }
                    (Data::Rat(x), Data::Rat(a), Data::Rat(b)) => {
                        let (min_b, max_b) = if *a <= *b { (*a, *b) } else { (*b, *a) };
                        Ok(Data::rat((*x).clamp(min_b, max_b)))
                    }
                    (x, a, b) => Err(type_err(span, &format!(
                        "`clamp` expects 3 matching numbers, found '{}', '{}', '{}'",
                        x.format_preview(96),
                        a.format_preview(96),
                        b.format_preview(96)
                    ))),
                }
            }
            Builtin::Sqrt => match arg {
                Data::Float(f) => Ok(Data::Float(math::sqrt(f))),
                other => Err(type_err(span, &format!(
                    "`sqrt` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Exp => match arg {
                Data::Float(f) => Ok(Data::Float(math::exp(f))),
                other => Err(type_err(span, &format!(
                    "`exp` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Ln => match arg {
                Data::Float(f) => Ok(Data::Float(math::ln(f))),
                other => Err(type_err(span, &format!(
                    "`ln` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Sin => match arg {
                Data::Float(f) => Ok(Data::Float(math::sin(f))),
                other => Err(type_err(span, &format!(
                    "`sin` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Cos => match arg {
                Data::Float(f) => Ok(Data::Float(math::cos(f))),
                other => Err(type_err(span, &format!(
                    "`cos` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::Tan => match arg {
                Data::Float(f) => Ok(Data::Float(math::tan(f))),
                other => Err(type_err(span, &format!(
                    "`tan` expects a Float, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::IntToFloat => match arg {
                Data::Integer(n) => Ok(Data::Float(n as f64)),
                other => Err(type_err(span, &format!(
                    "`int-to-float` expects an Int, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::ParseInt => {
                let s = expect_str_ref(span, &arg, "parse-int")?;
                self.charge_work_steps(s.len())?;
                match s.trim().parse::<i64>() {
                    Ok(n) => Ok(Data::label("Ok", Data::Integer(n))),
                    Err(e) => Ok(Data::label("Err", Data::string(e.to_string()))),
                }
            }
            Builtin::ParseFloat => {
                let s = expect_str_ref(span, &arg, "parse-float")?;
                self.charge_work_steps(s.len())?;
                match s.trim().parse::<f64>() {
                    Ok(f) if f.is_finite() => Ok(Data::label("Ok", Data::Float(f))),
                    Ok(_) => Ok(Data::label(
                        "Err",
                        Data::string("non-finite float literal"),
                    )),
                    Err(e) => Ok(Data::label("Err", Data::string(e.to_string()))),
                }
            }
            Builtin::ParseRat => {
                let s = expect_str_ref(span, &arg, "parse-rat")?;
                self.charge_work_steps(s.len())?;
                match crate::common::Rat::parse_str(s) {
                    Ok(r) => {
                        self.charge_bytes(core::mem::size_of::<Rat>())?;
                        Ok(Data::label("Ok", Data::rat(r)))
                    }
                    Err(msg) => Ok(Data::label("Err", Data::string(msg))),
                }
            }
            Builtin::BitAnd => {
                let (a, b) = expect_tuple2(span, arg, "bit-and")?;
                Ok(Data::Integer(expect_int(span, a, "bit-and")? & expect_int(span, b, "bit-and")?))
            }
            Builtin::BitOr => {
                let (a, b) = expect_tuple2(span, arg, "bit-or")?;
                Ok(Data::Integer(expect_int(span, a, "bit-or")? | expect_int(span, b, "bit-or")?))
            }
            Builtin::BitXor => {
                let (a, b) = expect_tuple2(span, arg, "bit-xor")?;
                Ok(Data::Integer(expect_int(span, a, "bit-xor")? ^ expect_int(span, b, "bit-xor")?))
            }
            Builtin::BitNot => Ok(Data::Integer(!expect_int(span, arg, "bit-not")?)),
            Builtin::BitShl => {
                let (a, b) = expect_tuple2(span, arg, "bit-shl")?;
                let lhs = expect_int(span, a, "bit-shl")?;
                let shift = (expect_int(span, b, "bit-shl")? as u32) & 63;
                Ok(Data::Integer(lhs.wrapping_shl(shift)))
            }
            Builtin::BitShr => {
                let (a, b) = expect_tuple2(span, arg, "bit-shr")?;
                let lhs = expect_int(span, a, "bit-shr")?;
                let shift = (expect_int(span, b, "bit-shr")? as u32) & 63;
                Ok(Data::Integer(lhs.wrapping_shr(shift)))
            }
            Builtin::U64Add => {
                let (a, b) = expect_tuple2(span, arg, "u64-add")?;
                let x = expect_int(span, a, "u64-add")? as u64;
                let y = expect_int(span, b, "u64-add")? as u64;
                Ok(Data::Integer(x.wrapping_add(y) as i64))
            }
            Builtin::U64Sub => {
                let (a, b) = expect_tuple2(span, arg, "u64-sub")?;
                let x = expect_int(span, a, "u64-sub")? as u64;
                let y = expect_int(span, b, "u64-sub")? as u64;
                Ok(Data::Integer(x.wrapping_sub(y) as i64))
            }
            Builtin::U64Mul => {
                let (a, b) = expect_tuple2(span, arg, "u64-mul")?;
                let x = expect_int(span, a, "u64-mul")? as u64;
                let y = expect_int(span, b, "u64-mul")? as u64;
                Ok(Data::Integer(x.wrapping_mul(y) as i64))
            }
            Builtin::U64Lt => {
                let (a, b) = expect_tuple2(span, arg, "u64-lt")?;
                let x = expect_int(span, a, "u64-lt")? as u64;
                let y = expect_int(span, b, "u64-lt")? as u64;
                Ok(Data::Boolean(x < y))
            }
            Builtin::U64Le => {
                let (a, b) = expect_tuple2(span, arg, "u64-le")?;
                let x = expect_int(span, a, "u64-le")? as u64;
                let y = expect_int(span, b, "u64-le")? as u64;
                Ok(Data::Boolean(x <= y))
            }
            Builtin::U64Shr => {
                let (a, b) = expect_tuple2(span, arg, "u64-shr")?;
                let x = expect_int(span, a, "u64-shr")? as u64;
                let s = (expect_int(span, b, "u64-shr")? as u32) & 63;
                Ok(Data::Integer(x.wrapping_shr(s) as i64))
            }
            Builtin::U64Rotl => {
                let (a, b) = expect_tuple2(span, arg, "u64-rotl")?;
                let x = expect_int(span, a, "u64-rotl")? as u64;
                let s = (expect_int(span, b, "u64-rotl")? as u32) & 63;
                Ok(Data::Integer(x.rotate_left(s) as i64))
            }
            Builtin::U64Rotr => {
                let (a, b) = expect_tuple2(span, arg, "u64-rotr")?;
                let x = expect_int(span, a, "u64-rotr")? as u64;
                let s = (expect_int(span, b, "u64-rotr")? as u32) & 63;
                Ok(Data::Integer(x.rotate_right(s) as i64))
            }
            Builtin::U64ToString => {
                let x = expect_int(span, arg, "u64-to-string")? as u64;
                let s = format!("{}", x);
                self.charge_bytes(s.len())?;
                Ok(Data::string(s))
            }
            Builtin::IsNan => Ok(Data::Boolean(expect_float(span, arg, "is-nan")?.is_nan())),
            Builtin::IsInf => Ok(Data::Boolean(
                expect_float(span, arg, "is-inf")?.is_infinite(),
            )),
            Builtin::IsFinite => Ok(Data::Boolean(
                expect_float(span, arg, "is-finite")?.is_finite(),
            )),
            _ => unreachable!("non-pure numeric builtin routed to numeric_pure"),
        }
    }
}
