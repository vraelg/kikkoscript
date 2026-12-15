use crate::{
    common::{data::Data, effect::Effect, rat::Rat},
    compat::*,
    vm::{math, trace::Trace},
};

use super::{Fiber, Tick};

impl Fiber {
    /// Bounded iterative equality check (`Arc::ptr_eq` O(1) short-circuit,
    /// stack-safe, DAG-bomb resistant, and step-budget metered).
    #[inline]
    pub(super) fn eq_bounded(&mut self, lhs: &Data, rhs: &Data) -> Result<bool, Trace> {
        let limit = self
            .remaining_step_budget()
            .map(|b| b.saturating_mul(64).max(64))
            .unwrap_or(4_000_000);
        let (ord, work) = match Data::cmp_bounded_with_work(lhs, rhs, Some(limit)) {
            Ok(pair) => pair,
            Err(()) => {
                return Err(Trace::error(
                    "Budget",
                    "Value equality comparison exceeded maximum structural comparison budget",
                    vec![self.current_span()],
                ))
            }
        };
        if work > 1 {
            self.charge_work_steps(work)?;
        }
        Ok(ord == core::cmp::Ordering::Equal)
    }

    #[inline]
    pub(super) fn tuple(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        self.charge_bytes(index.saturating_mul(core::mem::size_of::<Data>()))?;
        let mut items = Vec::with_capacity(index);
        for _ in 0..index {
            items.push(self.stack.pop_data())
        }

        items.reverse();
        self.stack.push_data(Data::tuple(items));
        self.done()
    }

    pub(super) fn un_data(&mut self) -> Result<(), Trace> {
        let expected = self.stack.pop_data();
        let data = self.stack.pop_data();

        if !self.eq_bounded(&data, &expected)? {
            return Err(Trace::error(
                "Pattern Matching",
                &format!(
                    "The data '{}' does not match the expected data '{}'",
                    data.format_preview(256),
                    expected.format_preview(256)
                ),
                vec![self.current_span()],
            ));
        }

        self.done()
    }

    pub(super) fn un_label(&mut self) -> Result<(), Trace> {
        let kind = match self.stack.pop_data() {
            Data::Kind(name) => name,
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected label kind for UnLabel opcode, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };

        let d = match self.stack.pop_data() {
            Data::Label(lbl) if lbl.0 == kind => lbl.into_parts().1,
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!(
                        "The data '{}' does not match the Label '{}'",
                        other.format_preview(256),
                        kind
                    ),
                    vec![self.current_span()],
                ))
            }
        };

        self.stack.push_data(d);
        self.done()
    }

    pub(super) fn un_tuple(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        // Perceus borrowed read: inspect tuple directly on stack without pop/push.
        let data = match self.stack.peek_data() {
            Data::Tuple(t) => {
                if index >= t.len() {
                    return Err(Trace::error(
                        "Indexing",
                        &format!(
                            "The tuple '{}' is of length {}, so the index {} is out-of-bounds",
                            self.stack.peek_data().format_preview(256),
                            t.len(),
                            index
                        ),
                        vec![self.current_span()],
                    ));
                }
                t[index].clone()
            }
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a tuple", other.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(data);
        self.done()
    }


    pub(super) fn add(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(l + r),
            (Data::Integer(l), Data::Integer(r)) => Data::Integer(l.checked_add(r).ok_or_else(
                || {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in addition",
                        vec![self.current_span()],
                    )
                },
            )?),
            (Data::Rat(l), Data::Rat(r)) => {
                Data::rat(l.checked_add(*r).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Rational overflow in addition",
                        vec![self.current_span()],
                    )
                })?)
            }
            (Data::String(mut l), Data::String(r)) => {
                let needed = if l.strong_count() == 1 {
                    r.len()
                } else {
                    l.len().saturating_add(r.len())
                };
                self.charge_bytes(needed)?;
                l.make_mut().push_str(&r);
                Data::String(l)
            }
            (Data::Bytes(mut l), Data::Bytes(r)) => {
                let needed = if Arc::strong_count(&l) == 1 {
                    r.len()
                } else {
                    l.len().saturating_add(r.len())
                };
                self.charge_bytes(needed)?;
                let target = Arc::make_mut(&mut l);
                target.extend_from_slice(&r);
                Data::Bytes(l)
            }
            (Data::List(mut l), Data::List(r)) => {
                // Functional-but-in-place CoW: appends in-place when `l` is
                // uniquely owned at offset 0 (enabled by static `Opcode::Move`)
                // and moves RHS elements without cloning when `r` is also uniquely owned.
                let needed_elems = if l.offset() == 0 && l.strong_count() == 1 {
                    r.len()
                } else {
                    l.len().saturating_add(r.len())
                };
                self.charge_bytes(needed_elems.saturating_mul(core::mem::size_of::<Data>()))?;
                l.extend_owned(r);
                Data::List(l)
            }
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot add '{}' and '{}'", l.format_preview(256), r.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    pub(super) fn format_data_for_concat(
        &mut self,
        val: &Data,
        op: &str,
    ) -> Result<String, Trace> {
        let max_bytes = self.remaining_memory_budget().unwrap_or(16 * 1024 * 1024);
        match val.format_bounded(max_bytes) {
            Ok(rendered) => {
                self.charge_work_steps(rendered.len())?;
                Ok(rendered)
            }
            Err(_) => {
                if let Some(limit) = self.memory_budget {
                    self.charge_bytes(limit.saturating_add(1))?;
                }
                Err(Trace::error(
                    "Resource",
                    &format!(
                        "`{}` output exceeded maximum formatting limit ({} bytes)",
                        op, max_bytes
                    ),
                    vec![self.current_span()],
                ))
            }
        }
    }

    pub(super) fn str_concat_values(
        &mut self,
        left: Data,
        right: Data,
        op: &str,
    ) -> Result<Data, Trace> {
        let r_owned: String;
        let r_str: &str = match &right {
            Data::String(s) => s.as_str(),
            other => {
                r_owned = self.format_data_for_concat(other, op)?;
                r_owned.as_str()
            }
        };
        match left {
            Data::String(mut l) => {
                let needed = if l.strong_count() == 1 {
                    r_str.len()
                } else {
                    l.len().saturating_add(r_str.len())
                };
                self.charge_work_steps(r_str.len())?;
                self.charge_bytes(needed)?;
                l.make_mut().push_str(r_str);
                Ok(Data::String(l))
            }
            other => {
                let mut l_str = self.format_data_for_concat(&other, op)?;
                let total_len = l_str.len().saturating_add(r_str.len());
                self.charge_work_steps(total_len)?;
                self.charge_bytes(total_len)?;
                l_str.push_str(r_str);
                Ok(Data::string(l_str))
            }
        }
    }

    pub(super) fn str_concat(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = self.str_concat_values(left, right, "~")?;
        self.stack.push_data(result);
        self.done()
    }

    pub(super) fn sub(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(l - r),
            (Data::Integer(l), Data::Integer(r)) => Data::Integer(l.checked_sub(r).ok_or_else(
                || {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in subtraction",
                        vec![self.current_span()],
                    )
                },
            )?),
            (Data::Rat(l), Data::Rat(r)) => {
                Data::rat(l.checked_sub(*r).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Rational overflow in subtraction",
                        vec![self.current_span()],
                    )
                })?)
            }
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot subtract '{}' from '{}'", r.format_preview(256), l.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    pub(super) fn neg(&mut self) -> Result<(), Trace> {
        let value = self.stack.pop_data();
        let result = match value {
            Data::Float(n) => Data::Float(-n),
            Data::Integer(n) => Data::Integer(n.checked_neg().ok_or_else(|| {
                Trace::error(
                    "Arithmetic",
                    "Integer overflow in negation",
                    vec![self.current_span()],
                )
            })?),
            Data::Rat(r) => Data::rat(r.checked_neg().ok_or_else(|| {
                Trace::error(
                    "Arithmetic",
                    "Rational overflow in negation",
                    vec![self.current_span()],
                )
            })?),
            other => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot negate '{}'", other.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    pub(super) fn mul(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(l * r),
            (Data::Integer(l), Data::Integer(r)) => Data::Integer(l.checked_mul(r).ok_or_else(
                || {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in multiplication",
                        vec![self.current_span()],
                    )
                },
            )?),
            (Data::Rat(l), Data::Rat(r)) => {
                Data::rat(l.checked_mul(*r).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Rational overflow in multiplication",
                        vec![self.current_span()],
                    )
                })?)
            }
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot multiply '{}' and '{}'", l.format_preview(256), r.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    pub(super) fn zero_div_condition(dividend: Data, divisor: Data, op: &str) -> Effect {
        let mut fields = BTreeMap::new();
        fields.insert("dividend".into(), dividend);
        fields.insert("divisor".into(), divisor);
        fields.insert("op".into(), Data::String(op.into()));
        fields.insert(
            "message".into(),
            Data::String(if op == "%" {
                "Division by zero in remainder".into()
            } else {
                "Division by zero".into()
            }),
        );
        Effect::condition(Data::tuple(vec![
            Data::keyword("std/zero-div"),
            Data::record(fields),
        ]))
    }

    pub(super) fn div(&mut self) -> Result<Tick, Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) if r == 0.0 => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Float(l),
                    Data::Float(r),
                    "/",
                )));
            }
            (Data::Float(l), Data::Float(r)) => Data::Float(l / r),
            (Data::Integer(l), Data::Integer(0)) => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Integer(l),
                    Data::Integer(0),
                    "/",
                )));
            }
            (Data::Integer(l), Data::Integer(r)) => Data::Integer(l.checked_div(r).ok_or_else(
                || {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in division",
                        vec![self.current_span()],
                    )
                },
            )?),
            (Data::Rat(l), Data::Rat(r)) if r.num() == 0 => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Rat(l),
                    Data::Rat(r),
                    "/",
                )));
            }
            (Data::Rat(l), Data::Rat(r)) => match l.checked_div(*r) {
                Ok(Some(q)) => Data::rat(q),
                Ok(None) => {
                    return Err(Trace::error(
                        "Arithmetic",
                        "Rational overflow in division",
                        vec![self.current_span()],
                    ))
                }
                Err(_) => unreachable!("zero checked above"),
            },
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot divide '{}' by '{}'", l.format_preview(256), r.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()?;
        Ok(Tick::Continue)
    }

    pub(super) fn rem(&mut self) -> Result<Tick, Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) if r == 0.0 => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Float(l),
                    Data::Float(r),
                    "%",
                )));
            }
            (Data::Float(l), Data::Float(r)) => Data::Float(math::rem_euclid(l, r)),
            (Data::Integer(l), Data::Integer(0)) => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Integer(l),
                    Data::Integer(0),
                    "%",
                )));
            }
            (Data::Integer(l), Data::Integer(r)) => {
                Data::Integer(l.checked_rem_euclid(r).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in remainder",
                        vec![self.current_span()],
                    )
                })?)
            }
            (Data::Rat(l), Data::Rat(r)) if r.num() == 0 => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Rat(l),
                    Data::Rat(r),
                    "%",
                )));
            }
            (Data::Rat(l), Data::Rat(r)) => match l.checked_rem_euclid(*r) {
                Ok(Some(rem)) => Data::rat(rem),
                Ok(None) => {
                    return Err(Trace::error(
                        "Arithmetic",
                        "Rational overflow in remainder",
                        vec![self.current_span()],
                    ))
                }
                Err(_) => unreachable!("zero checked above"),
            },
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot take remainder of '{}' by '{}'", l.format_preview(256), r.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()?;
        Ok(Tick::Continue)
    }

    pub(super) fn pow(&mut self) -> Result<Tick, Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(math::powf(l, r)),
            (Data::Integer(l), Data::Integer(r)) => {
                let exp = u32::try_from(r).map_err(|_| {
                    Trace::error(
                        "Arithmetic",
                        &format!("Invalid integer exponent '{}'", r),
                        vec![self.current_span()],
                    )
                })?;
                Data::Integer(l.checked_pow(exp).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in exponentiation",
                        vec![self.current_span()],
                    )
                })?)
            }
            (Data::Rat(l), Data::Rat(r)) => {
                if r.den() != 1 {
                    return Err(Trace::error(
                        "Arithmetic",
                        &format!(
                            "Rational exponent '{}' must be an exact integer (denominator 1)",
                            r
                        ),
                        vec![self.current_span()],
                    ));
                }
                let exp = i64::try_from(r.num()).map_err(|_| {
                    Trace::error(
                        "Arithmetic",
                        &format!("Rational exponent '{}' out of i64 range", r),
                        vec![self.current_span()],
                    )
                })?;
                if l.num() == 0 && exp < 0 {
                    self.next();
                    return Ok(Tick::Yield(Fiber::zero_div_condition(
                        Data::Rat(l),
                        Data::Rat(r),
                        "**",
                    )));
                }
                match l.checked_pow_i64(exp) {
                    Ok(Some(res)) => Data::rat(res),
                    Ok(None) => {
                        return Err(Trace::error(
                            "Arithmetic",
                            "Rational overflow in exponentiation",
                            vec![self.current_span()],
                        ))
                    }
                    Err(_) => unreachable!("zero checked above"),
                }
            }
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot raise '{}' to the power of '{}'", l.format_preview(256), r.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()?;
        Ok(Tick::Continue)
    }

    pub(super) fn equal(&mut self) -> Result<(), Trace> {
        let rhs = self.stack.pop_data();
        let lhs = self.stack.pop_data();
        let eq = self.eq_bounded(&lhs, &rhs)?;
        self.stack.push_data(Data::Boolean(eq));
        self.done()
    }

    pub(super) fn not_equal(&mut self) -> Result<(), Trace> {
        let rhs = self.stack.pop_data();
        let lhs = self.stack.pop_data();
        let neq = !self.eq_bounded(&lhs, &rhs)?;
        self.stack.push_data(Data::Boolean(neq));
        self.done()
    }

    pub(super) fn compare_numbers(
        &mut self,
        cmp_float: fn(f64, f64) -> bool,
        cmp_int: fn(i64, i64) -> bool,
        cmp_rat: fn(Rat, Rat) -> bool,
    ) -> Result<(), Trace> {
        let result = match (self.stack.peek_at(1), self.stack.peek_at(0)) {
            (Data::Float(l), Data::Float(r)) => cmp_float(*l, *r),
            (Data::Integer(l), Data::Integer(r)) => cmp_int(*l, *r),
            (Data::Rat(l), Data::Rat(r)) => cmp_rat(**l, **r),
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot compare '{}' and '{}'", l.format_preview(256), r.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.discard(1);
        self.stack.replace_top_data(Data::Boolean(result));
        self.done()
    }

    pub(super) fn less(&mut self) -> Result<(), Trace> {
        self.compare_numbers(|l, r| l < r, |l, r| l < r, |l, r| l < r)
    }

    pub(super) fn greater(&mut self) -> Result<(), Trace> {
        self.compare_numbers(|l, r| l > r, |l, r| l > r, |l, r| l > r)
    }

    pub(super) fn less_equal(&mut self) -> Result<(), Trace> {
        self.compare_numbers(|l, r| l <= r, |l, r| l <= r, |l, r| l <= r)
    }

    pub(super) fn greater_equal(&mut self) -> Result<(), Trace> {
        self.compare_numbers(|l, r| l >= r, |l, r| l >= r, |l, r| l >= r)
    }

    #[inline]
    pub(super) fn read_jump_target(&mut self) -> usize {
        let start = self.ip + 1;
        let bytes = &self.closure.lambda.code[start..start + 4];
        u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as usize
    }

    #[inline]
    pub(super) fn jump(&mut self) -> Result<(), Trace> {
        self.ip = self.read_jump_target();
        Ok(())
    }

    #[inline]
    pub(super) fn jump_if_false(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target();
        match self.stack.pop_data() {
            Data::Boolean(true) => {
                self.ip += 5;
                Ok(())
            }
            Data::Boolean(false) => {
                self.ip = target;
                Ok(())
            }
            other => Err(Trace::error(
                "Type",
                &format!(
                    "Condition in `if` expression must be a Boolean, found '{}'",
                    other.format_preview(256)
                ),
                vec![self.current_span()],
            )),
        }
    }

    #[inline]
    pub(super) fn try_un_data(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target();
        let expected = self.stack.pop_data();
        let actual = self.stack.pop_data();
        if self.eq_bounded(&actual, &expected)? {
            self.ip += 5;
        } else {
            self.ip = target;
        }
        Ok(())
    }

    #[inline]
    pub(super) fn try_un_label(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target();
        let kind = match self.stack.pop_data() {
            Data::Kind(name) => name,
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected label kind for TryUnLabel opcode, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };
        match self.stack.pop_data() {
            Data::Label(lbl) if lbl.0 == kind => {
                self.stack.push_data(lbl.into_parts().1);
                self.ip += 5;
            }
            _ => {
                self.ip = target;
            }
        }
        Ok(())
    }

    #[inline]
    pub(super) fn try_tuple_len(&mut self) -> Result<(), Trace> {
        let start = self.ip + 1;
        let expected_len = u32::from_le_bytes([
            self.closure.lambda.code[start],
            self.closure.lambda.code[start + 1],
            self.closure.lambda.code[start + 2],
            self.closure.lambda.code[start + 3],
        ]) as usize;
        let target = u32::from_le_bytes([
            self.closure.lambda.code[start + 4],
            self.closure.lambda.code[start + 5],
            self.closure.lambda.code[start + 6],
            self.closure.lambda.code[start + 7],
        ]) as usize;

        // Perceus borrowed read: only pop on mismatch.
        if matches!(self.stack.peek_data(), Data::Tuple(elems) if elems.len() == expected_len) {
            self.ip += 9;
        } else {
            self.stack.discard(1);
            self.ip = target;
        }
        Ok(())
    }

    pub(super) fn match_fail(&mut self) -> Result<Tick, Trace> {
        let unmatched = self.stack.pop_data();
        let rendered = unmatched
            .format_bounded(1024)
            .unwrap_or_else(|()| "<value truncated>".into());
        let message = format!(
            "Non-exhaustive match: value '{}' did not match any arm",
            rendered
        );
        let mut fields = BTreeMap::new();
        fields.insert("value".into(), unmatched);
        fields.insert("message".into(), Data::string(message));
        self.next();
        Ok(Tick::Yield(Effect::condition(Data::tuple(vec![
            Data::keyword("std/match-fail"),
            Data::record(fields),
        ]))))
    }

    #[inline]
    pub(super) fn list(&mut self) -> Result<(), Trace> {
        let count = self.next_number();
        self.charge_bytes(count.saturating_mul(core::mem::size_of::<Data>()))?;
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            items.push(self.stack.pop_data());
        }
        items.reverse();
        self.stack.push_data(Data::list(items));
        self.done()
    }

    pub(super) fn un_list(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        // Perceus borrowed read: inspect list directly on stack.
        let elem = match self.stack.peek_data() {
            Data::List(list) => {
                if index >= list.len() {
                    return Err(Trace::error(
                        "Indexing",
                        &format!(
                            "The list '{}' has length {}, so index {} is out of bounds",
                            self.stack.peek_data().format_preview(256),
                            list.len(),
                            index
                        ),
                        vec![self.current_span()],
                    ));
                }
                list[index].clone()
            }
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a list", other.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(elem);
        self.done()
    }

    pub(super) fn un_list_slice(&mut self) -> Result<(), Trace> {
        let start = self.next_number();
        // O(1) zero-copy slice advance via `ListSlice::slice_from`
        let tail = match self.stack.peek_data() {
            Data::List(list) => {
                if start > list.len() {
                    return Err(Trace::error(
                        "Pattern Matching",
                        &format!(
                            "The list '{}' has length {}, fewer than {} required elements",
                            self.stack.peek_data().format_preview(256),
                            list.len(),
                            start
                        ),
                        vec![self.current_span()],
                    ));
                }
                list.slice_from(start)
            }
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a list", other.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(Data::List(tail));
        self.done()
    }

    #[inline]
    pub(super) fn try_list_len(&mut self) -> Result<(), Trace> {
        let start = self.ip + 1;
        let expected_len = u32::from_le_bytes([
            self.closure.lambda.code[start],
            self.closure.lambda.code[start + 1],
            self.closure.lambda.code[start + 2],
            self.closure.lambda.code[start + 3],
        ]) as usize;
        let exact = self.closure.lambda.code[start + 4] != 0;
        let target = u32::from_le_bytes([
            self.closure.lambda.code[start + 5],
            self.closure.lambda.code[start + 6],
            self.closure.lambda.code[start + 7],
            self.closure.lambda.code[start + 8],
        ]) as usize;

        // Perceus borrowed read: check list length in place without bumping Arc refcount.
        let matched = matches!(
            self.stack.peek_data(),
            Data::List(items)
                if (exact && items.len() == expected_len)
                    || (!exact && items.len() >= expected_len)
        );
        if matched {
            self.ip += 10;
        } else {
            self.stack.discard(1);
            self.ip = target;
        }
        Ok(())
    }

    pub(super) fn record(&mut self) -> Result<(), Trace> {
        let count = self.next_number();
        self.charge_bytes(count.saturating_mul(core::mem::size_of::<Data>() + 32))?;
        let mut pairs = Vec::with_capacity(count);
        for _ in 0..count {
            let val = self.stack.pop_data();
            let key = match self.stack.pop_data() {
                Data::String(s) => s.into_string(),
                other => {
                    return Err(Trace::error(
                        "Bytecode",
                        &format!("Expected String record key, found '{}'", other.format_preview(128)),
                        vec![self.current_span()],
                    ))
                }
            };
            pairs.push((key, val));
        }
        pairs.reverse();
        self.stack.push_data(Data::record_from_pairs(pairs));
        self.done()
    }


    /// Functional record update (`{ ..base, k1: v1, ... }`).
    /// Expects stack `[..., k1, v1, ..., kn, vn, base_record]`. Mutates
    /// `base_record` in-place via `Arc::make_mut` when uniquely owned.
    pub(super) fn record_update(&mut self) -> Result<(), Trace> {
        let count = self.next_number();
        let mut map = match self.stack.pop_data() {
            Data::Record(map) => map,
            other => {
                return Err(Trace::error(
                    "Record",
                    &format!(
                        "Cannot spread non-record '{}' inside `{{ ..base, ... }}`",
                        other.format_preview(256)
                    ),
                    vec![self.current_span()],
                ))
            }
        };
        let mut pairs = Vec::with_capacity(count);
        for _ in 0..count {
            let val = self.stack.pop_data();
            let key = match self.stack.pop_data() {
                Data::String(s) => s.into_string(),
                other => {
                    return Err(Trace::error(
                        "Bytecode",
                        &format!("Expected String record key, found '{}'", other.format_preview(128)),
                        vec![self.current_span()],
                    ))
                }
            };
            pairs.push((key, val));
        }
        pairs.reverse();
        let needed = if Arc::strong_count(&map) == 1 {
            count
        } else {
            map.len().saturating_add(count)
        };
        self.charge_bytes(needed.saturating_mul(core::mem::size_of::<Data>() + 32))?;
        let target = Arc::make_mut(&mut map);
        for (k, v) in pairs {
            target.insert(k, v);
        }
        self.stack.push_data(Data::Record(map));
        self.done()
    }

    pub(super) fn field(&mut self) -> Result<Tick, Trace> {
        // Perceus borrowed read: read field directly off the stack before replacing.
        let found = match (self.stack.peek_at(1), self.stack.peek_at(0)) {
            (Data::Record(map), Data::String(key)) => map.get(key).cloned(),
            (other, Data::String(key)) => {
                return Err(Trace::error(
                    "Field",
                    &format!("Cannot access field `{}` on non-record '{}'", key, other.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
            (_, other) => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected String field name, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };
        if let Some(value) = found {
            self.stack.discard(1);
            self.stack.replace_top_data(value);
            self.done()?;
            Ok(Tick::Continue)
        } else {
            let key = match self.stack.pop_data() {
                Data::String(s) => s,
                _ => unreachable!(),
            };
            let record = self.stack.pop_data();
            let message = format!("Record has no field `{}`", key);
            let mut fields = BTreeMap::new();
            fields.insert("field".into(), Data::String(key));
            fields.insert("record".into(), record);
            fields.insert("message".into(), Data::string(message));
            self.next();
            Ok(Tick::Yield(Effect::condition(Data::tuple(vec![
                Data::keyword("std/missing-field"),
                Data::record(fields),
            ]))))
        }
    }

    pub(super) fn un_record(&mut self) -> Result<(), Trace> {
        // Perceus borrowed read: inspect record directly on the stack.
        let value = match (self.stack.peek_at(1), self.stack.peek_at(0)) {
            (Data::Record(map), Data::String(key)) => map.get(key).cloned().ok_or_else(|| {
                Trace::error(
                    "Pattern Matching",
                    &format!("Record does not contain required field `{}`", key),
                    vec![self.current_span()],
                )
            })?,
            (other, Data::String(_)) => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a record", other.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
            (_, other) => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected String field name, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.replace_top_data(value);
        self.done()
    }

    #[inline]
    pub(super) fn try_record_field(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target();
        // Perceus borrowed read: leave record untouched in place on stack.
        let found = match (self.stack.peek_at(1), self.stack.peek_at(0)) {
            (Data::Record(map), Data::String(key)) => map.get(key).cloned(),
            (_, Data::String(_)) => None,
            (_, other) => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected String field name, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };
        if let Some(val) = found {
            self.stack.replace_top_data(val);
            self.ip += 5;
        } else {
            self.stack.discard(1);
            self.ip = target;
        }
        Ok(())
    }

}
