use crate::{
    common::{Data, effect::Effect, Rat},
    compat::*,
    vm::{math, slot::Slot, trace::Trace},
};

use super::{
    step_stop_err, step_stop_overflow, step_stop_zero_div, Fiber, StepStop, Tick,
};

/// Static numeric comparison kind eliminating indirect function-pointer calls
/// in `compare_numbers` and `load_con_cmp_jump`.
#[derive(Clone, Copy)]
pub(super) enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    #[inline(always)]
    fn cmp_int(self, l: i64, r: i64) -> bool {
        match self {
            CmpOp::Lt => l < r,
            CmpOp::Le => l <= r,
            CmpOp::Gt => l > r,
            CmpOp::Ge => l >= r,
        }
    }

    #[inline(always)]
    fn cmp_float(self, l: f64, r: f64) -> bool {
        let ord = crate::common::cmp_f64_canonical(l, r);
        match self {
            CmpOp::Lt => ord.is_lt(),
            CmpOp::Le => ord.is_le(),
            CmpOp::Gt => ord.is_gt(),
            CmpOp::Ge => ord.is_ge(),
        }
    }

    #[inline(always)]
    fn cmp_rat(self, l: Rat, r: Rat) -> bool {
        match self {
            CmpOp::Lt => l < r,
            CmpOp::Le => l <= r,
            CmpOp::Gt => l > r,
            CmpOp::Ge => l >= r,
        }
    }
}

impl Fiber {
    /// Bounded iterative equality check (`Arc::ptr_eq` O(1) short-circuit,
    /// stack-safe, DAG-bomb resistant, and step-budget metered).
    #[inline]
    pub(super) fn eq_bounded(&mut self, lhs: &Data, rhs: &Data) -> Result<bool, Trace> {
        // `Data::cmp_bounded_with_work` measures `work` in structural nodes /
        // 32-byte leaf chunks, whereas `charge_work_steps` debits `units / 64`
        // (1 step per 64 bytes). Scale `work` by 32 so unshared string/bytes
        // equality charges the same 1 step per 64 bytes as `strings.rs`, and
        // cap traversal directly at `2 * remaining_steps + 64` work units.
        let limit = self
            .remaining_step_budget()
            .map(|b| b.saturating_mul(2).saturating_add(64))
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
            self.charge_work_steps(work.saturating_mul(32))?;
        }
        Ok(ord == core::cmp::Ordering::Equal)
    }

    #[inline]
    pub(super) fn tuple(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        self.charge_bytes(index.saturating_mul(core::mem::size_of::<Data>()))?;
        let mut items = Vec::with_capacity(index);
        for _ in 0..index {
            items.push(self.stack.pop_data())
        }

        items.reverse();
        self.stack.push_data(Data::tuple(items));
        self.ip += 3;
        Ok(())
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
        let index = self.read_u16(self.ip + 1)? as usize;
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
        self.ip += 3;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn arithmetic_overflow_condition(op: &str, message: &str) -> Effect {
        let mut fields = BTreeMap::new();
        fields.insert("op".into(), Data::String(op.into()));
        fields.insert("message".into(), Data::String(message.into()));
        Effect::condition(Data::tuple(vec![
            Data::keyword("std/arithmetic-overflow"),
            Data::record(fields),
        ]))
    }

    #[inline(never)]
    fn add_slow(
        &mut self,
        left: Data,
        right: Data,
        ip_advance: usize,
    ) -> Result<(), Box<StepStop>> {
        let res = match (left, right) {
            (Data::Integer(l), Data::Integer(r)) => match l.checked_add(r) {
                Some(v) => Data::Integer(v),
                None => {
                    self.ip += ip_advance;
                    return Err(step_stop_overflow("+", "Integer overflow in addition"));
                }
            },
            (Data::Float(l), Data::Float(r)) => Data::Float(l + r),
            (Data::Rat(l), Data::Rat(r)) => match l.checked_add(*r) {
                Some(v) => Data::rat(v),
                None => {
                    self.ip += ip_advance;
                    return Err(step_stop_overflow(
                        "+",
                        "Rational overflow in addition (exact `Rat` denominator exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                    ));
                }
            },
            (l, r) => {
                return Err(step_stop_err(Trace::error(
                    "Type",
                    &format!(
                        "Cannot add '{}' and '{}' (expected Int, Float, or Rat)",
                        l.format_preview(256),
                        r.format_preview(256)
                    ),
                    vec![self.current_span()],
                )));
            }
        };
        self.stack.push_data(res);
        self.ip += ip_advance;
        Ok(())
    }

    #[inline]
    pub(super) fn add(&mut self) -> Result<(), Box<StepStop>> {
        let len = self.stack.stack.len();
        if len >= 2 {
            if let (Slot::Data(Data::Integer(l)), Slot::Data(Data::Integer(r))) =
                (&self.stack.stack[len - 2], &self.stack.stack[len - 1])
            {
                let (lv, rv) = (*l, *r);
                if let Some(res) = lv.checked_add(rv) {
                    self.stack.stack.pop();
                    if let Slot::Data(Data::Integer(dst)) = &mut self.stack.stack[len - 2] {
                        *dst = res;
                    }
                    self.ip += 1;
                    return Ok(());
                }
                self.stack.stack.pop();
                self.stack.stack.pop();
                self.ip += 1;
                return Err(step_stop_overflow("+", "Integer overflow in addition"));
            }
        }
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        self.add_slow(left, right, 1)
    }

    #[inline]
    pub(super) fn concat_values(&mut self, left: Data, right: Data) -> Result<Data, Trace> {
        match (left, right) {
            (Data::String(mut l), Data::String(r)) => {
                // Functional-but-in-place CoW: appends in-place when `l` is
                // uniquely owned (`Opcode::Move`).
                let needed = l.push_str_heap_delta(r.len());
                if needed > 0 {
                    self.charge_work_steps(needed)?;
                    self.charge_bytes(needed)?;
                } else {
                    self.charge_work_steps(r.len())?;
                }
                l.push_str(r.as_str());
                Ok(Data::String(l))
            }
            (l, r) => Err(Trace::error(
                "Type",
                &format!(
                    "Cannot concatenate '{}' and '{}' with `~` (expected String and String)",
                    l.format_preview(256),
                    r.format_preview(256)
                ),
                vec![self.current_span()],
            )),
        }
    }

    pub(super) fn concat(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = self.concat_values(left, right)?;
        self.stack.push_data(result);
        self.done()
    }

    #[inline]
    pub(super) fn seq_concat_values(&mut self, left: Data, right: Data) -> Result<Data, Trace> {
        match (left, right) {
            (Data::Bytes(mut l), Data::Bytes(r)) => {
                let needed = if l.is_unique_owned() {
                    r.len()
                } else {
                    l.len().saturating_add(r.len())
                };
                self.charge_work_steps(needed)?;
                self.charge_bytes(needed)?;
                l.make_mut().extend_from_slice(&r);
                Ok(Data::Bytes(l))
            }
            (Data::List(mut l), Data::List(r)) => {
                // Functional-but-in-place CoW: appends in-place when `l` is
                // uniquely owned and non-sliced (enabled by static `Opcode::Move`)
                // and moves RHS elements without cloning when `r` is also uniquely owned.
                let needed_elems = if l.is_unique_owned() {
                    r.len()
                } else {
                    l.len().saturating_add(r.len())
                };
                self.charge_work_steps(needed_elems)?;
                self.charge_bytes(needed_elems.saturating_mul(core::mem::size_of::<Data>()))?;
                l.extend_owned(r);
                Ok(Data::List(l))
            }
            (l, r) => Err(Trace::error(
                "Type",
                &format!(
                    "Cannot concatenate '{}' and '{}' with `++` (expected matching lists or Bytes)",
                    l.format_preview(256),
                    r.format_preview(256)
                ),
                vec![self.current_span()],
            )),
        }
    }

    pub(super) fn seq_concat(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = self.seq_concat_values(left, right)?;
        self.stack.push_data(result);
        self.done()
    }

    #[inline(never)]
    fn sub_slow(
        &mut self,
        left: Data,
        right: Data,
        ip_advance: usize,
    ) -> Result<(), Box<StepStop>> {
        let res = match (left, right) {
            (Data::Integer(l), Data::Integer(r)) => match l.checked_sub(r) {
                Some(v) => Data::Integer(v),
                None => {
                    self.ip += ip_advance;
                    return Err(step_stop_overflow("-", "Integer overflow in subtraction"));
                }
            },
            (Data::Float(l), Data::Float(r)) => Data::Float(l - r),
            (Data::Rat(l), Data::Rat(r)) => match l.checked_sub(*r) {
                Some(v) => Data::rat(v),
                None => {
                    self.ip += ip_advance;
                    return Err(step_stop_overflow(
                        "-",
                        "Rational overflow in subtraction (exact `Rat` denominator exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                    ));
                }
            },
            (l, r) => {
                return Err(step_stop_err(Trace::error(
                    "Type",
                    &format!(
                        "Cannot subtract '{}' from '{}'",
                        r.format_preview(256),
                        l.format_preview(256)
                    ),
                    vec![self.current_span()],
                )));
            }
        };
        self.stack.push_data(res);
        self.ip += ip_advance;
        Ok(())
    }

    #[inline]
    pub(super) fn sub(&mut self) -> Result<(), Box<StepStop>> {
        let len = self.stack.stack.len();
        if len >= 2 {
            if let (Slot::Data(Data::Integer(l)), Slot::Data(Data::Integer(r))) =
                (&self.stack.stack[len - 2], &self.stack.stack[len - 1])
            {
                let (lv, rv) = (*l, *r);
                if let Some(res) = lv.checked_sub(rv) {
                    self.stack.stack.pop();
                    if let Slot::Data(Data::Integer(dst)) = &mut self.stack.stack[len - 2] {
                        *dst = res;
                    }
                    self.ip += 1;
                    return Ok(());
                }
                self.stack.stack.pop();
                self.stack.stack.pop();
                self.ip += 1;
                return Err(step_stop_overflow("-", "Integer overflow in subtraction"));
            }
        }
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        self.sub_slow(left, right, 1)
    }

    #[inline(never)]
    pub(super) fn neg(&mut self) -> Result<(), Box<StepStop>> {
        let value = self.stack.pop_data();
        let result = match value {
            Data::Float(n) => Data::Float(-n),
            Data::Integer(n) => match n.checked_neg() {
                Some(v) => Data::Integer(v),
                None => {
                    self.next();
                    return Err(step_stop_overflow("-", "Integer overflow in negation"));
                }
            },
            Data::Rat(r) => match r.checked_neg() {
                Some(v) => Data::rat(v),
                None => {
                    self.next();
                    return Err(step_stop_overflow(
                        "-",
                        "Rational overflow in negation (exact `Rat` value exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                    ));
                }
            },
            other => {
                return Err(step_stop_err(Trace::error(
                    "Type",
                    &format!("Cannot negate '{}'", other.format_preview(256)),
                    vec![self.current_span()],
                )));
            }
        };
        self.stack.push_data(result);
        self.next();
        Ok(())
    }

    #[inline(never)]
    fn mul_slow(&mut self) -> Result<(), Box<StepStop>> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(l * r),
            (Data::Integer(l), Data::Integer(r)) => match l.checked_mul(r) {
                Some(v) => Data::Integer(v),
                None => {
                    self.next();
                    return Err(step_stop_overflow("*", "Integer overflow in multiplication"));
                }
            },
            (Data::Rat(l), Data::Rat(r)) => match l.checked_mul(*r) {
                Some(v) => Data::rat(v),
                None => {
                    self.next();
                    return Err(step_stop_overflow(
                        "*",
                        "Rational overflow in multiplication (exact `Rat` denominator exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                    ));
                }
            },
            (l, r) => {
                return Err(step_stop_err(Trace::error(
                    "Type",
                    &format!(
                        "Cannot multiply '{}' and '{}'",
                        l.format_preview(256),
                        r.format_preview(256)
                    ),
                    vec![self.current_span()],
                )));
            }
        };
        self.stack.push_data(result);
        self.next();
        Ok(())
    }

    #[inline]
    pub(super) fn mul(&mut self) -> Result<(), Box<StepStop>> {
        let len = self.stack.stack.len();
        if len >= 2 {
            if let (Slot::Data(Data::Integer(l)), Slot::Data(Data::Integer(r))) =
                (&self.stack.stack[len - 2], &self.stack.stack[len - 1])
            {
                let (lv, rv) = (*l, *r);
                if let Some(res) = lv.checked_mul(rv) {
                    self.stack.stack.pop();
                    if let Slot::Data(Data::Integer(dst)) = &mut self.stack.stack[len - 2] {
                        *dst = res;
                    }
                    self.ip += 1;
                    return Ok(());
                }
                self.stack.stack.pop();
                self.stack.stack.pop();
                self.ip += 1;
                return Err(step_stop_overflow("*", "Integer overflow in multiplication"));
            }
        }
        self.mul_slow()
    }

    pub(super) fn zero_div_condition(dividend: Data, divisor: Data, op: &str) -> Effect {
        let mut fields = BTreeMap::new();
        fields.insert("dividend".into(), dividend);
        fields.insert("divisor".into(), divisor);
        fields.insert("op".into(), Data::String(op.into()));
        fields.insert(
            "message".into(),
            Data::String(
                if matches!(op, "mod" | "rem" | "rem-euclid" | "u64-rem") {
                    "Division by zero in remainder".into()
                } else {
                    "Division by zero".into()
                },
            ),
        );
        Effect::condition(Data::tuple(vec![
            Data::keyword("std/zero-div"),
            Data::record(fields),
        ]))
    }

    #[inline(never)]
    pub(super) fn div(&mut self) -> Result<(), Box<StepStop>> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) if r == 0.0 => {
                self.next();
                return Err(step_stop_zero_div(Data::Float(l), Data::Float(r), "/"));
            }
            (Data::Float(l), Data::Float(r)) => Data::Float(l / r),
            (Data::Integer(l), Data::Integer(0)) => {
                self.next();
                return Err(step_stop_zero_div(Data::Integer(l), Data::Integer(0), "/"));
            }
            (Data::Integer(l), Data::Integer(r)) => match l.checked_div(r) {
                Some(v) => Data::Integer(v),
                None => {
                    self.next();
                    return Err(step_stop_overflow("/", "Integer overflow in division"));
                }
            },
            (Data::Rat(l), Data::Rat(r)) if r.num() == 0 => {
                self.next();
                return Err(step_stop_zero_div(Data::Rat(l), Data::Rat(r), "/"));
            }
            (Data::Rat(l), Data::Rat(r)) => match l.checked_div(*r) {
                Ok(Some(q)) => Data::rat(q),
                Ok(None) => {
                    self.next();
                    return Err(step_stop_overflow(
                        "/",
                        "Rational overflow in division (exact `Rat` denominator exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                    ));
                }
                Err(_) => unreachable!("zero checked above"),
            },
            (l, r) => {
                return Err(step_stop_err(Trace::error(
                    "Type",
                    &format!(
                        "Cannot divide '{}' by '{}'",
                        l.format_preview(256),
                        r.format_preview(256)
                    ),
                    vec![self.current_span()],
                )));
            }
        };
        self.stack.push_data(result);
        self.next();
        Ok(())
    }

    #[inline(never)]
    pub(super) fn rem(&mut self) -> Result<(), Box<StepStop>> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) if r == 0.0 => {
                self.next();
                return Err(step_stop_zero_div(Data::Float(l), Data::Float(r), "rem"));
            }
            (Data::Float(l), Data::Float(r)) => Data::Float(l % r),
            (Data::Integer(l), Data::Integer(0)) => {
                self.next();
                return Err(step_stop_zero_div(
                    Data::Integer(l),
                    Data::Integer(0),
                    "rem",
                ));
            }
            (Data::Integer(l), Data::Integer(r)) => match l.checked_rem(r) {
                Some(v) => Data::Integer(v),
                None => {
                    self.next();
                    return Err(step_stop_overflow("rem", "Integer overflow in remainder"));
                }
            },
            (Data::Rat(l), Data::Rat(r)) if r.num() == 0 => {
                self.next();
                return Err(step_stop_zero_div(Data::Rat(l), Data::Rat(r), "rem"));
            }
            (Data::Rat(l), Data::Rat(r)) => match l.checked_rem(*r) {
                Ok(Some(rem)) => Data::rat(rem),
                Ok(None) => {
                    self.next();
                    return Err(step_stop_overflow(
                        "rem",
                        "Rational overflow in remainder (exact `Rat` denominator exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                    ));
                }
                Err(_) => unreachable!("zero checked above"),
            },
            (l, r) => {
                return Err(step_stop_err(Trace::error(
                    "Type",
                    &format!(
                        "Cannot take remainder of '{}' by '{}'",
                        l.format_preview(256),
                        r.format_preview(256)
                    ),
                    vec![self.current_span()],
                )));
            }
        };
        self.stack.push_data(result);
        self.next();
        Ok(())
    }

    #[inline(never)]
    pub(super) fn pow(&mut self) -> Result<(), Box<StepStop>> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(math::powf(l, r)),
            (Data::Integer(l), Data::Integer(r)) => {
                if r < 0 {
                    return Err(step_stop_err(Trace::error(
                        "Arithmetic",
                        &format!("Invalid integer exponent '{}'", r),
                        vec![self.current_span()],
                    )));
                }
                match u32::try_from(r) {
                    Ok(exp) => match l.checked_pow(exp) {
                        Some(v) => Data::Integer(v),
                        None => {
                            self.next();
                            return Err(step_stop_overflow(
                                "**",
                                "Integer overflow in exponentiation",
                            ));
                        }
                    },
                    Err(_) => match l {
                        0 => Data::Integer(0),
                        1 => Data::Integer(1),
                        -1 => Data::Integer(if (r & 1) == 0 { 1 } else { -1 }),
                        _ => {
                            self.next();
                            return Err(step_stop_overflow(
                                "**",
                                "Integer overflow in exponentiation",
                            ));
                        }
                    },
                }
            }
            (Data::Rat(l), Data::Rat(r)) => {
                if r.den() != 1 {
                    return Err(step_stop_err(Trace::error(
                        "Arithmetic",
                        &format!(
                            "Rational exponent '{}' must be an exact integer (denominator 1)",
                            r
                        ),
                        vec![self.current_span()],
                    )));
                }
                if l.num() == 0 && r.num() < 0 {
                    self.next();
                    return Err(step_stop_zero_div(Data::Rat(l), Data::Rat(r), "**"));
                }
                match i64::try_from(r.num()) {
                    Ok(exp) => match l.checked_pow_i64(exp) {
                        Ok(Some(res)) => Data::rat(res),
                        Ok(None) => {
                            self.next();
                            return Err(step_stop_overflow(
                                "**",
                                "Rational overflow in exponentiation (exact `Rat` denominator exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                            ));
                        }
                        Err(_) => unreachable!("zero checked above"),
                    },
                    Err(_) => {
                        if l.num() == 0 {
                            Data::rat(Rat::from_int(0))
                        } else if *l == Rat::from_int(1) {
                            Data::rat(Rat::from_int(1))
                        } else if *l == Rat::from_int(-1) {
                            Data::rat(Rat::from_int(if (r.num() & 1) == 0 { 1 } else { -1 }))
                        } else {
                            self.next();
                            return Err(step_stop_overflow(
                                "**",
                                "Rational overflow in exponentiation (exact `Rat` denominator exceeded 128-bit precision; annotate values as `:: Float` or use scientific notation like `0.0e0` for floating-point arithmetic)",
                            ));
                        }
                    }
                }
            }
            (l, r) => {
                return Err(step_stop_err(Trace::error(
                    "Type",
                    &format!(
                        "Cannot raise '{}' to the power of '{}'",
                        l.format_preview(256),
                        r.format_preview(256)
                    ),
                    vec![self.current_span()],
                )));
            }
        };
        self.stack.push_data(result);
        self.next();
        Ok(())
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

    #[inline(always)]
    pub(super) fn compare_numbers(&mut self, op: CmpOp) -> Result<(), Trace> {
        let result = match (self.stack.peek_at(1), self.stack.peek_at(0)) {
            (Data::Integer(l), Data::Integer(r)) => op.cmp_int(*l, *r),
            (Data::Float(l), Data::Float(r)) => op.cmp_float(*l, *r),
            (Data::Rat(l), Data::Rat(r)) => op.cmp_rat(**l, **r),
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!(
                        "Cannot compare '{}' and '{}'",
                        l.format_preview(256),
                        r.format_preview(256)
                    ),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.discard(1);
        self.stack.replace_top_data(Data::Boolean(result));
        self.done()
    }

    #[inline]
    pub(super) fn less(&mut self) -> Result<(), Trace> {
        self.compare_numbers(CmpOp::Lt)
    }

    #[inline]
    pub(super) fn greater(&mut self) -> Result<(), Trace> {
        self.compare_numbers(CmpOp::Gt)
    }

    #[inline]
    pub(super) fn less_equal(&mut self) -> Result<(), Trace> {
        self.compare_numbers(CmpOp::Le)
    }

    #[inline]
    pub(super) fn greater_equal(&mut self) -> Result<(), Trace> {
        self.compare_numbers(CmpOp::Ge)
    }

    #[inline]
    pub(super) fn read_jump_target(&self) -> Result<usize, Trace> {
        Ok(self.read_u32(self.ip + 1)? as usize)
    }

    #[inline]
    pub(super) fn jump(&mut self) -> Result<(), Trace> {
        self.ip = self.read_jump_target()?;
        Ok(())
    }

    #[inline]
    pub(super) fn jump_if_false(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target()?;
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
        let target = self.read_jump_target()?;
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
        let target = self.read_jump_target()?;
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
        let expected_len = self.read_u16(self.ip + 1)? as usize;
        let target = self.read_u32(self.ip + 3)? as usize;

        // Perceus borrowed read: only pop on mismatch.
        if matches!(self.stack.peek_data(), Data::Tuple(elems) if elems.len() == expected_len) {
            self.ip += 7;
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
        let count = self.read_u16(self.ip + 1)? as usize;
        self.charge_bytes(count.saturating_mul(core::mem::size_of::<Data>()))?;
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            items.push(self.stack.pop_data());
        }
        items.reverse();
        self.stack.push_data(Data::list(items));
        self.ip += 3;
        Ok(())
    }

    pub(super) fn un_list(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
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
        self.ip += 3;
        Ok(())
    }

    pub(super) fn un_list_slice(&mut self) -> Result<(), Trace> {
        let start = self.read_u16(self.ip + 1)? as usize;
        // O(1) zero-copy slice advance via `ListSlice::slice_from_with_alloc`
        let desc_bytes = match self.stack.peek_data() {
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
                list.slice_from_alloc_cost(start)
            }
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a list", other.format_preview(256)),
                    vec![self.current_span()],
                ))
            }
        };
        if desc_bytes > 0 {
            self.charge_bytes(desc_bytes)?;
        }
        let Data::List(list) = self.stack.peek_data() else {
            unreachable!("checked Data::List above");
        };
        let (tail, actual_bytes) = list.slice_from_with_alloc(start);
        debug_assert_eq!(desc_bytes, actual_bytes);
        self.stack.push_data(Data::List(tail));
        self.ip += 3;
        Ok(())
    }

    #[inline]
    pub(super) fn try_list_len(&mut self) -> Result<(), Trace> {
        let expected_len = self.read_u16(self.ip + 1)? as usize;
        let exact = self.read_u8(self.ip + 3)? != 0;
        let target = self.read_u32(self.ip + 4)? as usize;

        // Perceus borrowed read: check list length in place without bumping Arc refcount.
        let matched = matches!(
            self.stack.peek_data(),
            Data::List(items)
                if (exact && items.len() == expected_len)
                    || (!exact && items.len() >= expected_len)
        );
        if matched {
            self.ip += 8;
        } else {
            self.stack.discard(1);
            self.ip = target;
        }
        Ok(())
    }

    pub(super) fn record(&mut self) -> Result<(), Trace> {
        let count = self.read_u16(self.ip + 1)? as usize;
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
        self.ip += 3;
        Ok(())
    }

    /// Functional record update (`{ ..base, k1: v1, ... }`).
    /// Expects stack `[..., k1, v1, ..., kn, vn, base_record]`. Mutates
    /// `base_record` in-place via `Arc::make_mut` when uniquely owned.
    pub(super) fn record_update(&mut self) -> Result<(), Trace> {
        let count = self.read_u16(self.ip + 1)? as usize;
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
        if count == 1 {
            let val = self.stack.pop_data();
            let key = match self.stack.pop_data() {
                Data::String(s) => s,
                other => {
                    return Err(Trace::error(
                        "Bytecode",
                        &format!(
                            "Expected String record key, found '{}'",
                            other.format_preview(128)
                        ),
                        vec![self.current_span()],
                    ))
                }
            };
            let needed = if Arc::strong_count(&map) == 1 {
                if map.contains_key(key.as_str()) {
                    0
                } else if map.len() == crate::common::SMALL_RECORD_LIMIT {
                    map.len().saturating_add(1)
                } else {
                    1
                }
            } else {
                map.len().saturating_add(1)
            };
            if needed > 0 {
                self.charge_bytes(needed.saturating_mul(core::mem::size_of::<Data>() + 32))?;
            }
            Arc::make_mut(&mut map).insert_str(key.as_str(), val);
            self.stack.push_data(Data::Record(map));
            self.ip += 3;
            return Ok(());
        }
        if count <= 4 {
            return self.record_update_small(map, count);
        }
        let mut pairs = Vec::with_capacity(count);
        for _ in 0..count {
            let val = self.stack.pop_data();
            let key = match self.stack.pop_data() {
                Data::String(s) => s,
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
            let new_keys = pairs
                .iter()
                .filter(|(k, _)| !map.contains_key(k.as_str()))
                .count();
            if new_keys == 0 {
                0
            } else if map.len() <= crate::common::SMALL_RECORD_LIMIT
                && map.len().saturating_add(new_keys) > crate::common::SMALL_RECORD_LIMIT
            {
                map.len().saturating_add(new_keys)
            } else {
                new_keys
            }
        } else {
            map.len().saturating_add(count)
        };
        if needed > 0 {
            self.charge_bytes(needed.saturating_mul(core::mem::size_of::<Data>() + 32))?;
        }
        let target = Arc::make_mut(&mut map);
        for (k, v) in pairs {
            target.insert_str(k.as_str(), v);
        }
        self.stack.push_data(Data::Record(map));
        self.ip += 3;
        Ok(())
    }

    fn record_update_small(
        &mut self,
        mut map: Arc<crate::common::RecordData>,
        count: usize,
    ) -> Result<(), Trace> {
        let mut stack_pairs: [Option<(crate::common::SharedString, Data)>; 4] =
            [None, None, None, None];
        for idx in (0..count).rev() {
            let val = self.stack.pop_data();
            let key = match self.stack.pop_data() {
                Data::String(s) => s,
                other => {
                    return Err(Trace::error(
                        "Bytecode",
                        &format!(
                            "Expected String record key, found '{}'",
                            other.format_preview(128)
                        ),
                        vec![self.current_span()],
                    ))
                }
            };
            stack_pairs[idx] = Some((key, val));
        }
        let needed = if Arc::strong_count(&map) == 1 {
            let mut new_keys = 0usize;
            for (k, _) in stack_pairs[..count].iter().flatten() {
                if !map.contains_key(k.as_str()) {
                    new_keys += 1;
                }
            }
            if new_keys == 0 {
                0
            } else if map.len() <= crate::common::SMALL_RECORD_LIMIT
                && map.len().saturating_add(new_keys) > crate::common::SMALL_RECORD_LIMIT
            {
                map.len().saturating_add(new_keys)
            } else {
                new_keys
            }
        } else {
            map.len().saturating_add(count)
        };
        if needed > 0 {
            self.charge_bytes(needed.saturating_mul(core::mem::size_of::<Data>() + 32))?;
        }
        let target = Arc::make_mut(&mut map);
        for slot in &mut stack_pairs[..count] {
            if let Some((k, v)) = slot.take() {
                target.insert_str(k.as_str(), v);
            }
        }
        self.stack.push_data(Data::Record(map));
        self.ip += 3;
        Ok(())
    }

    fn missing_field_condition(key: crate::common::SharedString, record: Data) -> Effect {
        let message = format!("Record has no field `{}`", key);
        let mut fields = BTreeMap::new();
        fields.insert("field".into(), Data::String(key));
        fields.insert("record".into(), record);
        fields.insert("message".into(), Data::string(message));
        Effect::condition(Data::tuple(vec![
            Data::keyword("std/missing-field"),
            Data::record(fields),
        ]))
    }

    #[inline(always)]
    fn field_key_const(
        &self,
        key_con: usize,
        op: &str,
    ) -> Result<&crate::common::SharedString, Trace> {
        match self.const_at(key_con)? {
            Data::String(s) => Ok(s),
            other => Err(Trace::error(
                "Bytecode",
                &format!(
                    "Expected String field name constant for {}, found '{}'",
                    op,
                    other.format_preview(128)
                ),
                vec![self.current_span()],
            )),
        }
    }

    fn non_record_field_err(&self, key: &str, other: &Data) -> Trace {
        Trace::error(
            "Field",
            &format!(
                "Cannot access field `{}` on non-record '{}'",
                key,
                other.format_preview(256)
            ),
            vec![self.current_span()],
        )
    }

    fn tuple_field_at(&self, elems: &[Data], key: &str) -> Result<Data, Trace> {
        if let Ok(idx) = key.parse::<usize>() {
            elems.get(idx).cloned().ok_or_else(|| {
                Trace::error(
                    "Field",
                    &format!(
                        "Tuple index `.{}` is out of bounds for {}-element tuple",
                        idx,
                        elems.len()
                    ),
                    vec![self.current_span()],
                )
            })
        } else {
            Err(Trace::error(
                "Field",
                &format!(
                    "Cannot access field `{}` on tuple (use numeric index like `.0`)",
                    key
                ),
                vec![self.current_span()],
            ))
        }
    }

    fn finish_local_record_field(
        &mut self,
        local: usize,
        slot: Option<usize>,
        key: crate::common::SharedString,
        width: usize,
    ) -> Result<Tick, Trace> {
        let rec_val = self.load_local_val(local)?;
        match rec_val {
            Data::Record(ref map) => {
                let val = match slot {
                    Some(s) => map.get_at_guarded(s, key.as_str()).cloned(),
                    None => map.get(key.as_str()).cloned(),
                };
                if let Some(val) = val {
                    self.stack.push_data(val);
                    self.ip += width;
                    Ok(Tick::Continue)
                } else {
                    self.ip += width;
                    Ok(Tick::Yield(Self::missing_field_condition(key, rec_val)))
                }
            }
            other => Err(self.non_record_field_err(key.as_str(), &other)),
        }
    }

    pub(super) fn field(&mut self) -> Result<Tick, Trace> {
        // Perceus borrowed read: read field directly off the stack before replacing.
        let found = match (self.stack.peek_at(1), self.stack.peek_at(0)) {
            (Data::Record(map), Data::String(key)) => map.get(key).cloned(),
            (Data::Tuple(elems), Data::String(key)) => {
                Some(self.tuple_field_at(elems, key.as_str())?)
            }
            (other, Data::String(key)) => return Err(self.non_record_field_err(key.as_str(), other)),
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
            self.next();
            Ok(Tick::Yield(Self::missing_field_condition(key, record)))
        }
    }

    /// Guarded O(1) static record field access (`FieldAt <slot: u16> <key_con: u16>`).
    #[inline]
    pub(super) fn field_at(&mut self) -> Result<Tick, Trace> {
        let slot = self.read_u16(self.ip + 1)? as usize;
        let key_con = self.read_u16(self.ip + 3)? as usize;
        let key = self.field_key_const(key_con, "FieldAt")?;
        let found = match self.stack.peek_data() {
            Data::Record(map) => map.get_at_guarded(slot, key.as_str()).cloned(),
            other => return Err(self.non_record_field_err(key.as_str(), other)),
        };
        if let Some(value) = found {
            self.stack.replace_top_data(value);
            self.ip += 5;
            Ok(Tick::Continue)
        } else {
            let key_owned = key.clone();
            let record = self.stack.pop_data();
            self.ip += 5;
            Ok(Tick::Yield(Self::missing_field_condition(key_owned, record)))
        }
    }

    /// Superinstruction: `Load local; Con key_con; Field` (`<local: u16> <key_con: u16>`).
    #[inline]
    pub(super) fn load_field(&mut self) -> Result<Tick, Trace> {
        let local = self.read_u16(self.ip + 1)? as usize;
        let key_con = self.read_u16(self.ip + 3)? as usize;
        let key = self.field_key_const(key_con, "LoadField")?;
        // Perceus borrowed-read fast path: inspect inline local record/tuple without cloning `Arc`.
        match self.stack.get_local_slot(local) {
            Some(Slot::Data(Data::Record(map))) => {
                if let Some(val) = map.get(key.as_str()).cloned() {
                    self.stack.push_data(val);
                    self.ip += 5;
                    return Ok(Tick::Continue);
                }
            }
            Some(Slot::Data(Data::Tuple(elems))) => {
                if let Ok(idx) = key.as_str().parse::<usize>() {
                    if let Some(val) = elems.get(idx).cloned() {
                        self.stack.push_data(val);
                        self.ip += 5;
                        return Ok(Tick::Continue);
                    }
                }
            }
            _ => {}
        }
        let key_owned = key.clone();
        let rec_val = self.load_local_val(local)?;
        match rec_val {
            Data::Record(ref map) => {
                if let Some(val) = map.get(key_owned.as_str()).cloned() {
                    self.stack.push_data(val);
                    self.ip += 5;
                    Ok(Tick::Continue)
                } else {
                    self.ip += 5;
                    Ok(Tick::Yield(Self::missing_field_condition(key_owned, rec_val)))
                }
            }
            Data::Tuple(ref elems) => {
                let val = self.tuple_field_at(elems, key_owned.as_str())?;
                self.stack.push_data(val);
                self.ip += 5;
                Ok(Tick::Continue)
            }
            other => Err(self.non_record_field_err(key_owned.as_str(), &other)),
        }
    }

    /// Superinstruction: `Load local; FieldAt(slot, key_con)`
    /// (`<local: u16> <slot: u16> <key_con: u16>`).
    #[inline]
    pub(super) fn load_field_at(&mut self) -> Result<Tick, Trace> {
        let local = self.read_u16(self.ip + 1)? as usize;
        let slot = self.read_u16(self.ip + 3)? as usize;
        let key_con = self.read_u16(self.ip + 5)? as usize;
        let key = self.field_key_const(key_con, "LoadFieldAt")?;
        // Perceus borrowed-read fast path: zero Arc refcount traffic on hit.
        if let Some(Slot::Data(Data::Record(map))) = self.stack.get_local_slot(local) {
            if let Some(val) = map.get_at_guarded(slot, key.as_str()).cloned() {
                self.stack.push_data(val);
                self.ip += 7;
                return Ok(Tick::Continue);
            }
        }
        let key_owned = key.clone();
        self.finish_local_record_field(local, Some(slot), key_owned, 7)
    }

    #[inline]
    fn take_local_field(
        &mut self,
        local: usize,
        slot: Option<usize>,
        key_con: usize,
        width: usize,
        op: &str,
    ) -> Result<Tick, Trace> {
        let key = match self.closure.lambda.constants.get(key_con) {
            Some(Data::String(s)) => s,
            Some(other) => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!(
                        "Expected String field name constant for {}, found '{}'",
                        op,
                        other.format_preview(128)
                    ),
                    vec![self.current_span()],
                ))
            }
            None => return Err(self.bytecode_err("Constant index out of bounds")),
        };
        if let Some(Slot::Data(Data::Record(map))) = self.stack.get_local_slot_mut(local) {
            let taken = if let Some(rec) = Arc::get_mut(map) {
                let entry = match slot {
                    Some(s) => rec.get_mut_at_guarded(s, key.as_str()),
                    None => rec.get_mut(key.as_str()),
                };
                entry.map(|e| core::mem::replace(e, Data::Unit))
            } else {
                match slot {
                    Some(s) => map.get_at_guarded(s, key.as_str()).cloned(),
                    None => map.get(key.as_str()).cloned(),
                }
            };
            if let Some(val) = taken {
                self.stack.push_data(val);
                self.ip += width;
                return Ok(Tick::Continue);
            }
        }
        let key_owned = key.clone();
        self.finish_local_record_field(local, slot, key_owned, width)
    }

    /// Vaporized field move for dead-local record updates
    /// (`TakeField <local: u16> <key_con: u16>`): moves the field out in place
    /// (replacing it with `Data::Unit`) when the record is uniquely owned,
    /// falling back to cloning when aliased.
    #[inline]
    pub(super) fn take_field(&mut self) -> Result<Tick, Trace> {
        let local = self.read_u16(self.ip + 1)? as usize;
        let key_con = self.read_u16(self.ip + 3)? as usize;
        self.take_local_field(local, None, key_con, 5, "TakeField")
    }

    /// Guarded O(1) vaporized field move (`TakeFieldAt <local: u16> <slot: u16> <key_con: u16>`).
    #[inline]
    pub(super) fn take_field_at(&mut self) -> Result<Tick, Trace> {
        let local = self.read_u16(self.ip + 1)? as usize;
        let slot = self.read_u16(self.ip + 3)? as usize;
        let key_con = self.read_u16(self.ip + 5)? as usize;
        self.take_local_field(local, Some(slot), key_con, 7, "TakeFieldAt")
    }

    /// Superinstruction: `Load a; Load b; Add` (`<a: u16> <b: u16>`).
    #[inline]
    pub(super) fn load_add(&mut self) -> Result<(), Box<StepStop>> {
        let a = self.read_u16(self.ip + 1).map_err(step_stop_err)? as usize;
        let b = self.read_u16(self.ip + 3).map_err(step_stop_err)? as usize;
        if let (
            Some(Slot::Data(Data::Integer(l))),
            Some(Slot::Data(Data::Integer(r))),
        ) = (self.stack.get_local_slot(a), self.stack.get_local_slot(b))
        {
            let (lv, rv) = (*l, *r);
            self.ip += 5;
            return match lv.checked_add(rv) {
                Some(res) => {
                    self.stack.push_data(Data::Integer(res));
                    Ok(())
                }
                None => Err(step_stop_overflow("+", "Integer overflow in addition")),
            };
        }
        let left = self.load_local_val(a).map_err(step_stop_err)?;
        let right = self.load_local_val(b).map_err(step_stop_err)?;
        self.add_slow(left, right, 5)
    }

    /// Superinstruction: `Load a; Load b; Sub` (`<a: u16> <b: u16>`).
    #[inline]
    pub(super) fn load_sub(&mut self) -> Result<(), Box<StepStop>> {
        let a = self.read_u16(self.ip + 1).map_err(step_stop_err)? as usize;
        let b = self.read_u16(self.ip + 3).map_err(step_stop_err)? as usize;
        if let (
            Some(Slot::Data(Data::Integer(l))),
            Some(Slot::Data(Data::Integer(r))),
        ) = (self.stack.get_local_slot(a), self.stack.get_local_slot(b))
        {
            let (lv, rv) = (*l, *r);
            self.ip += 5;
            return match lv.checked_sub(rv) {
                Some(res) => {
                    self.stack.push_data(Data::Integer(res));
                    Ok(())
                }
                None => Err(step_stop_overflow("-", "Integer overflow in subtraction")),
            };
        }
        let left = self.load_local_val(a).map_err(step_stop_err)?;
        let right = self.load_local_val(b).map_err(step_stop_err)?;
        self.sub_slow(left, right, 5)
    }

    /// Superinstruction: `Move a; Move b; Add` (`<a: u16> <b: u16>`).
    #[inline]
    pub(super) fn move_add(&mut self) -> Result<(), Box<StepStop>> {
        let a = self.read_u16(self.ip + 1).map_err(step_stop_err)? as usize;
        let b = self.read_u16(self.ip + 3).map_err(step_stop_err)? as usize;
        if a != b {
            if let (
                Some(Slot::Data(Data::Integer(l))),
                Some(Slot::Data(Data::Integer(r))),
            ) = (self.stack.get_local_slot(a), self.stack.get_local_slot(b))
            {
                let (lv, rv) = (*l, *r);
                if let Some(sa) = self.stack.get_local_slot_mut(a) {
                    *sa = Slot::NotInit;
                }
                if let Some(sb) = self.stack.get_local_slot_mut(b) {
                    *sb = Slot::NotInit;
                }
                self.ip += 5;
                return match lv.checked_add(rv) {
                    Some(res) => {
                        self.stack.push_data(Data::Integer(res));
                        Ok(())
                    }
                    None => Err(step_stop_overflow("+", "Integer overflow in addition")),
                };
            }
        }
        let left = self.move_local_val(a).map_err(step_stop_err)?;
        let right = self.move_local_val(b).map_err(step_stop_err)?;
        self.add_slow(left, right, 5)
    }

    /// Superinstruction: `Move a; Move b; Sub` (`<a: u16> <b: u16>`).
    #[inline]
    pub(super) fn move_sub(&mut self) -> Result<(), Box<StepStop>> {
        let a = self.read_u16(self.ip + 1).map_err(step_stop_err)? as usize;
        let b = self.read_u16(self.ip + 3).map_err(step_stop_err)? as usize;
        if a != b {
            if let (
                Some(Slot::Data(Data::Integer(l))),
                Some(Slot::Data(Data::Integer(r))),
            ) = (self.stack.get_local_slot(a), self.stack.get_local_slot(b))
            {
                let (lv, rv) = (*l, *r);
                if let Some(sa) = self.stack.get_local_slot_mut(a) {
                    *sa = Slot::NotInit;
                }
                if let Some(sb) = self.stack.get_local_slot_mut(b) {
                    *sb = Slot::NotInit;
                }
                self.ip += 5;
                return match lv.checked_sub(rv) {
                    Some(res) => {
                        self.stack.push_data(Data::Integer(res));
                        Ok(())
                    }
                    None => Err(step_stop_overflow("-", "Integer overflow in subtraction")),
                };
            }
        }
        let left = self.move_local_val(a).map_err(step_stop_err)?;
        let right = self.move_local_val(b).map_err(step_stop_err)?;
        self.sub_slow(left, right, 5)
    }

    /// Superinstruction: `Load local; Con con; Add` (`<local: u16> <con: u16>`).
    #[inline]
    pub(super) fn load_add_con(&mut self) -> Result<(), Box<StepStop>> {
        let local = self.read_u16(self.ip + 1).map_err(step_stop_err)? as usize;
        let con = self.read_u16(self.ip + 3).map_err(step_stop_err)? as usize;
        if let (Some(Slot::Data(Data::Integer(l))), Data::Integer(r)) = (
            self.stack.get_local_slot(local),
            self.const_at(con).map_err(step_stop_err)?,
        ) {
            let (lv, rv) = (*l, *r);
            self.ip += 5;
            return match lv.checked_add(rv) {
                Some(res) => {
                    self.stack.push_data(Data::Integer(res));
                    Ok(())
                }
                None => Err(step_stop_overflow("+", "Integer overflow in addition")),
            };
        }
        let left = self.load_local_val(local).map_err(step_stop_err)?;
        let right = self.const_at(con).map_err(step_stop_err)?.clone();
        self.add_slow(left, right, 5)
    }

    /// Superinstruction: `Load local; Con con; Sub` (`<local: u16> <con: u16>`).
    #[inline]
    pub(super) fn load_sub_con(&mut self) -> Result<(), Box<StepStop>> {
        let local = self.read_u16(self.ip + 1).map_err(step_stop_err)? as usize;
        let con = self.read_u16(self.ip + 3).map_err(step_stop_err)? as usize;
        if let (Some(Slot::Data(Data::Integer(l))), Data::Integer(r)) = (
            self.stack.get_local_slot(local),
            self.const_at(con).map_err(step_stop_err)?,
        ) {
            let (lv, rv) = (*l, *r);
            self.ip += 5;
            return match lv.checked_sub(rv) {
                Some(res) => {
                    self.stack.push_data(Data::Integer(res));
                    Ok(())
                }
                None => Err(step_stop_overflow("-", "Integer overflow in subtraction")),
            };
        }
        let left = self.load_local_val(local).map_err(step_stop_err)?;
        let right = self.const_at(con).map_err(step_stop_err)?.clone();
        self.sub_slow(left, right, 5)
    }

    /// Superinstruction: `Move local; Con con; Add` (`<local: u16> <con: u16>`).
    /// Preserves Vaporization unique ownership for FBIP CoW `String`/`Bytes`/`List` appends.
    #[inline]
    pub(super) fn move_add_con(&mut self) -> Result<(), Box<StepStop>> {
        let local = self.read_u16(self.ip + 1).map_err(step_stop_err)? as usize;
        let con = self.read_u16(self.ip + 3).map_err(step_stop_err)? as usize;
        if let Data::Integer(r) = *self.const_at(con).map_err(step_stop_err)? {
            if let Some(slot @ Slot::Data(Data::Integer(_))) = self.stack.get_local_slot_mut(local)
            {
                let l = match slot {
                    Slot::Data(Data::Integer(v)) => *v,
                    _ => unreachable!(),
                };
                *slot = Slot::NotInit;
                self.ip += 5;
                return match l.checked_add(r) {
                    Some(res) => {
                        self.stack.push_data(Data::Integer(res));
                        Ok(())
                    }
                    None => Err(step_stop_overflow("+", "Integer overflow in addition")),
                };
            }
        }
        let left = self.move_local_val(local).map_err(step_stop_err)?;
        let right = self.const_at(con).map_err(step_stop_err)?.clone();
        self.add_slow(left, right, 5)
    }

    /// Superinstruction: `Move local; Con con; Sub` (`<local: u16> <con: u16>`).
    #[inline]
    pub(super) fn move_sub_con(&mut self) -> Result<(), Box<StepStop>> {
        let local = self.read_u16(self.ip + 1).map_err(step_stop_err)? as usize;
        let con = self.read_u16(self.ip + 3).map_err(step_stop_err)? as usize;
        if let Data::Integer(r) = *self.const_at(con).map_err(step_stop_err)? {
            if let Some(slot @ Slot::Data(Data::Integer(_))) = self.stack.get_local_slot_mut(local)
            {
                let l = match slot {
                    Slot::Data(Data::Integer(v)) => *v,
                    _ => unreachable!(),
                };
                *slot = Slot::NotInit;
                self.ip += 5;
                return match l.checked_sub(r) {
                    Some(res) => {
                        self.stack.push_data(Data::Integer(res));
                        Ok(())
                    }
                    None => Err(step_stop_overflow("-", "Integer overflow in subtraction")),
                };
            }
        }
        let left = self.move_local_val(local).map_err(step_stop_err)?;
        let right = self.const_at(con).map_err(step_stop_err)?.clone();
        self.sub_slow(left, right, 5)
    }

    /// Superinstruction: `Load local; JumpIfFalse target` (`<local: u16> <target: u32>`).
    #[inline]
    pub(super) fn load_jump_if_false(&mut self) -> Result<(), Trace> {
        let local = self.read_u16(self.ip + 1)? as usize;
        let target = self.read_u32(self.ip + 3)? as usize;
        if let Some(Slot::Data(d)) = self.stack.get_local_slot(local) {
            return match d {
                Data::Boolean(true) => {
                    self.ip += 7;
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
            };
        }
        match self.load_local_val(local)? {
            Data::Boolean(true) => {
                self.ip += 7;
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

    /// Superinstruction: `Load local; Con con; Equal; JumpIfFalse target`
    /// (`<local: u16> <con: u16> <target: u32>`).
    #[inline]
    pub(super) fn load_con_eq_jump(&mut self) -> Result<(), Trace> {
        let local = self.read_u16(self.ip + 1)? as usize;
        let con = self.read_u16(self.ip + 3)? as usize;
        let target = self.read_u32(self.ip + 5)? as usize;
        if let Some(Slot::Data(d)) = self.stack.get_local_slot(local) {
            match (d, self.const_at(con)?) {
                (Data::Integer(a), Data::Integer(b)) => {
                    if *a == *b {
                        self.ip += 9;
                    } else {
                        self.ip = target;
                    }
                    return Ok(());
                }
                (Data::Boolean(a), Data::Boolean(b)) => {
                    if *a == *b {
                        self.ip += 9;
                    } else {
                        self.ip = target;
                    }
                    return Ok(());
                }
                (Data::Unit, Data::Unit) => {
                    self.ip += 9;
                    return Ok(());
                }
                _ => {}
            }
        }
        let lhs = self.load_local_val(local)?;
        let rhs = self.const_at(con)?.clone();
        if self.eq_bounded(&lhs, &rhs)? {
            self.ip += 9;
        } else {
            self.ip = target;
        }
        Ok(())
    }

    /// Superinstruction helper for `LoadCon{Lt,Le,Gt,Ge}Jump`
    /// (`<local: u16> <con: u16> <target: u32>`).
    #[inline(always)]
    pub(super) fn load_con_cmp_jump(&mut self, op: CmpOp) -> Result<(), Trace> {
        let local = self.read_u16(self.ip + 1)? as usize;
        let con = self.read_u16(self.ip + 3)? as usize;
        let target = self.read_u32(self.ip + 5)? as usize;
        if let Some(Slot::Data(d)) = self.stack.get_local_slot(local) {
            let con_val = self.const_at(con)?;
            let matched = match (d, con_val) {
                (Data::Integer(l), Data::Integer(r)) => op.cmp_int(*l, *r),
                (Data::Float(l), Data::Float(r)) => op.cmp_float(*l, *r),
                (Data::Rat(l), Data::Rat(r)) => op.cmp_rat(**l, **r),
                (l, r) => {
                    return Err(Trace::error(
                        "Type",
                        &format!(
                            "Cannot compare '{}' and '{}'",
                            l.format_preview(256),
                            r.format_preview(256)
                        ),
                        vec![self.current_span()],
                    ))
                }
            };
            if matched {
                self.ip += 9;
            } else {
                self.ip = target;
            }
            return Ok(());
        }
        let lhs = self.load_local_val(local)?;
        let rhs = self.const_at(con)?.clone();
        let matched = match (&lhs, &rhs) {
            (Data::Integer(l), Data::Integer(r)) => op.cmp_int(*l, *r),
            (Data::Float(l), Data::Float(r)) => op.cmp_float(*l, *r),
            (Data::Rat(l), Data::Rat(r)) => op.cmp_rat(**l, **r),
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!(
                        "Cannot compare '{}' and '{}'",
                        l.format_preview(256),
                        r.format_preview(256)
                    ),
                    vec![self.current_span()],
                ))
            }
        };
        if matched {
            self.ip += 9;
        } else {
            self.ip = target;
        }
        Ok(())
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
        let target = self.read_jump_target()?;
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
