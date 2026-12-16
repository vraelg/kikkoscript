use crate::{
    common::{
        data::{Builtin, Data},
        span::Span,
    },
    compat::*,
    vm::trace::Trace,
};

use super::{
    helpers::{expect_f64_arr, expect_float, expect_int, expect_tuple2, expect_tuple3, simple_condition, type_err},
    BuiltinOutcome,
};
use crate::vm::fiber::Fiber;

impl Fiber {
    pub(super) fn call_builtin_float_array(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<BuiltinOutcome, Trace> {
        match builtin {
            Builtin::F64Zeros => {
                const MAX_F64_ZEROS: usize = 16 * 1024 * 1024;
                let raw_len = expect_int(span, arg, "f64-zeros")?;
                if raw_len < 0 {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/invalid-length",
                        "f64-zeros",
                        format!("F64Array length {} cannot be negative", raw_len),
                    )));
                }
                let Ok(len) = usize::try_from(raw_len) else {
                    return Err(Trace::error(
                        "Resource",
                        &format!("F64Array length {} exceeds addressable memory", raw_len),
                        vec![span.clone()],
                    ));
                };
                if len > MAX_F64_ZEROS {
                    return Err(Trace::error(
                        "Resource",
                        &format!(
                            "F64Array length {} exceeds maximum single allocation ({} elements)",
                            len, MAX_F64_ZEROS
                        ),
                        vec![span.clone()],
                    ));
                }
                self.charge_work_steps(len)?;
                self.charge_bytes(len.saturating_mul(core::mem::size_of::<f64>()))?;
                let mut buf = Vec::new();
                if buf.try_reserve_exact(len).is_err() {
                    return Err(Trace::error(
                        "Resource",
                        &format!("Unable to allocate F64Array of length {}", len),
                        vec![span.clone()],
                    ));
                }
                buf.resize(len, 0.0);
                Ok(BuiltinOutcome::Value(Data::float_array(buf)))
            }
            Builtin::F64FromList => match arg {
                Data::List(items) => {
                    self.charge_work_steps(items.len())?;
                    self.charge_bytes(items.len().saturating_mul(core::mem::size_of::<f64>()))?;
                    let mut out = Vec::with_capacity(items.len());
                    for item in items.iter() {
                        match item {
                            Data::Float(f) => out.push(*f),
                            other => {
                                return Err(type_err(span, &format!(
                                    "`f64-from-list` expects a list of Float, found '{}'",
                                    other.format_preview(256)
                                )));
                            }
                        }
                    }
                    Ok(BuiltinOutcome::Value(Data::float_array(out)))
                }
                other => Err(type_err(span, &format!(
                    "`f64-from-list` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::F64ToList => {
                let vals = expect_f64_arr(span, arg, "f64-to-list")?;
                self.charge_work_steps(vals.len())?;
                self.charge_bytes(vals.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(BuiltinOutcome::Value(Data::list(
                    vals.iter().map(|&f| Data::Float(f)).collect(),
                )))
            }
            Builtin::F64Len => {
                let vals = expect_f64_arr(span, arg, "f64-len")?;
                Ok(BuiltinOutcome::Value(Data::Integer(vals.len() as i64)))
            }
            Builtin::F64Get => {
                let (idx_data, v_data) = expect_tuple2(span, arg, "f64-get")?;
                let idx = expect_int(span, idx_data, "f64-get")?;
                let vals = expect_f64_arr(span, v_data, "f64-get")?;
                match usize::try_from(idx) {
                    Ok(i) if i < vals.len() => Ok(BuiltinOutcome::Value(Data::label(
                        "Some",
                        Data::Float(vals[i]),
                    ))),
                    _ => Ok(BuiltinOutcome::Value(Data::label("None", Data::Unit))),
                }
            }
            Builtin::F64Set => {
                let (idx_data, f_data, v_data) = expect_tuple3(span, arg, "f64-set")?;
                let idx = expect_int(span, idx_data, "f64-set")?;
                let f = expect_float(span, f_data, "f64-set")?;
                let mut vals = expect_f64_arr(span, v_data, "f64-set")?;
                let Ok(i) = usize::try_from(idx) else {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/index-out-of-bounds",
                        "f64-set",
                        format!("F64Array index {} out of bounds for length {}", idx, vals.len()),
                    )));
                };
                if i >= vals.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/index-out-of-bounds",
                        "f64-set",
                        format!("F64Array index {} out of bounds for length {}", idx, vals.len()),
                    )));
                }
                if Arc::strong_count(&vals) > 1 {
                    self.charge_work_steps(vals.len())?;
                    self.charge_bytes(vals.len().saturating_mul(core::mem::size_of::<f64>()))?;
                }
                Arc::make_mut(&mut vals)[i] = f;
                Ok(BuiltinOutcome::Value(Data::FloatArray(vals)))
            }
            Builtin::F64Push => {
                let (f_data, v_data) = expect_tuple2(span, arg, "f64-push")?;
                let f = expect_float(span, f_data, "f64-push")?;
                let mut vals = expect_f64_arr(span, v_data, "f64-push")?;
                let charge = if Arc::strong_count(&vals) == 1 {
                    core::mem::size_of::<f64>()
                } else {
                    self.charge_work_steps(vals.len())?;
                    vals.len()
                        .saturating_add(1)
                        .saturating_mul(core::mem::size_of::<f64>())
                };
                self.charge_bytes(charge)?;
                Arc::make_mut(&mut vals).push(f);
                Ok(BuiltinOutcome::Value(Data::FloatArray(vals)))
            }
            Builtin::F64Slice => {
                let (start_data, end_data, v_data) = expect_tuple3(span, arg, "f64-slice")?;
                let start = usize::try_from(expect_int(span, start_data, "f64-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let end = usize::try_from(expect_int(span, end_data, "f64-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let vals = expect_f64_arr(span, v_data, "f64-slice")?;
                let s = start.min(vals.len());
                let e = end.min(vals.len()).max(s);
                self.charge_work_steps(e - s)?;
                self.charge_bytes((e - s).saturating_mul(core::mem::size_of::<f64>()))?;
                Ok(BuiltinOutcome::Value(Data::float_array(vals[s..e].to_vec())))
            }
            Builtin::F64Sum => {
                let vals = expect_f64_arr(span, arg, "f64-sum")?;
                self.charge_work_steps(vals.len())?;
                let sum: f64 = vals.iter().copied().sum();
                Ok(BuiltinOutcome::Value(Data::Float(sum)))
            }
            Builtin::F64Dot => {
                let (a_data, b_data) = expect_tuple2(span, arg, "f64-dot")?;
                let a = expect_f64_arr(span, a_data, "f64-dot")?;
                let b = expect_f64_arr(span, b_data, "f64-dot")?;
                if a.len() != b.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/length-mismatch",
                        "f64-dot",
                        format!(
                            "Cannot take dot product of F64Arrays of length {} and {}",
                            a.len(),
                            b.len()
                        ),
                    )));
                }
                self.charge_work_steps(a.len())?;
                let dot: f64 = a.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
                Ok(BuiltinOutcome::Value(Data::Float(dot)))
            }
            Builtin::F64Add => {
                let (a_data, b_data) = expect_tuple2(span, arg, "f64-add")?;
                let a = expect_f64_arr(span, a_data, "f64-add")?;
                let b = expect_f64_arr(span, b_data, "f64-add")?;
                if a.len() != b.len() {
                    return Ok(BuiltinOutcome::Condition(simple_condition(
                        "std/length-mismatch",
                        "f64-add",
                        format!(
                            "Cannot add F64Arrays of length {} and {}",
                            a.len(),
                            b.len()
                        ),
                    )));
                }
                self.charge_work_steps(a.len())?;
                self.charge_bytes(a.len().saturating_mul(core::mem::size_of::<f64>()))?;
                let out: Vec<f64> = a.iter().zip(b.iter()).map(|(x, y)| x + y).collect();
                Ok(BuiltinOutcome::Value(Data::float_array(out)))
            }
            Builtin::F64Scale => {
                let (s_data, v_data) = expect_tuple2(span, arg, "f64-scale")?;
                let factor = expect_float(span, s_data, "f64-scale")?;
                let mut vals = expect_f64_arr(span, v_data, "f64-scale")?;
                self.charge_work_steps(vals.len())?;
                if Arc::strong_count(&vals) > 1 {
                    self.charge_bytes(vals.len().saturating_mul(core::mem::size_of::<f64>()))?;
                }
                for x in Arc::make_mut(&mut vals).iter_mut() {
                    *x *= factor;
                }
                Ok(BuiltinOutcome::Value(Data::FloatArray(vals)))
            }
            _ => unreachable!("non-f64-array builtin routed to float_array"),
        }
    }
}
