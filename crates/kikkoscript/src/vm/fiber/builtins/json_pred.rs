use crate::{
    common::{
        Builtin, Data,
        Span,
    },
    compat::*,
    vm::trace::Trace,
};

use super::helpers::{expect_str_ref, type_err};
use crate::vm::fiber::Fiber;

impl Fiber {
    pub(super) fn call_builtin_json_pred(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<Data, Trace> {
        match builtin {
            Builtin::JsonParse | Builtin::JsonParseExact => {
                let op = builtin.name();
                let exact_ints = builtin == Builtin::JsonParseExact;
                let s = expect_str_ref(span, &arg, op)?;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let (has_step_budget, init_budget) = self.take_op_step_budget(usize::MAX);
                let max_steps = if has_step_budget {
                    init_budget.saturating_mul(64)
                } else {
                    usize::MAX
                };
                match super::super::json::parse_json(
                    s,
                    exact_ints,
                    super::super::json::MAX_JSON_DEPTH,
                    max_bytes,
                    max_steps,
                ) {
                    Ok((val, steps, used_bytes)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        self.charge_work_steps(steps)?;
                        self.charge_bytes(used_bytes)?;
                        Ok(Data::label("Ok", val))
                    }
                    Err(super::super::json::JsonError::Syntax(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        self.charge_work_steps(s.len())?;
                        self.charge_bytes(msg.len())?;
                        Ok(Data::label("Err", Data::string(*msg)))
                    }
                    Err(super::super::json::JsonError::StepBudget) => {
                        self.commit_op_step_budget(init_budget, 0);
                        Err(Trace::error(
                            "Budget",
                            &format!("`{}` exceeded Fiber step budget", op),
                            vec![span.clone()],
                        ))
                    }
                    Err(super::super::json::JsonError::MemoryLimit(limit)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        if let Some(budget) = self.budgets.memory_budget {
                            self.charge_bytes(budget.saturating_add(1))?;
                        }
                        Err(Trace::error(
                            "Resource",
                            &format!(
                                "`{}` output exceeded memory budget limit ({} bytes)",
                                op, limit
                            ),
                            vec![span.clone()],
                        ))
                    }
                    Err(super::super::json::JsonError::Type(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        Err(type_err(span, &msg))
                    }
                }
            }
            Builtin::JsonStringify | Builtin::JsonStringifyPretty => {
                let op = builtin.name();
                let pretty = builtin == Builtin::JsonStringifyPretty;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let (has_step_budget, init_budget) = self.take_op_step_budget(usize::MAX);
                let max_steps = if has_step_budget {
                    init_budget.saturating_mul(64)
                } else {
                    usize::MAX
                };
                match super::super::json::stringify_json(&arg, pretty, max_bytes, max_steps) {
                    Ok((rendered, steps)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        self.charge_work_steps(steps)?;
                        self.charge_bytes(rendered.len())?;
                        Ok(Data::string(rendered))
                    }
                    Err(super::super::json::JsonError::StepBudget) => {
                        self.commit_op_step_budget(init_budget, 0);
                        Err(Trace::error(
                            "Budget",
                            &format!("`{}` exceeded Fiber step budget", op),
                            vec![span.clone()],
                        ))
                    }
                    Err(super::super::json::JsonError::MemoryLimit(limit)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        if let Some(budget) = self.budgets.memory_budget {
                            self.charge_bytes(budget.saturating_add(1))?;
                        }
                        Err(Trace::error(
                            "Resource",
                            &format!(
                                "`{}` output exceeded memory budget limit ({} bytes)",
                                op, limit
                            ),
                            vec![span.clone()],
                        ))
                    }
                    Err(super::super::json::JsonError::Type(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        Err(type_err(span, &msg))
                    }
                    Err(super::super::json::JsonError::Syntax(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        Err(type_err(span, &msg))
                    }
                }
            }
            Builtin::IIParse => {
                let op = builtin.name();
                let s = expect_str_ref(span, &arg, op)?;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let (has_step_budget, init_budget) = self.take_op_step_budget(usize::MAX);
                let max_steps = if has_step_budget {
                    init_budget.saturating_mul(64)
                } else {
                    usize::MAX
                };
                let tags = self.ii_tags.as_deref();
                match crate::ii::parse_ii_data(s, tags, crate::ii::MAX_II_DEPTH, max_bytes, max_steps)
                {
                    Ok((val, steps, used_bytes)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        self.charge_work_steps(steps)?;
                        self.charge_bytes(used_bytes)?;
                        Ok(Data::label("Ok", val))
                    }
                    Err(crate::ii::IIError::Syntax(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        self.charge_work_steps(s.len())?;
                        self.charge_bytes(msg.len())?;
                        Ok(Data::label("Err", Data::string(*msg)))
                    }
                    Err(crate::ii::IIError::StepBudget) => {
                        self.commit_op_step_budget(init_budget, 0);
                        Err(Trace::error(
                            "Budget",
                            &format!("`{}` exceeded Fiber step budget", op),
                            vec![span.clone()],
                        ))
                    }
                    Err(crate::ii::IIError::MemoryLimit(limit)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        if let Some(budget) = self.budgets.memory_budget {
                            self.charge_bytes(budget.saturating_add(1))?;
                        }
                        Err(Trace::error(
                            "Resource",
                            &format!(
                                "`{}` output exceeded memory budget limit ({} bytes)",
                                op, limit
                            ),
                            vec![span.clone()],
                        ))
                    }
                    Err(crate::ii::IIError::Type(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        Err(type_err(span, &msg))
                    }
                }
            }
            Builtin::IIStringify | Builtin::IIStringifyPretty => {
                let op = builtin.name();
                let pretty = builtin == Builtin::IIStringifyPretty;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let (has_step_budget, init_budget) = self.take_op_step_budget(usize::MAX);
                let max_steps = if has_step_budget {
                    init_budget.saturating_mul(64)
                } else {
                    usize::MAX
                };
                match crate::ii::stringify_ii_data(&arg, pretty, max_bytes, max_steps) {
                    Ok((rendered, steps)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        self.charge_work_steps(steps)?;
                        self.charge_bytes(rendered.len())?;
                        Ok(Data::string(rendered))
                    }
                    Err(crate::ii::IIError::StepBudget) => {
                        self.commit_op_step_budget(init_budget, 0);
                        Err(Trace::error(
                            "Budget",
                            &format!("`{}` exceeded Fiber step budget", op),
                            vec![span.clone()],
                        ))
                    }
                    Err(crate::ii::IIError::MemoryLimit(limit)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        if let Some(budget) = self.budgets.memory_budget {
                            self.charge_bytes(budget.saturating_add(1))?;
                        }
                        Err(Trace::error(
                            "Resource",
                            &format!(
                                "`{}` output exceeded memory budget limit ({} bytes)",
                                op, limit
                            ),
                            vec![span.clone()],
                        ))
                    }
                    Err(crate::ii::IIError::Type(msg)) | Err(crate::ii::IIError::Syntax(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        Err(type_err(span, &msg))
                    }
                }
            }
            Builtin::IIFormat => {
                let op = builtin.name();
                let s = expect_str_ref(span, &arg, op)?;
                let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                let (has_step_budget, init_budget) = self.take_op_step_budget(usize::MAX);
                let max_steps = if has_step_budget {
                    init_budget.saturating_mul(64)
                } else {
                    usize::MAX
                };
                match crate::ii::format_ii_bounded(s, crate::ii::MAX_II_DEPTH, max_bytes, max_steps)
                {
                    Ok((formatted, steps)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        self.charge_work_steps(steps)?;
                        self.charge_bytes(formatted.len())?;
                        Ok(Data::label("Ok", Data::string(formatted)))
                    }
                    Err(crate::ii::IIError::Syntax(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        self.charge_work_steps(s.len())?;
                        self.charge_bytes(msg.len())?;
                        Ok(Data::label("Err", Data::string(*msg)))
                    }
                    Err(crate::ii::IIError::StepBudget) => {
                        self.commit_op_step_budget(init_budget, 0);
                        Err(Trace::error(
                            "Budget",
                            &format!("`{}` exceeded Fiber step budget", op),
                            vec![span.clone()],
                        ))
                    }
                    Err(crate::ii::IIError::MemoryLimit(limit)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        if let Some(budget) = self.budgets.memory_budget {
                            self.charge_bytes(budget.saturating_add(1))?;
                        }
                        Err(Trace::error(
                            "Resource",
                            &format!(
                                "`{}` output exceeded memory budget limit ({} bytes)",
                                op, limit
                            ),
                            vec![span.clone()],
                        ))
                    }
                    Err(crate::ii::IIError::Type(msg)) => {
                        self.commit_op_step_budget(init_budget, init_budget);
                        Err(type_err(span, &msg))
                    }
                }
            }
            Builtin::IsUnit => Ok(Data::Boolean(matches!(arg, Data::Unit))),
            Builtin::IsInt => Ok(Data::Boolean(matches!(arg, Data::Integer(_)))),
            Builtin::IsFloat => Ok(Data::Boolean(matches!(arg, Data::Float(_)))),
            Builtin::IsRat => Ok(Data::Boolean(matches!(arg, Data::Rat(_)))),
            Builtin::IsBool => Ok(Data::Boolean(matches!(arg, Data::Boolean(_)))),
            Builtin::IsString => Ok(Data::Boolean(matches!(arg, Data::String(_)))),
            Builtin::IsList => Ok(Data::Boolean(matches!(arg, Data::List(_)))),
            Builtin::IsRecord => Ok(Data::Boolean(matches!(arg, Data::Record(_)))),
            Builtin::IsMap => Ok(Data::Boolean(matches!(arg, Data::Map(_)))),
            Builtin::IsSet => Ok(Data::Boolean(matches!(arg, Data::Set(_)))),
            Builtin::IsBytes => Ok(Data::Boolean(matches!(arg, Data::Bytes(_)))),
            Builtin::IsFloatArray => Ok(Data::Boolean(matches!(arg, Data::FloatArray(_)))),
            Builtin::IsRegex => Ok(Data::Boolean(matches!(arg, Data::Regex(_)))),
            Builtin::IsKeyword => Ok(Data::Boolean(matches!(arg, Data::Keyword(_)))),
            Builtin::KeywordName => match arg {
                Data::Keyword(k) => {
                    let s = k.as_str();
                    let (sliced, alloc_bytes) = match s.rfind('/') {
                        Some(pos) => k
                            .slice_bytes_with_alloc(pos + 1, s.len())
                            .expect("valid UTF-8 slice after '/'"),
                        None => (k, 0),
                    };
                    if alloc_bytes > 0 {
                        self.charge_bytes(alloc_bytes)?;
                    }
                    Ok(Data::String(sliced))
                }
                other => Err(Trace::error(
                    "Type",
                    &format!(
                        "`keyword-name` expects a Keyword, found '{}'",
                        other.format_preview(256)
                    ),
                    vec![self.current_span()],
                )),
            },
            Builtin::KeywordNs => match arg {
                Data::Keyword(k) => match k.as_str().find('/') {
                    Some(pos) => {
                        let (sliced, alloc_bytes) = k
                            .slice_bytes_with_alloc(0, pos)
                            .expect("valid UTF-8 slice before '/'");
                        if alloc_bytes > 0 {
                            self.charge_bytes(alloc_bytes)?;
                        }
                        Ok(Data::label("Some", Data::String(sliced)))
                    }
                    None => Ok(Data::label("None", Data::Unit)),
                },
                other => Err(Trace::error(
                    "Type",
                    &format!(
                        "`keyword-ns` expects a Keyword, found '{}'",
                        other.format_preview(256)
                    ),
                    vec![self.current_span()],
                )),
            },
            Builtin::InvokeRestart => Err(Trace::error(
                "Restart",
                "`restart` may only be invoked via a handler capability record",
                vec![self.current_span()],
            )),
            Builtin::TryRestart => Err(Trace::error(
                "Restart",
                "`try-restart` may only be invoked via a handler capability record",
                vec![self.current_span()],
            )),
            Builtin::SmartMatch => Err(Trace::error(
                "Type",
                "`~~` smartmatch must be invoked via operator call dispatch",
                vec![self.current_span()],
            )),
            _ => unreachable!("non-json/pred builtin routed to json_pred"),
        }
    }
}
