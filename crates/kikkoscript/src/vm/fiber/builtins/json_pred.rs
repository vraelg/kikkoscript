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

enum CodecError {
    Syntax(String),
    MemoryLimit(usize),
    StepBudget,
    Type(String),
}

impl From<super::super::json::JsonError> for CodecError {
    fn from(e: super::super::json::JsonError) -> Self {
        match e {
            super::super::json::JsonError::Syntax(m) => Self::Syntax(*m),
            super::super::json::JsonError::MemoryLimit(n) => Self::MemoryLimit(n),
            super::super::json::JsonError::StepBudget => Self::StepBudget,
            super::super::json::JsonError::Type(m) => Self::Type(*m),
        }
    }
}

impl From<crate::ii::IIError> for CodecError {
    fn from(e: crate::ii::IIError) -> Self {
        match e {
            crate::ii::IIError::Syntax(m) => Self::Syntax(*m),
            crate::ii::IIError::MemoryLimit(n) => Self::MemoryLimit(n),
            crate::ii::IIError::StepBudget => Self::StepBudget,
            crate::ii::IIError::Type(m) => Self::Type(*m),
        }
    }
}

#[derive(Clone, Copy)]
enum CodecResultMode {
    Direct,
    ResultOnSyntax(usize),
    ResultOnType,
}

impl Fiber {
    /// Runs a JSON or `.ii` codec operation under this fiber's remaining memory
    /// and step budgets, billing work and heap bytes before returning.
    fn run_codec_op<E: Into<CodecError>>(
        &mut self,
        op: &str,
        span: &Span,
        mode: CodecResultMode,
        f: impl FnOnce(
            Option<&crate::ii::TagRegistry>,
            usize,
            usize,
            &mut usize,
        ) -> Result<(Data, usize, usize), E>,
    ) -> Result<Data, Trace> {
        let max_bytes = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
        let (has_step_budget, init_budget) = self.take_op_step_budget(usize::MAX);
        let max_steps = if has_step_budget {
            init_budget.saturating_mul(64)
        } else {
            usize::MAX
        };
        let mut steps_spent = 0usize;
        match f(
            self.ii_tags.as_deref(),
            max_bytes,
            max_steps,
            &mut steps_spent,
        )
        .map_err(Into::into)
        {
            Ok((val, steps, used_bytes)) => {
                self.commit_op_step_budget(init_budget, init_budget);
                self.charge_work_steps(steps)?;
                self.charge_bytes(used_bytes)?;
                Ok(if matches!(mode, CodecResultMode::Direct) {
                    val
                } else {
                    Data::label("Ok", val)
                })
            }
            Err(CodecError::Syntax(msg)) => {
                self.commit_op_step_budget(init_budget, init_budget);
                if let CodecResultMode::ResultOnSyntax(in_len) = mode {
                    self.charge_work_steps(in_len)?;
                    self.charge_bytes(msg.len())?;
                    Ok(Data::label("Err", Data::string(msg)))
                } else {
                    Err(type_err(span, &msg))
                }
            }
            Err(CodecError::StepBudget) => {
                self.commit_op_step_budget(init_budget, 0);
                Err(Trace::error(
                    "Budget",
                    &format!("`{}` exceeded Fiber step budget", op),
                    vec![span.clone()],
                ))
            }
            Err(CodecError::MemoryLimit(limit)) => {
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
            Err(CodecError::Type(msg)) => {
                self.commit_op_step_budget(init_budget, init_budget);
                if matches!(mode, CodecResultMode::ResultOnType) {
                    self.charge_work_steps(steps_spent.max(msg.len().saturating_add(64)))?;
                    self.charge_bytes(msg.len())?;
                    Ok(Data::label("Err", Data::string(msg)))
                } else {
                    Err(type_err(span, &msg))
                }
            }
        }
    }

    pub(super) fn call_builtin_json_pred(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<Data, Trace> {
        match builtin {
            Builtin::JsonParse
            | Builtin::JsonParseExact
            | Builtin::JsonParseStrict
            | Builtin::JsonParseExactStrict => {
                let op = builtin.name();
                let exact_ints = matches!(
                    builtin,
                    Builtin::JsonParseExact | Builtin::JsonParseExactStrict
                );
                let strict = matches!(
                    builtin,
                    Builtin::JsonParseStrict | Builtin::JsonParseExactStrict
                );
                let s = expect_str_ref(span, &arg, op)?;
                self.run_codec_op(
                    op,
                    span,
                    CodecResultMode::ResultOnSyntax(s.len()),
                    |_, max_bytes, max_steps, _| {
                        if strict {
                            super::super::json::parse_json_strict(
                                s,
                                exact_ints,
                                super::super::json::MAX_JSON_DEPTH,
                                max_bytes,
                                max_steps,
                            )
                        } else {
                            super::super::json::parse_json(
                                s,
                                exact_ints,
                                super::super::json::MAX_JSON_DEPTH,
                                max_bytes,
                                max_steps,
                            )
                        }
                    },
                )
            }
            Builtin::JsonStringify | Builtin::JsonStringifyPretty => {
                let op = builtin.name();
                let pretty = builtin == Builtin::JsonStringifyPretty;
                self.run_codec_op(
                    op,
                    span,
                    CodecResultMode::Direct,
                    |_, max_bytes, max_steps, _| {
                        super::super::json::stringify_json(&arg, pretty, max_bytes, max_steps).map(
                            |(rendered, steps)| {
                                let len = rendered.len();
                                (Data::string(rendered), steps, len)
                            },
                        )
                    },
                )
            }
            Builtin::JsonStringifyStrict | Builtin::JsonStringifyPrettyStrict => {
                let op = builtin.name();
                let pretty = builtin == Builtin::JsonStringifyPrettyStrict;
                self.run_codec_op(
                    op,
                    span,
                    CodecResultMode::ResultOnType,
                    |_, max_bytes, max_steps, steps_spent| {
                        super::super::json::stringify_json_strict(
                            &arg,
                            pretty,
                            max_bytes,
                            max_steps,
                            steps_spent,
                        )
                        .map(|(rendered, steps)| {
                            let len = rendered.len();
                            (Data::string(rendered), steps, len)
                        })
                    },
                )
            }
            Builtin::IIParse => {
                let op = builtin.name();
                let s = expect_str_ref(span, &arg, op)?;
                self.run_codec_op(
                    op,
                    span,
                    CodecResultMode::ResultOnSyntax(s.len()),
                    |tags, max_bytes, max_steps, _| {
                        crate::ii::parse_ii_data(
                            s,
                            tags,
                            crate::ii::MAX_II_DEPTH,
                            max_bytes,
                            max_steps,
                        )
                    },
                )
            }
            Builtin::IIStringify | Builtin::IIStringifyPretty => {
                let op = builtin.name();
                let pretty = builtin == Builtin::IIStringifyPretty;
                self.run_codec_op(
                    op,
                    span,
                    CodecResultMode::Direct,
                    |_, max_bytes, max_steps, steps_spent| {
                        crate::ii::stringify_ii_data(
                            &arg,
                            pretty,
                            max_bytes,
                            max_steps,
                            steps_spent,
                        )
                        .map(|(rendered, steps)| {
                            let len = rendered.len();
                            (Data::string(rendered), steps, len)
                        })
                    },
                )
            }
            Builtin::IITryStringify | Builtin::IITryStringifyPretty => {
                let op = builtin.name();
                let pretty = builtin == Builtin::IITryStringifyPretty;
                self.run_codec_op(
                    op,
                    span,
                    CodecResultMode::ResultOnType,
                    |_, max_bytes, max_steps, steps_spent| {
                        crate::ii::stringify_ii_data(
                            &arg,
                            pretty,
                            max_bytes,
                            max_steps,
                            steps_spent,
                        )
                        .map(|(rendered, steps)| {
                            let len = rendered.len();
                            (Data::string(rendered), steps, len)
                        })
                    },
                )
            }
            Builtin::IIFormat => {
                let op = builtin.name();
                let s = expect_str_ref(span, &arg, op)?;
                self.run_codec_op(
                    op,
                    span,
                    CodecResultMode::ResultOnSyntax(s.len()),
                    |_, max_bytes, max_steps, _| {
                        crate::ii::format_ii_bounded(
                            s,
                            crate::ii::MAX_II_DEPTH,
                            max_bytes,
                            max_steps,
                        )
                        .map(|(formatted, steps)| {
                            let len = formatted.len();
                            (Data::string(formatted), steps, len)
                        })
                    },
                )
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
            Builtin::IsSecretBytes => Ok(Data::Boolean(matches!(arg, Data::SecretBytes(_)))),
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
