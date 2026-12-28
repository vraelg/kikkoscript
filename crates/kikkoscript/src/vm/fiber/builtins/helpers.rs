use crate::{
    common::{
        Data, SharedMap, SharedSet,
        effect::Effect,
        Rat,
        Span,
    },
    compat::*,
    vm::trace::Trace,
};

#[inline]
pub(super) fn type_err(span: &Span, msg: &str) -> Trace {
    Trace::error("Type", msg, vec![span.clone()])
}

pub(super) fn simple_condition(tag: &str, op: &str, message: impl Into<String>) -> Effect {
    let mut fields = BTreeMap::new();
    fields.insert("op".into(), Data::string(op));
    fields.insert("message".into(), Data::string(message.into()));
    Effect::condition(Data::tuple(vec![Data::keyword(tag), Data::record(fields)]))
}

pub(super) fn expect_int(span: &Span, d: Data, op: &str) -> Result<i64, Trace> {
    match d {
        Data::Integer(n) => Ok(n),
        other => Err(type_err(
            span,
            &format!("`{}` expects an Int, found '{}'", op, other.format_preview(256)),
        )),
    }
}

pub(super) fn expect_float(span: &Span, d: Data, op: &str) -> Result<f64, Trace> {
    match d {
        Data::Float(f) => Ok(f),
        other => Err(type_err(
            span,
            &format!("`{}` expects a Float, found '{}'", op, other.format_preview(256)),
        )),
    }
}

pub(super) fn expect_rat(span: &Span, d: Data, op: &str) -> Result<Rat, Trace> {
    match d {
        Data::Rat(r) => Ok(*r),
        other => Err(type_err(
            span,
            &format!("`{}` expects a Rat, found '{}'", op, other.format_preview(256)),
        )),
    }
}

pub(super) fn expect_bytes(span: &Span, d: Data, op: &str) -> Result<crate::common::KkBytes, Trace> {
    match d {
        Data::Bytes(b) => Ok(b),
        other => Err(type_err(
            span,
            &format!("`{}` expects Bytes, found '{}'", op, other.format_preview(256)),
        )),
    }
}

pub(super) fn expect_secret_bytes(
    span: &Span,
    d: Data,
    op: &str,
) -> Result<crate::common::SecretBytes, Trace> {
    match d {
        Data::SecretBytes(s) => Ok(s),
        other => Err(type_err(
            span,
            &format!(
                "`{}` expects Secret-Bytes, found '{}'",
                op,
                other.format_preview(256)
            ),
        )),
    }
}

pub(super) fn expect_f64_arr(span: &Span, d: Data, op: &str) -> Result<Arc<Vec<f64>>, Trace> {
    match d {
        Data::FloatArray(v) => Ok(v),
        other => Err(type_err(
            span,
            &format!(
                "`{}` expects an F64Array, found '{}'",
                op,
                other.format_preview(256)
            ),
        )),
    }
}

pub(super) fn expect_kk_str_ref<'a>(
    span: &Span,
    d: &'a Data,
    op: &str,
) -> Result<&'a crate::common::KkStr, Trace> {
    match d {
        Data::String(s) => Ok(s),
        other => Err(type_err(
            span,
            &format!(
                "`{}` expects a String, found '{}'",
                op,
                other.format_preview(256)
            ),
        )),
    }
}

pub(super) fn expect_str_ref<'a>(span: &Span, d: &'a Data, op: &str) -> Result<&'a str, Trace> {
    match d {
        Data::String(s) => Ok(s.as_str()),
        other => Err(type_err(
            span,
            &format!(
                "`{}` expects a String, found '{}'",
                op,
                other.format_preview(256)
            ),
        )),
    }
}

pub(super) fn expect_map(span: &Span, d: Data, op: &str) -> Result<SharedMap, Trace> {
    match d {
        Data::Map(m) => Ok(m),
        other => Err(type_err(
            span,
            &format!("`{}` expects a Map, found '{}'", op, other.format_preview(256)),
        )),
    }
}

pub(super) fn expect_set(span: &Span, d: Data, op: &str) -> Result<SharedSet, Trace> {
    match d {
        Data::Set(s) => Ok(s),
        other => Err(type_err(
            span,
            &format!("`{}` expects a Set, found '{}'", op, other.format_preview(256)),
        )),
    }
}

pub(super) fn expect_tuple2(span: &Span, d: Data, op: &str) -> Result<(Data, Data), Trace> {
    match d {
        Data::Tuple(elems) => match <[Data; 2]>::try_from(elems.into_vec()) {
            Ok([a, b]) => Ok((a, b)),
            Err(v) => Err(type_err(
                span,
                &format!(
                    "`{}` expects a 2-tuple, found '{}'",
                    op,
                    Data::tuple(v).format_preview(256)
                ),
            )),
        },
        other => Err(type_err(
            span,
            &format!(
                "`{}` expects a 2-tuple, found '{}'",
                op,
                other.format_preview(256)
            ),
        )),
    }
}

pub(super) fn expect_tuple3(
    span: &Span,
    d: Data,
    op: &str,
) -> Result<(Data, Data, Data), Trace> {
    match d {
        Data::Tuple(elems) => match <[Data; 3]>::try_from(elems.into_vec()) {
            Ok([a, b, c]) => Ok((a, b, c)),
            Err(v) => Err(type_err(
                span,
                &format!(
                    "`{}` expects a 3-tuple, found '{}'",
                    op,
                    Data::tuple(v).format_preview(256)
                ),
            )),
        },
        other => Err(type_err(
            span,
            &format!(
                "`{}` expects a 3-tuple, found '{}'",
                op,
                other.format_preview(256)
            ),
        )),
    }
}

pub(super) fn expect_tuple4(
    span: &Span,
    d: Data,
    op: &str,
) -> Result<(Data, Data, Data, Data), Trace> {
    match d {
        Data::Tuple(elems) => match <[Data; 4]>::try_from(elems.into_vec()) {
            Ok([a, b, c, d]) => Ok((a, b, c, d)),
            Err(v) => Err(type_err(
                span,
                &format!(
                    "`{}` expects a 4-tuple, found '{}'",
                    op,
                    Data::tuple(v).format_preview(256)
                ),
            )),
        },
        other => Err(type_err(
            span,
            &format!(
                "`{}` expects a 4-tuple, found '{}'",
                op,
                other.format_preview(256)
            ),
        )),
    }
}
