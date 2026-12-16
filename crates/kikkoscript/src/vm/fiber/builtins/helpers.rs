use crate::{
    common::{
        data::{Data, SharedMap, SharedSet},
        effect::Effect,
        rat::Rat,
        span::Span,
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

pub(super) fn expect_bytes(span: &Span, d: Data, op: &str) -> Result<Arc<Vec<u8>>, Trace> {
    match d {
        Data::Bytes(b) => Ok(b),
        other => Err(type_err(
            span,
            &format!("`{}` expects Bytes, found '{}'", op, other.format_preview(256)),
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
) -> Result<&'a crate::common::data::KkStr, Trace> {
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

pub(super) fn expect_str(span: &Span, d: Data, op: &str) -> Result<String, Trace> {
    match d {
        Data::String(s) => Ok(s.into_string()),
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
        Data::Tuple(elems) if elems.len() == 2 => {
            let mut elems = elems.into_vec();
            let b = elems.pop().unwrap();
            let a = elems.pop().unwrap();
            Ok((a, b))
        }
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
        Data::Tuple(elems) if elems.len() == 3 => {
            let mut elems = elems.into_vec();
            let c = elems.pop().unwrap();
            let b = elems.pop().unwrap();
            let a = elems.pop().unwrap();
            Ok((a, b, c))
        }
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
        Data::Tuple(elems) if elems.len() == 4 => {
            let mut elems = elems.into_vec();
            let d = elems.pop().unwrap();
            let c = elems.pop().unwrap();
            let b = elems.pop().unwrap();
            let a = elems.pop().unwrap();
            Ok((a, b, c, d))
        }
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
