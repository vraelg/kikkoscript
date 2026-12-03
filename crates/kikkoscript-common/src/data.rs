use std::{
    collections::BTreeMap,
    f64,
    fmt::{Debug, Display, Formatter, Result},
    rc::Rc,
};

use crate::{closure::Closure, lambda::Lambda};

// TODO: separate VM data from parser data

/// Built-in KikkoScript datatypes.
#[derive(Clone, PartialEq)]
pub enum Data {
    // KikkoScript Data (Atomic)
    /// Float Numbers, represented as double-precision floating points.
    Float(f64),
    // TODO: arbitrary precision integers.
    /// Integers, currently 64-bit.
    Integer(i64),

    /// A boolean, like true or false.
    Boolean(bool),
    /// A UTF-8 encoded string.
    String(String),

    /// Represents a function, ie.e some bytecode without a context.
    Lambda(Rc<Lambda>),

    /// Some bytecode with a context that can be run.
    Closure(Box<Closure>),

    /// A first-class algebraic effect handle that yields to the host scheduler
    /// (or an enclosing effect handler) when invoked.
    Effect(String),

    /// `Kind` is a bare nominal tag name used by `Label` / `UnLabel` / `TryUnLabel`.
    Kind(String),
    /// A Label is a nominal tag wrapping an inner value (or `Data::Unit` for
    /// zero-argument variants such as `None`).
    Label(String, Box<Data>),

    // TODO: equivalence between Unit and Tuple(vec![])?

    // Compound Datatypes
    /// The empty Tuple
    Unit, // an empty typle
    /// A non-empty Tuple.
    Tuple(Vec<Data>),
    /// A growable list `[a, b, c]`.
    List(Vec<Data>),
    /// A structural record (and module export map) `{ x: 1, y: 2 }`.
    Record(BTreeMap<String, Data>),
    Map(BTreeMap<Data, Data>),
    // ArbInt(ArbInt),
}

// TODO: manually implement the equality trait
// NOTE: might have to implement partial equality as well
// NOTE: equality represents KikkoScript equality, not rust equality
impl Eq for Data {}

impl Display for Data {
    /// Displays some KikkoScript Data in a pretty manner, as if it were printed
    /// to console.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            // Data::Heaped(_) => unreachable!("Can not display heaped data"),
            // Data::NotInit => unreachable!("Can not display uninitialized
            // data"),
            Data::Float(n) => write!(f, "{}", n),
            Data::Integer(n) => write!(f, "{}", n),
            Data::Boolean(b) => {
                write!(f, "{}", if *b { "True" } else { "False" })
            }
            Data::String(s) => write!(f, "{}", s),
            Data::Lambda(_) => unreachable!("Can not display naked functions"),
            Data::Closure(_) => write!(f, "Function"),
            Data::Effect(name) => write!(f, "Effect({})", name),
            Data::Kind(n) => write!(f, "{}", n),
            Data::Label(n, v) => {
                if **v == Data::Unit {
                    write!(f, "{}", n)
                } else {
                    write!(f, "{} {}", n, v)
                }
            }
            Data::Unit => write!(f, "()"),
            Data::Tuple(t) => write!(
                f,
                "({})",
                t.iter()
                    .map(|i| format!("{}", i))
                    .collect::<Vec<String>>()
                    .join(", ")
            ),
            Data::List(items) => write!(
                f,
                "[{}]",
                items
                    .iter()
                    .map(|i| format!("{}", i))
                    .collect::<Vec<String>>()
                    .join(", ")
            ),
            Data::Record(fields) => write!(
                f,
                "{{ {} }}",
                fields
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k, v))
                    .collect::<Vec<String>>()
                    .join(", ")
            ),
            // TODO: create representation
            _ => panic!("Representation is not yet implemented for this"),
        }
    }
}

impl Debug for Data {
    /// Displays some KikkoScript Data following Rust conventions,
    /// with certain fields omitted.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            // Data::Heaped(h) => write!(f, "Heaped({:?})", h),
            // Data::NotInit => write!(f, "NotInit"),
            Data::Float(n) => write!(f, "Float({:?})", n),
            Data::Integer(n) => write!(f, "Integer({:?})", n),
            Data::Boolean(b) => write!(f, "Boolean({:?})", b),
            Data::String(s) => write!(f, "String({:?})", s),
            Data::Lambda(_) => write!(f, "Function(...)"),
            Data::Closure(_c) => write!(f, "Closure(...)"), /* TODO: how to */
            // differentiate?
            Data::Effect(name) => write!(f, "Effect({:?})", name),
            Data::Kind(n) => write!(f, "Kind({:?})", n),
            Data::Label(n, v) => write!(f, "Label({:?}, {:?})", n, v),
            Data::Unit => write!(f, "Unit"),
            Data::Tuple(t) => write!(f, "Tuple({:?})", t),
            Data::List(items) => write!(f, "List({:?})", items),
            Data::Record(fields) => write!(f, "Record({:?})", fields),
            // TODO: create representation
            _ => panic!("Representation is not yet implemented for this"),
        }
    }
}
