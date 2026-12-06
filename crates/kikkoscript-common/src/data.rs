use std::{
    any::Any,
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    f64,
    fmt::{Debug, Display, Formatter, Result},
    sync::{
        atomic::{AtomicBool, AtomicU64, Ordering as AtomicOrdering},
        Arc, Mutex, MutexGuard, Weak,
    },
};

use crate::{closure::Closure, effect::EffectId, lambda::Lambda};

/// Built-in Vaporized pure VM primitives (first-class callable values).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Builtin {
    // Immutable Map primitives (Copy-on-Write / Vaporized in-place via `Arc::make_mut`)
    MapEmpty,
    MapFrom,
    MapGet,
    MapAssoc,
    MapDissoc,
    MapMerge,
    MapHas,
    MapCount,
    MapKeys,
    MapVals,
    MapEntries,
    // Immutable Set primitives (Copy-on-Write / Vaporized in-place via `Arc::make_mut`)
    SetEmpty,
    SetFrom,
    SetConj,
    SetDisj,
    SetHas,
    SetCount,
    SetUnion,
    SetIntersect,
    SetDiff,
    SetToList,
    // Pure UTF-8 String & formatting primitives
    StrLen,
    StrSplit,
    StrJoin,
    StrTrim,
    StrContains,
    StrStartsWith,
    StrEndsWith,
    StrReplace,
    StrUpper,
    StrLower,
    StrChars,
    StrSlice,
    ToString,
    // Core math, numeric conversion & bitwise primitives
    Abs,
    Min,
    Max,
    Clamp,
    Floor,
    Ceil,
    Round,
    Sqrt,
    Exp,
    Ln,
    Sin,
    Cos,
    Tan,
    IntToFloat,
    FloatToInt,
    ParseInt,
    ParseFloat,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    BitShl,
    BitShr,
    // Record/Map interoperability & protocol sealing
    RecordKeys,
    RecordHas,
    RecordToMap,
    SealProtocol,
}

impl Builtin {
    /// Resolves a KikkoScript kebab-case primitive name to its [`Builtin`] ID.
    pub fn from_name(name: &str) -> Option<Builtin> {
        Some(match name {
            "map-empty" => Builtin::MapEmpty,
            "map-from" => Builtin::MapFrom,
            "map-get" => Builtin::MapGet,
            "map-assoc" => Builtin::MapAssoc,
            "map-dissoc" => Builtin::MapDissoc,
            "map-merge" => Builtin::MapMerge,
            "map-has" => Builtin::MapHas,
            "map-count" => Builtin::MapCount,
            "map-keys" => Builtin::MapKeys,
            "map-vals" => Builtin::MapVals,
            "map-entries" => Builtin::MapEntries,
            "set-empty" => Builtin::SetEmpty,
            "set-from" => Builtin::SetFrom,
            "set-conj" => Builtin::SetConj,
            "set-disj" => Builtin::SetDisj,
            "set-has" => Builtin::SetHas,
            "set-count" => Builtin::SetCount,
            "set-union" => Builtin::SetUnion,
            "set-intersect" => Builtin::SetIntersect,
            "set-diff" => Builtin::SetDiff,
            "set-to-list" => Builtin::SetToList,
            "str-len" => Builtin::StrLen,
            "str-split" => Builtin::StrSplit,
            "str-join" => Builtin::StrJoin,
            "str-trim" => Builtin::StrTrim,
            "str-contains" => Builtin::StrContains,
            "str-starts-with" => Builtin::StrStartsWith,
            "str-ends-with" => Builtin::StrEndsWith,
            "str-replace" => Builtin::StrReplace,
            "str-upper" => Builtin::StrUpper,
            "str-lower" => Builtin::StrLower,
            "str-chars" => Builtin::StrChars,
            "str-slice" => Builtin::StrSlice,
            "to-string" => Builtin::ToString,
            "abs" => Builtin::Abs,
            "min" => Builtin::Min,
            "max" => Builtin::Max,
            "clamp" => Builtin::Clamp,
            "floor" => Builtin::Floor,
            "ceil" => Builtin::Ceil,
            "round" => Builtin::Round,
            "sqrt" => Builtin::Sqrt,
            "exp" => Builtin::Exp,
            "ln" => Builtin::Ln,
            "sin" => Builtin::Sin,
            "cos" => Builtin::Cos,
            "tan" => Builtin::Tan,
            "int-to-float" => Builtin::IntToFloat,
            "float-to-int" => Builtin::FloatToInt,
            "parse-int" => Builtin::ParseInt,
            "parse-float" => Builtin::ParseFloat,
            "bit-and" => Builtin::BitAnd,
            "bit-or" => Builtin::BitOr,
            "bit-xor" => Builtin::BitXor,
            "bit-not" => Builtin::BitNot,
            "bit-shl" => Builtin::BitShl,
            "bit-shr" => Builtin::BitShr,
            "record-keys" => Builtin::RecordKeys,
            "record-has" => Builtin::RecordHas,
            "record-to-map" => Builtin::RecordToMap,
            "seal-protocol" => Builtin::SealProtocol,
            _ => return None,
        })
    }

    /// Canonical kebab-case KikkoScript name of this built-in primitive.
    pub fn name(self) -> &'static str {
        match self {
            Builtin::MapEmpty => "map-empty",
            Builtin::MapFrom => "map-from",
            Builtin::MapGet => "map-get",
            Builtin::MapAssoc => "map-assoc",
            Builtin::MapDissoc => "map-dissoc",
            Builtin::MapMerge => "map-merge",
            Builtin::MapHas => "map-has",
            Builtin::MapCount => "map-count",
            Builtin::MapKeys => "map-keys",
            Builtin::MapVals => "map-vals",
            Builtin::MapEntries => "map-entries",
            Builtin::SetEmpty => "set-empty",
            Builtin::SetFrom => "set-from",
            Builtin::SetConj => "set-conj",
            Builtin::SetDisj => "set-disj",
            Builtin::SetHas => "set-has",
            Builtin::SetCount => "set-count",
            Builtin::SetUnion => "set-union",
            Builtin::SetIntersect => "set-intersect",
            Builtin::SetDiff => "set-diff",
            Builtin::SetToList => "set-to-list",
            Builtin::StrLen => "str-len",
            Builtin::StrSplit => "str-split",
            Builtin::StrJoin => "str-join",
            Builtin::StrTrim => "str-trim",
            Builtin::StrContains => "str-contains",
            Builtin::StrStartsWith => "str-starts-with",
            Builtin::StrEndsWith => "str-ends-with",
            Builtin::StrReplace => "str-replace",
            Builtin::StrUpper => "str-upper",
            Builtin::StrLower => "str-lower",
            Builtin::StrChars => "str-chars",
            Builtin::StrSlice => "str-slice",
            Builtin::ToString => "to-string",
            Builtin::Abs => "abs",
            Builtin::Min => "min",
            Builtin::Max => "max",
            Builtin::Clamp => "clamp",
            Builtin::Floor => "floor",
            Builtin::Ceil => "ceil",
            Builtin::Round => "round",
            Builtin::Sqrt => "sqrt",
            Builtin::Exp => "exp",
            Builtin::Ln => "ln",
            Builtin::Sin => "sin",
            Builtin::Cos => "cos",
            Builtin::Tan => "tan",
            Builtin::IntToFloat => "int-to-float",
            Builtin::FloatToInt => "float-to-int",
            Builtin::ParseInt => "parse-int",
            Builtin::ParseFloat => "parse-float",
            Builtin::BitAnd => "bit-and",
            Builtin::BitOr => "bit-or",
            Builtin::BitXor => "bit-xor",
            Builtin::BitNot => "bit-not",
            Builtin::BitShl => "bit-shl",
            Builtin::BitShr => "bit-shr",
            Builtin::RecordKeys => "record-keys",
            Builtin::RecordHas => "record-has",
            Builtin::RecordToMap => "record-to-map",
            Builtin::SealProtocol => "seal-protocol",
        }
    }
}

/// Opaque, pointer-identity handle to a one-shot delimited continuation
/// captured by an in-language `handle` block (downcast inside `Fiber`).
#[derive(Clone)]
pub struct ContinuationHandle(pub Arc<Mutex<Option<Box<dyn Any + Send>>>>);

impl Debug for ContinuationHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "ContinuationHandle")
    }
}

impl PartialEq for ContinuationHandle {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for ContinuationHandle {}

impl Ord for ContinuationHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        (Arc::as_ptr(&self.0) as usize).cmp(&(Arc::as_ptr(&other.0) as usize))
    }
}

impl PartialOrd for ContinuationHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

static NEXT_PROTOCOL_ID: AtomicU64 = AtomicU64::new(1);

/// Runtime dispatch table for a lexically scoped open `protocol`.
pub struct ProtocolInner {
    pub id: u64,
    pub name: String,
    pub sealed: AtomicBool,
    /// Maps `(method_name, dispatch_tag)` to the implementation `Data::Closure`.
    pub impls: Mutex<BTreeMap<(String, String), Data>>,
}

impl ProtocolInner {
    /// Poison-safe lock access to the protocol implementation table.
    pub fn lock_impls(&self) -> MutexGuard<'_, BTreeMap<(String, String), Data>> {
        self.impls.lock().unwrap_or_else(|e| e.into_inner())
    }

    pub fn is_sealed(&self) -> bool {
        self.sealed.load(AtomicOrdering::Acquire)
    }

    pub fn seal(&self) {
        self.sealed.store(true, AtomicOrdering::Release);
    }
}

/// First-class, generative handle to an open protocol (`protocol Name = { ... }`).
#[derive(Clone)]
pub struct ProtocolHandle(pub Arc<ProtocolInner>);

impl ProtocolHandle {
    pub fn fresh(name: String) -> Self {
        let id = NEXT_PROTOCOL_ID.fetch_add(1, AtomicOrdering::Relaxed);
        ProtocolHandle(Arc::new(ProtocolInner {
            id,
            name,
            sealed: AtomicBool::new(false),
            impls: Mutex::new(BTreeMap::new()),
        }))
    }
}

/// Strong or weak reference to a [`ProtocolHandle`] inside [`Data::ProtocolMethod`].
///
/// Recursive protocol extensions downgrade self-referencing method captures to
/// [`ProtocolRef::Weak`] so local protocols drop with zero `Arc` reference cycles.
#[derive(Clone)]
pub enum ProtocolRef {
    Strong(ProtocolHandle),
    Weak {
        id: u64,
        name: String,
        inner: Weak<ProtocolInner>,
    },
}

impl ProtocolRef {
    pub fn strong(handle: ProtocolHandle) -> Self {
        ProtocolRef::Strong(handle)
    }

    pub fn weak(handle: &ProtocolHandle) -> Self {
        ProtocolRef::Weak {
            id: handle.0.id,
            name: handle.0.name.clone(),
            inner: Arc::downgrade(&handle.0),
        }
    }

    pub fn id(&self) -> u64 {
        match self {
            ProtocolRef::Strong(h) => h.0.id,
            ProtocolRef::Weak { id, .. } => *id,
        }
    }

    pub fn name(&self) -> &str {
        match self {
            ProtocolRef::Strong(h) => &h.0.name,
            ProtocolRef::Weak { name, .. } => name,
        }
    }

    pub fn upgrade(&self) -> Option<ProtocolHandle> {
        match self {
            ProtocolRef::Strong(h) => Some(h.clone()),
            ProtocolRef::Weak { inner, .. } => inner.upgrade().map(ProtocolHandle),
        }
    }
}

impl Debug for ProtocolRef {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "ProtocolRef({}, {:?})", self.id(), self.name())
    }
}

impl PartialEq for ProtocolRef {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl Eq for ProtocolRef {}

impl Ord for ProtocolRef {
    fn cmp(&self, other: &Self) -> Ordering {
        self.id().cmp(&other.id())
    }
}

impl PartialOrd for ProtocolRef {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for ProtocolHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "ProtocolHandle({}, {:?})", self.0.id, self.0.name)
    }
}

impl PartialEq for ProtocolHandle {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id
    }
}

impl Eq for ProtocolHandle {}

impl Ord for ProtocolHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.id.cmp(&other.0.id)
    }
}

impl PartialOrd for ProtocolHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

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

    /// Represents a function, i.e. some bytecode without a context.
    Lambda(Arc<Lambda>),

    /// Some bytecode with a context that can be run.
    Closure(Box<Closure>),

    /// First-class built-in pure VM primitive (e.g. `map-assoc`, `set-union`).
    Builtin(Builtin),

    /// A lexically scoped open protocol handle (`protocol Describe = { ... }`).
    Protocol(ProtocolHandle),

    /// A first-class callable method bound to a [`ProtocolHandle`].
    ProtocolMethod(ProtocolRef, String),

    /// A first-class algebraic effect handle with a generative nominal
    /// [`EffectId`] that yields to an enclosing `handle` block or host
    /// scheduler when invoked.
    Effect(EffectId, String),

    /// A one-shot delimited continuation bound to `resume` inside a `handle`
    /// arm.
    Continuation(ContinuationHandle),

    /// Callable bound to `invoke-restart` inside a `handle` arm; consumes the
    /// shared one-shot continuation and dispatches to a named live restart.
    RestartInvoker(ContinuationHandle),

    /// Callable bound to `has-restart` inside a `handle` arm; checks whether a
    /// named restart is active on the live stack.
    RestartChecker(Arc<Vec<String>>),

    /// Callable bound to `decline` inside a `handle` arm; forwards the active
    /// effect/condition (preserving its live restarts) to enclosing handlers.
    Decliner(ContinuationHandle),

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
    /// A growable copy-on-write list `[a, b, c]`.
    List(Arc<Vec<Data>>),
    /// A copy-on-write structural record (and module export map) `{ x: 1, y: 2 }`.
    Record(Arc<BTreeMap<String, Data>>),
    /// Copy-on-write immutable associative map `Map k v`.
    Map(Arc<BTreeMap<Data, Data>>),
    /// Copy-on-write immutable ordered set `Set a`.
    Set(Arc<BTreeSet<Data>>),
    // ArbInt(ArbInt),
}

impl Data {
    /// Convenience constructor for a copy-on-write `Data::List`.
    pub fn list(items: Vec<Data>) -> Data {
        Data::List(Arc::new(items))
    }

    /// Convenience constructor for a copy-on-write `Data::Record`.
    pub fn record(fields: BTreeMap<String, Data>) -> Data {
        Data::Record(Arc::new(fields))
    }

    /// Convenience constructor for a copy-on-write `Data::Map`.
    pub fn map(entries: BTreeMap<Data, Data>) -> Data {
        Data::Map(Arc::new(entries))
    }

    /// Convenience constructor for a copy-on-write `Data::Set`.
    pub fn set(items: BTreeSet<Data>) -> Data {
        Data::Set(Arc::new(items))
    }

    fn discriminant_rank(&self) -> u8 {
        match self {
            Data::Unit => 0,
            Data::Boolean(_) => 1,
            Data::Integer(_) => 2,
            Data::Float(_) => 3,
            Data::String(_) => 4,
            Data::Kind(_) => 5,
            Data::Label(_, _) => 6,
            Data::Tuple(_) => 7,
            Data::List(_) => 8,
            Data::Record(_) => 9,
            Data::Map(_) => 10,
            Data::Set(_) => 11,
            Data::Effect(_, _) => 12,
            Data::Builtin(_) => 13,
            Data::Lambda(_) => 14,
            Data::Closure(_) => 15,
            Data::Continuation(_) => 16,
            Data::RestartInvoker(_) => 17,
            Data::RestartChecker(_) => 18,
            Data::Decliner(_) => 19,
            Data::Protocol(_) => 20,
            Data::ProtocolMethod(_, _) => 21,
        }
    }
}

// TODO: manually implement the equality trait
// NOTE: might have to implement partial equality as well
// NOTE: equality represents KikkoScript equality, not rust equality
impl Eq for Data {}

impl Ord for Data {
    /// Deterministic structural total ordering across all KikkoScript [`Data`]
    /// values so any immutable value can serve as a [`Data::Map`] key or
    /// [`Data::Set`] element without hashing DoS or panics.
    fn cmp(&self, other: &Self) -> Ordering {
        let rank_cmp = self.discriminant_rank().cmp(&other.discriminant_rank());
        if rank_cmp != Ordering::Equal {
            return rank_cmp;
        }
        match (self, other) {
            (Data::Unit, Data::Unit) => Ordering::Equal,
            (Data::Boolean(a), Data::Boolean(b)) => a.cmp(b),
            (Data::Integer(a), Data::Integer(b)) => a.cmp(b),
            (Data::Float(a), Data::Float(b)) => {
                if *a == 0.0 && *b == 0.0 {
                    Ordering::Equal
                } else {
                    a.total_cmp(b)
                }
            }
            (Data::String(a), Data::String(b)) => a.cmp(b),
            (Data::Kind(a), Data::Kind(b)) => a.cmp(b),
            (Data::Label(n1, v1), Data::Label(n2, v2)) => n1.cmp(n2).then_with(|| v1.cmp(v2)),
            (Data::Tuple(a), Data::Tuple(b)) => a.cmp(b),
            (Data::List(a), Data::List(b)) => a.as_slice().cmp(b.as_slice()),
            (Data::Record(a), Data::Record(b)) => a.as_ref().cmp(b.as_ref()),
            (Data::Map(a), Data::Map(b)) => a.as_ref().cmp(b.as_ref()),
            (Data::Set(a), Data::Set(b)) => a.as_ref().cmp(b.as_ref()),
            (Data::Effect(id1, n1), Data::Effect(id2, n2)) => {
                id1.0.cmp(&id2.0).then_with(|| n1.cmp(n2))
            }
            (Data::Builtin(a), Data::Builtin(b)) => a.cmp(b),
            (Data::Lambda(a), Data::Lambda(b)) => {
                (Arc::as_ptr(a) as usize).cmp(&(Arc::as_ptr(b) as usize))
            }
            (Data::Closure(a), Data::Closure(b)) => {
                if a == b {
                    Ordering::Equal
                } else {
                    (Arc::as_ptr(&a.lambda) as usize)
                        .cmp(&(Arc::as_ptr(&b.lambda) as usize))
                        .then_with(|| a.captures.len().cmp(&b.captures.len()))
                }
            }
            (Data::Continuation(a), Data::Continuation(b))
            | (Data::RestartInvoker(a), Data::RestartInvoker(b))
            | (Data::Decliner(a), Data::Decliner(b)) => a.cmp(b),
            (Data::RestartChecker(a), Data::RestartChecker(b)) => a.as_slice().cmp(b.as_slice()),
            (Data::Protocol(a), Data::Protocol(b)) => a.cmp(b),
            (Data::ProtocolMethod(p1, m1), Data::ProtocolMethod(p2, m2)) => {
                p1.cmp(p2).then_with(|| m1.cmp(m2))
            }
            _ => unreachable!("discriminant_rank matched identically"),
        }
    }
}

impl PartialOrd for Data {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Display for Data {
    /// Displays some KikkoScript Data in a pretty manner, as if it were printed
    /// to console.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Data::Float(n) => write!(f, "{}", n),
            Data::Integer(n) => write!(f, "{}", n),
            Data::Boolean(b) => {
                write!(f, "{}", if *b { "True" } else { "False" })
            }
            Data::String(s) => write!(f, "{}", s),
            Data::Lambda(_) => write!(f, "Lambda"),
            Data::Closure(_) => write!(f, "Function"),
            Data::Builtin(b) => write!(f, "Builtin({})", b.name()),
            Data::Protocol(p) => write!(f, "Protocol({})", p.0.name),
            Data::ProtocolMethod(p, m) => write!(f, "ProtocolMethod({}.{})", p.name(), m),
            Data::Effect(_, name) => write!(f, "Effect({})", name),
            Data::Continuation(_) => write!(f, "Continuation"),
            Data::RestartInvoker(_) => write!(f, "RestartInvoker"),
            Data::RestartChecker(_) => write!(f, "RestartChecker"),
            Data::Decliner(_) => write!(f, "Decliner"),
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
            Data::Map(entries) => write!(
                f,
                "{{ {} }}",
                entries
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k, v))
                    .collect::<Vec<String>>()
                    .join(", ")
            ),
            Data::Set(items) => write!(
                f,
                "#{{ {} }}",
                items
                    .iter()
                    .map(|i| format!("{}", i))
                    .collect::<Vec<String>>()
                    .join(", ")
            ),
        }
    }
}

impl Debug for Data {
    /// Displays some KikkoScript Data following Rust conventions,
    /// with certain fields omitted.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Data::Float(n) => write!(f, "Float({:?})", n),
            Data::Integer(n) => write!(f, "Integer({:?})", n),
            Data::Boolean(b) => write!(f, "Boolean({:?})", b),
            Data::String(s) => write!(f, "String({:?})", s),
            Data::Lambda(_) => write!(f, "Function(...)"),
            Data::Closure(_c) => write!(f, "Closure(...)"),
            Data::Builtin(b) => write!(f, "Builtin({:?})", b),
            Data::Protocol(p) => write!(f, "Protocol({:?})", p),
            Data::ProtocolMethod(p, m) => write!(f, "ProtocolMethod({:?}, {:?})", p, m),
            Data::Effect(id, name) => write!(f, "Effect({}, {:?})", id.0, name),
            Data::Continuation(_) => write!(f, "Continuation(...)"),
            Data::RestartInvoker(_) => write!(f, "RestartInvoker(...)"),
            Data::RestartChecker(r) => write!(f, "RestartChecker({:?})", r),
            Data::Decliner(_) => write!(f, "Decliner(...)"),
            Data::Kind(n) => write!(f, "Kind({:?})", n),
            Data::Label(n, v) => write!(f, "Label({:?}, {:?})", n, v),
            Data::Unit => write!(f, "Unit"),
            Data::Tuple(t) => write!(f, "Tuple({:?})", t),
            Data::List(items) => write!(f, "List({:?})", items),
            Data::Record(fields) => write!(f, "Record({:?})", fields),
            Data::Map(entries) => write!(f, "Map({:?})", entries),
            Data::Set(items) => write!(f, "Set({:?})", items),
        }
    }
}
