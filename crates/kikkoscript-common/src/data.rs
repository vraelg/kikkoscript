use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    sync::{Arc, Weak},
    vec::Vec,
};
use core::{
    any::Any,
    cmp::Ordering,
    f64,
    fmt::{Debug, Display, Formatter, Result},
    sync::atomic::{AtomicBool, AtomicU64, Ordering as AtomicOrdering},
};

use crate::{
    closure::Closure,
    effect::EffectId,
    lambda::Lambda,
    rat::Rat,
    sync::{lock_unpoisoned, Lock, LockGuard},
};

/// Newtype wrapper for passing [`Data::Bytes`] across Rust's [`Inject`](crate::Inject) boundary
/// without colliding with `Vec<T>` -> [`Data::List`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bytes(pub Vec<u8>);

/// Newtype wrapper for passing dense contiguous [`Data::FloatArray`] across Rust's
/// [`Inject`](crate::Inject) boundary without colliding with `Vec<f64>` -> [`Data::List`].
#[derive(Debug, Clone, PartialEq)]
pub struct FloatArray(pub Vec<f64>);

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
    StrBytes,
    StrScalars,
    StrGraphemes,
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
    // Exact rational arithmetic (`Rat`)
    RatNew,
    RatFromInt,
    RatNum,
    RatDen,
    RatToFloat,
    // Immutable byte buffers (`Bytes`)
    BytesEmpty,
    BytesFromList,
    BytesToList,
    BytesFromStr,
    BytesToStr,
    BytesLen,
    BytesGet,
    BytesSet,
    BytesPush,
    BytesSlice,
    BytesXor,
    BytesToHex,
    BytesFromHex,
    BytesReadU32Be,
    BytesWriteU32Be,
    BytesReadU64Be,
    BytesWriteU64Be,
    // Dense contiguous f64 arrays (`F64Array`)
    F64Zeros,
    F64FromList,
    F64ToList,
    F64Len,
    F64Get,
    F64Set,
    F64Push,
    F64Slice,
    F64Sum,
    F64Dot,
    F64Add,
    F64Scale,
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
            "str-bytes" => Builtin::StrBytes,
            "str-scalars" => Builtin::StrScalars,
            "str-graphemes" => Builtin::StrGraphemes,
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
            "rat" => Builtin::RatNew,
            "rat-from-int" => Builtin::RatFromInt,
            "rat-num" => Builtin::RatNum,
            "rat-den" => Builtin::RatDen,
            "rat-to-float" => Builtin::RatToFloat,
            "bytes-empty" => Builtin::BytesEmpty,
            "bytes-from-list" => Builtin::BytesFromList,
            "bytes-to-list" => Builtin::BytesToList,
            "bytes-from-str" => Builtin::BytesFromStr,
            "bytes-to-str" => Builtin::BytesToStr,
            "bytes-len" => Builtin::BytesLen,
            "bytes-get" => Builtin::BytesGet,
            "bytes-set" => Builtin::BytesSet,
            "bytes-push" => Builtin::BytesPush,
            "bytes-slice" => Builtin::BytesSlice,
            "bytes-xor" => Builtin::BytesXor,
            "bytes-to-hex" => Builtin::BytesToHex,
            "bytes-from-hex" => Builtin::BytesFromHex,
            "bytes-read-u32-be" => Builtin::BytesReadU32Be,
            "bytes-write-u32-be" => Builtin::BytesWriteU32Be,
            "bytes-read-u64-be" => Builtin::BytesReadU64Be,
            "bytes-write-u64-be" => Builtin::BytesWriteU64Be,
            "f64-zeros" => Builtin::F64Zeros,
            "f64-from-list" => Builtin::F64FromList,
            "f64-to-list" => Builtin::F64ToList,
            "f64-len" => Builtin::F64Len,
            "f64-get" => Builtin::F64Get,
            "f64-set" => Builtin::F64Set,
            "f64-push" => Builtin::F64Push,
            "f64-slice" => Builtin::F64Slice,
            "f64-sum" => Builtin::F64Sum,
            "f64-dot" => Builtin::F64Dot,
            "f64-add" => Builtin::F64Add,
            "f64-scale" => Builtin::F64Scale,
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
            Builtin::StrBytes => "str-bytes",
            Builtin::StrScalars => "str-scalars",
            Builtin::StrGraphemes => "str-graphemes",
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
            Builtin::RatNew => "rat",
            Builtin::RatFromInt => "rat-from-int",
            Builtin::RatNum => "rat-num",
            Builtin::RatDen => "rat-den",
            Builtin::RatToFloat => "rat-to-float",
            Builtin::BytesEmpty => "bytes-empty",
            Builtin::BytesFromList => "bytes-from-list",
            Builtin::BytesToList => "bytes-to-list",
            Builtin::BytesFromStr => "bytes-from-str",
            Builtin::BytesToStr => "bytes-to-str",
            Builtin::BytesLen => "bytes-len",
            Builtin::BytesGet => "bytes-get",
            Builtin::BytesSet => "bytes-set",
            Builtin::BytesPush => "bytes-push",
            Builtin::BytesSlice => "bytes-slice",
            Builtin::BytesXor => "bytes-xor",
            Builtin::BytesToHex => "bytes-to-hex",
            Builtin::BytesFromHex => "bytes-from-hex",
            Builtin::BytesReadU32Be => "bytes-read-u32-be",
            Builtin::BytesWriteU32Be => "bytes-write-u32-be",
            Builtin::BytesReadU64Be => "bytes-read-u64-be",
            Builtin::BytesWriteU64Be => "bytes-write-u64-be",
            Builtin::F64Zeros => "f64-zeros",
            Builtin::F64FromList => "f64-from-list",
            Builtin::F64ToList => "f64-to-list",
            Builtin::F64Len => "f64-len",
            Builtin::F64Get => "f64-get",
            Builtin::F64Set => "f64-set",
            Builtin::F64Push => "f64-push",
            Builtin::F64Slice => "f64-slice",
            Builtin::F64Sum => "f64-sum",
            Builtin::F64Dot => "f64-dot",
            Builtin::F64Add => "f64-add",
            Builtin::F64Scale => "f64-scale",
        }
    }
}

/// Opaque, pointer-identity handle to a one-shot delimited continuation
/// captured by an in-language `handle` block (downcast inside `Fiber`).
#[cfg(feature = "std")]
#[derive(Clone)]
pub struct ContinuationHandle(pub Arc<Lock<Option<Box<dyn Any + Send>>>>);

/// Opaque, pointer-identity handle to a one-shot delimited continuation
/// captured by an in-language `handle` block (single-threaded in `no_std`).
#[cfg(not(feature = "std"))]
#[derive(Clone)]
pub struct ContinuationHandle(pub Arc<Lock<Option<Box<dyn Any>>>>);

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
    pub impls: Lock<BTreeMap<(String, String), Data>>,
}

impl ProtocolInner {
    /// Poison-safe lock access to the protocol implementation table.
    pub fn lock_impls(&self) -> LockGuard<'_, BTreeMap<(String, String), Data>> {
        lock_unpoisoned(&self.impls)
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
            impls: Lock::new(BTreeMap::new()),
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

/// Inner storage for [`UserDataHandle`], boxed behind a thin `Arc` pointer so
/// [`Data::UserData`] occupies only 8 bytes inside [`Data`].
pub struct UserDataInner {
    type_name: &'static str,
    value: Box<dyn Any + Send + Sync>,
}

/// Safe, opaque, `Send + Sync` handle to an arbitrary Rust value (`DBPool`,
/// `Regex`, `HttpClient`, etc.) passed into and returned from KikkoScript
/// scripts without serialization or `unsafe` code.
#[derive(Clone)]
pub struct UserDataHandle(pub Arc<UserDataInner>);

impl UserDataHandle {
    /// Wraps any `Send + Sync + 'static` Rust value into an opaque handle.
    pub fn new<T: Any + Send + Sync + 'static>(value: T) -> Self {
        UserDataHandle(Arc::new(UserDataInner {
            type_name: core::any::type_name::<T>(),
            value: Box::new(value),
        }))
    }

    /// Returns the Rust `type_name` recorded when this handle was created.
    pub fn type_name(&self) -> &'static str {
        self.0.type_name
    }

    /// Attempts to borrow the underlying Rust value as `&T`.
    pub fn downcast_ref<T: Any + Send + Sync + 'static>(&self) -> Option<&T> {
        self.0.value.downcast_ref::<T>()
    }
}

impl Debug for UserDataHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "UserData({})", self.0.type_name)
    }
}

impl PartialEq for UserDataHandle {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for UserDataHandle {}

impl Ord for UserDataHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        (Arc::as_ptr(&self.0) as usize).cmp(&(Arc::as_ptr(&other.0) as usize))
    }
}

impl PartialOrd for UserDataHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Inner storage for [`HostFnHandle`], boxed behind a thin `Arc` pointer so
/// [`Data::HostFn`] occupies only 8 bytes inside [`Data`].
pub struct HostFnInner {
    name: String,
    func: Box<dyn Fn(Data) -> core::result::Result<Data, String> + Send + Sync>,
}

/// First-class native Rust function callable directly inline from KikkoScript
/// (`Fiber::call`) with zero effect-suspension overhead.
#[derive(Clone)]
pub struct HostFnHandle(pub Arc<HostFnInner>);

impl HostFnHandle {
    /// Wraps a `Send + Sync + 'static` Rust callback into a callable handle.
    pub fn new<F>(name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        HostFnHandle(Arc::new(HostFnInner {
            name: name.into(),
            func: Box::new(func),
        }))
    }

    /// Returns the diagnostic name of this native host function.
    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// Invokes the underlying native Rust function with `arg`.
    #[inline]
    pub fn invoke(&self, arg: Data) -> core::result::Result<Data, String> {
        (self.0.func)(arg)
    }
}

impl Debug for HostFnHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "HostFn({:?})", self.0.name)
    }
}

impl PartialEq for HostFnHandle {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for HostFnHandle {}

impl Ord for HostFnHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        (Arc::as_ptr(&self.0) as usize).cmp(&(Arc::as_ptr(&other.0) as usize))
    }
}

impl PartialOrd for HostFnHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Maximum number of fields stored in a cache-friendly flat sorted array inside
/// [`RecordData::Small`] before automatically promoting to a [`BTreeMap`].
pub const SMALL_RECORD_LIMIT: usize = 8;

/// Copy-on-write storage backing [`Data::Record`].
///
/// Small records (`<= 8` fields, the overwhelming majority of KikkoScript
/// records, config entries, and condition payloads) live in a single flat
/// sorted `Vec<(String, Data)>` with zero B-tree node allocations; wider
/// records promote transparently to a [`BTreeMap`] while preserving identical
/// deterministic ordering and structural equality.
#[derive(Clone)]
pub enum RecordData {
    Small(Vec<(String, Data)>),
    Large(BTreeMap<String, Data>),
}

impl RecordData {
    /// Creates an empty small record.
    pub fn empty() -> Self {
        RecordData::Small(Vec::new())
    }

    /// Builds a [`RecordData`] from a [`BTreeMap`], automatically choosing the
    /// flat small-record representation when `map.len() <= SMALL_RECORD_LIMIT`.
    pub fn from_btree_map(map: BTreeMap<String, Data>) -> Self {
        if map.len() <= SMALL_RECORD_LIMIT {
            RecordData::Small(map.into_iter().collect())
        } else {
            RecordData::Large(map)
        }
    }

    /// Builds a [`RecordData`] directly from `(key, value)` pairs without
    /// allocating an intermediate [`BTreeMap`] when `pairs.len() <= SMALL_RECORD_LIMIT`.
    pub fn from_pairs(pairs: Vec<(String, Data)>) -> Self {
        if pairs.len() <= SMALL_RECORD_LIMIT {
            let mut entries: Vec<(String, Data)> = Vec::with_capacity(pairs.len());
            for (k, v) in pairs {
                match entries.binary_search_by(|(ek, _)| ek.as_str().cmp(k.as_str())) {
                    Ok(idx) => entries[idx].1 = v,
                    Err(idx) => entries.insert(idx, (k, v)),
                }
            }
            RecordData::Small(entries)
        } else {
            let mut map = BTreeMap::new();
            for (k, v) in pairs {
                map.insert(k, v);
            }
            RecordData::from_btree_map(map)
        }
    }

    /// Returns the number of fields in this record.
    #[inline]
    pub fn len(&self) -> usize {
        match self {
            RecordData::Small(v) => v.len(),
            RecordData::Large(m) => m.len(),
        }
    }

    /// Returns `true` if this record has zero fields.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Looks up a field by key (`O(log n)` binary search on small flat slice).
    #[inline]
    pub fn get(&self, key: &str) -> Option<&Data> {
        match self {
            RecordData::Small(v) => v
                .binary_search_by(|(k, _)| k.as_str().cmp(key))
                .ok()
                .map(|i| &v[i].1),
            RecordData::Large(m) => m.get(key),
        }
    }

    /// Returns whether `key` is present in this record.
    #[inline]
    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    /// Inserts or updates a field in place, promoting to [`RecordData::Large`]
    /// if the record grows past [`SMALL_RECORD_LIMIT`].
    pub fn insert(&mut self, key: String, value: Data) -> Option<Data> {
        match self {
            RecordData::Small(v) => {
                match v.binary_search_by(|(k, _)| k.as_str().cmp(key.as_str())) {
                    Ok(idx) => Some(core::mem::replace(&mut v[idx].1, value)),
                    Err(idx) => {
                        if v.len() < SMALL_RECORD_LIMIT {
                            v.insert(idx, (key, value));
                            None
                        } else {
                            let mut map: BTreeMap<String, Data> =
                                core::mem::take(v).into_iter().collect();
                            let prev = map.insert(key, value);
                            *self = RecordData::Large(map);
                            prev
                        }
                    }
                }
            }
            RecordData::Large(m) => m.insert(key, value),
        }
    }

    /// Returns a sorted iterator over `(&String, &Data)` field entries.
    pub fn iter(&self) -> RecordIter<'_> {
        match self {
            RecordData::Small(v) => RecordIter::Small(v.iter()),
            RecordData::Large(m) => RecordIter::Large(m.iter()),
        }
    }

    /// Returns a sorted iterator over `&String` field names.
    pub fn keys(&self) -> impl Iterator<Item = &String> {
        self.iter().map(|(k, _)| k)
    }

    /// Consumes `self` into a [`BTreeMap<String, Data>`].
    pub fn into_btree_map(self) -> BTreeMap<String, Data> {
        match self {
            RecordData::Small(v) => v.into_iter().collect(),
            RecordData::Large(m) => m,
        }
    }

    /// Clones `self` into a [`BTreeMap<String, Data>`].
    pub fn to_btree_map(&self) -> BTreeMap<String, Data> {
        match self {
            RecordData::Small(v) => v.iter().cloned().collect(),
            RecordData::Large(m) => m.clone(),
        }
    }
}

/// Deterministic sorted iterator over [`RecordData`] entries.
pub enum RecordIter<'a> {
    Small(core::slice::Iter<'a, (String, Data)>),
    Large(alloc::collections::btree_map::Iter<'a, String, Data>),
}

impl<'a> Iterator for RecordIter<'a> {
    type Item = (&'a String, &'a Data);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            RecordIter::Small(it) => it.next().map(|(k, v)| (k, v)),
            RecordIter::Large(it) => it.next(),
        }
    }
}

impl PartialEq for RecordData {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        self.iter().eq(other.iter())
    }
}

impl Eq for RecordData {}

impl Ord for RecordData {
    fn cmp(&self, other: &Self) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

impl PartialOrd for RecordData {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for RecordData {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl From<BTreeMap<String, Data>> for RecordData {
    fn from(map: BTreeMap<String, Data>) -> Self {
        RecordData::from_btree_map(map)
    }
}

// TODO: separate VM data from parser data

/// Built-in KikkoScript datatypes.
///
/// Cold/wide variants (`ProtocolMethod`, `Effect`, `Label`) are boxed so every
/// `Data` value stays compact (`<= 32` bytes in 100% safe Rust).
#[derive(Clone, PartialEq)]
pub enum Data {
    // KikkoScript Data (Atomic)
    /// Float Numbers, represented as double-precision floating points.
    Float(f64),
    // TODO: arbitrary precision integers.
    /// Integers, currently 64-bit.
    Integer(i64),
    /// Exact normalized rational number (`i128 / u128`, boxed to stay <= 32B).
    Rat(Box<Rat>),

    /// A boolean, like true or false.
    Boolean(bool),
    /// A UTF-8 encoded string.
    String(String),
    /// Copy-on-write immutable byte buffer `Bytes`.
    Bytes(Arc<Vec<u8>>),
    /// Copy-on-write dense contiguous `f64` array `F64Array`.
    FloatArray(Arc<Vec<f64>>),

    /// Represents a function, i.e. some bytecode without a context.
    Lambda(Arc<Lambda>),

    /// Some bytecode with a context that can be run.
    Closure(Box<Closure>),

    /// First-class built-in pure VM primitive (e.g. `map-assoc`, `set-union`).
    Builtin(Builtin),

    /// A lexically scoped open protocol handle (`protocol Describe = { ... }`).
    Protocol(ProtocolHandle),

    /// A first-class callable method bound to a [`ProtocolHandle`].
    ProtocolMethod(Box<(ProtocolRef, String)>),

    /// A first-class algebraic effect handle with a generative nominal
    /// [`EffectId`] that yields to an enclosing `handle` block or host
    /// scheduler when invoked.
    Effect(Box<(EffectId, String)>),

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
    Label(Box<(String, Data)>),

    // TODO: equivalence between Unit and Tuple(vec![])?

    // Compound Datatypes
    /// The empty Tuple
    Unit, // an empty typle
    /// A non-empty Tuple.
    Tuple(Vec<Data>),
    /// A growable copy-on-write list `[a, b, c]`.
    List(Arc<Vec<Data>>),
    /// A copy-on-write structural record (and module export map) `{ x: 1, y: 2 }`.
    Record(Arc<RecordData>),
    /// Copy-on-write immutable associative map `Map k v`.
    Map(Arc<BTreeMap<Data, Data>>),
    /// Copy-on-write immutable ordered set `Set a`.
    Set(Arc<BTreeSet<Data>>),
    /// Opaque, safe `Send + Sync` Rust host object (`DBPool`, `Regex`, etc.).
    UserData(UserDataHandle),
    /// First-class inline native Rust callback registered by [`Host::with_fn`].
    HostFn(HostFnHandle),
    // ArbInt(ArbInt),
}

const _: () = assert!(core::mem::size_of::<Data>() <= 32);

impl Data {
    /// Convenience constructor for an opaque Rust [`UserDataHandle`].
    pub fn user_data<T: Any + Send + Sync + 'static>(value: T) -> Data {
        Data::UserData(UserDataHandle::new(value))
    }

    /// Attempts to borrow an opaque [`Data::UserData`] payload as `&T`.
    pub fn downcast_user_data<T: Any + Send + Sync + 'static>(&self) -> Option<&T> {
        match self {
            Data::UserData(handle) => handle.downcast_ref::<T>(),
            _ => None,
        }
    }

    /// Convenience constructor for a first-class native Rust [`Data::HostFn`].
    pub fn host_fn<F>(name: impl Into<String>, func: F) -> Data
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        Data::HostFn(HostFnHandle::new(name, func))
    }
    /// Convenience constructor for a nominal `Data::Label`.
    pub fn label(name: impl Into<String>, value: Data) -> Data {
        Data::Label(Box::new((name.into(), value)))
    }

    /// Convenience constructor for a first-class `Data::Effect`.
    pub fn effect(id: EffectId, name: impl Into<String>) -> Data {
        Data::Effect(Box::new((id, name.into())))
    }

    /// Convenience constructor for a `Data::ProtocolMethod`.
    pub fn protocol_method(proto: ProtocolRef, method: impl Into<String>) -> Data {
        Data::ProtocolMethod(Box::new((proto, method.into())))
    }

    /// Convenience constructor for a copy-on-write `Data::List`.
    pub fn list(items: Vec<Data>) -> Data {
        Data::List(Arc::new(items))
    }

    /// Convenience constructor for a copy-on-write `Data::Record`.
    pub fn record(fields: BTreeMap<String, Data>) -> Data {
        Data::Record(Arc::new(RecordData::from_btree_map(fields)))
    }

    /// Convenience constructor for a copy-on-write `Data::Record` directly from
    /// key/value pairs (avoids `BTreeMap` allocation for `<= 8` fields).
    pub fn record_from_pairs(pairs: Vec<(String, Data)>) -> Data {
        Data::Record(Arc::new(RecordData::from_pairs(pairs)))
    }

    /// Convenience constructor for a copy-on-write `Data::Map`.
    pub fn map(entries: BTreeMap<Data, Data>) -> Data {
        Data::Map(Arc::new(entries))
    }

    /// Convenience constructor for a copy-on-write `Data::Set`.
    pub fn set(items: BTreeSet<Data>) -> Data {
        Data::Set(Arc::new(items))
    }

    /// Convenience constructor for an exact `Data::Rat`.
    pub fn rat(r: Rat) -> Data {
        Data::Rat(Box::new(r))
    }

    /// Convenience constructor for a copy-on-write `Data::Bytes`.
    pub fn bytes(buf: Vec<u8>) -> Data {
        Data::Bytes(Arc::new(buf))
    }

    /// Convenience constructor for a copy-on-write dense `Data::FloatArray`.
    pub fn float_array(vals: Vec<f64>) -> Data {
        Data::FloatArray(Arc::new(vals))
    }

    fn discriminant_rank(&self) -> u8 {
        match self {
            Data::Unit => 0,
            Data::Boolean(_) => 1,
            Data::Integer(_) => 2,
            Data::Float(_) => 3,
            Data::Rat(_) => 4,
            Data::String(_) => 5,
            Data::Bytes(_) => 6,
            Data::FloatArray(_) => 7,
            Data::Kind(_) => 8,
            Data::Label(_) => 9,
            Data::Tuple(_) => 10,
            Data::List(_) => 11,
            Data::Record(_) => 12,
            Data::Map(_) => 13,
            Data::Set(_) => 14,
            Data::Effect(_) => 15,
            Data::Builtin(_) => 16,
            Data::Lambda(_) => 17,
            Data::Closure(_) => 18,
            Data::Continuation(_) => 19,
            Data::RestartInvoker(_) => 20,
            Data::RestartChecker(_) => 21,
            Data::Decliner(_) => 22,
            Data::Protocol(_) => 23,
            Data::ProtocolMethod(_) => 24,
            Data::UserData(_) => 25,
            Data::HostFn(_) => 26,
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
            (Data::Rat(a), Data::Rat(b)) => a.cmp(b),
            (Data::String(a), Data::String(b)) => a.cmp(b),
            (Data::Bytes(a), Data::Bytes(b)) => a.as_slice().cmp(b.as_slice()),
            (Data::FloatArray(a), Data::FloatArray(b)) => {
                for (x, y) in a.iter().zip(b.iter()) {
                    let ord = if *x == 0.0 && *y == 0.0 {
                        Ordering::Equal
                    } else {
                        x.total_cmp(y)
                    };
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
                a.len().cmp(&b.len())
            }
            (Data::Kind(a), Data::Kind(b)) => a.cmp(b),
            (Data::Label(a), Data::Label(b)) => a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)),
            (Data::Tuple(a), Data::Tuple(b)) => a.cmp(b),
            (Data::List(a), Data::List(b)) => a.as_slice().cmp(b.as_slice()),
            (Data::Record(a), Data::Record(b)) => a.as_ref().cmp(b.as_ref()),
            (Data::Map(a), Data::Map(b)) => a.as_ref().cmp(b.as_ref()),
            (Data::Set(a), Data::Set(b)) => a.as_ref().cmp(b.as_ref()),
            (Data::Effect(a), Data::Effect(b)) => a.0 .0.cmp(&b.0 .0).then_with(|| a.1.cmp(&b.1)),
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
            (Data::ProtocolMethod(a), Data::ProtocolMethod(b)) => {
                a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1))
            }
            (Data::UserData(a), Data::UserData(b)) => a.cmp(b),
            (Data::HostFn(a), Data::HostFn(b)) => a.cmp(b),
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
            Data::Rat(r) => write!(f, "{}", r),
            Data::Boolean(b) => {
                write!(f, "{}", if *b { "True" } else { "False" })
            }
            Data::String(s) => write!(f, "{}", s),
            Data::Bytes(buf) => {
                write!(f, "#<bytes {}:", buf.len())?;
                for b in buf.iter().take(16) {
                    write!(f, " {:02x}", b)?;
                }
                if buf.len() > 16 {
                    write!(f, " ...")?;
                }
                write!(f, ">")
            }
            Data::FloatArray(vals) => write!(
                f,
                "f64[{}]",
                vals.iter()
                    .map(|v| format!("{}", v))
                    .collect::<Vec<String>>()
                    .join(", ")
            ),
            Data::Lambda(_) => write!(f, "Lambda"),
            Data::Closure(_) => write!(f, "Function"),
            Data::Builtin(b) => write!(f, "Builtin({})", b.name()),
            Data::Protocol(p) => write!(f, "Protocol({})", p.0.name),
            Data::ProtocolMethod(pm) => write!(f, "ProtocolMethod({}.{})", pm.0.name(), pm.1),
            Data::Effect(eff) => write!(f, "Effect({})", eff.1),
            Data::Continuation(_) => write!(f, "Continuation"),
            Data::RestartInvoker(_) => write!(f, "RestartInvoker"),
            Data::RestartChecker(_) => write!(f, "RestartChecker"),
            Data::Decliner(_) => write!(f, "Decliner"),
            Data::Kind(n) => write!(f, "{}", n),
            Data::Label(lbl) => {
                if lbl.1 == Data::Unit {
                    write!(f, "{}", lbl.0)
                } else {
                    write!(f, "{} {}", lbl.0, lbl.1)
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
            Data::UserData(u) => write!(f, "UserData({})", u.type_name()),
            Data::HostFn(hf) => write!(f, "HostFn({})", hf.name()),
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
            Data::Rat(r) => write!(f, "Rat({})", r),
            Data::Boolean(b) => write!(f, "Boolean({:?})", b),
            Data::String(s) => write!(f, "String({:?})", s),
            Data::Bytes(b) => write!(f, "Bytes({:?})", b),
            Data::FloatArray(vals) => write!(f, "FloatArray({:?})", vals),
            Data::Lambda(_) => write!(f, "Function(...)"),
            Data::Closure(_c) => write!(f, "Closure(...)"),
            Data::Builtin(b) => write!(f, "Builtin({:?})", b),
            Data::Protocol(p) => write!(f, "Protocol({:?})", p),
            Data::ProtocolMethod(pm) => write!(f, "ProtocolMethod({:?}, {:?})", pm.0, pm.1),
            Data::Effect(eff) => write!(f, "Effect({}, {:?})", eff.0 .0, eff.1),
            Data::Continuation(_) => write!(f, "Continuation(...)"),
            Data::RestartInvoker(_) => write!(f, "RestartInvoker(...)"),
            Data::RestartChecker(r) => write!(f, "RestartChecker({:?})", r),
            Data::Decliner(_) => write!(f, "Decliner(...)"),
            Data::Kind(n) => write!(f, "Kind({:?})", n),
            Data::Label(lbl) => write!(f, "Label({:?}, {:?})", lbl.0, lbl.1),
            Data::Unit => write!(f, "Unit"),
            Data::Tuple(t) => write!(f, "Tuple({:?})", t),
            Data::List(items) => write!(f, "List({:?})", items),
            Data::Record(fields) => write!(f, "Record({:?})", fields),
            Data::Map(entries) => write!(f, "Map({:?})", entries),
            Data::Set(items) => write!(f, "Set({:?})", items),
            Data::UserData(u) => write!(f, "{:?}", u),
            Data::HostFn(hf) => write!(f, "{:?}", hf),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_data_and_small_record_promotion() {
        assert!(std::mem::size_of::<Data>() <= 32);

        let mut rec = RecordData::from_pairs(vec![
            ("b".into(), Data::Integer(2)),
            ("a".into(), Data::Integer(1)),
        ]);
        assert!(matches!(rec, RecordData::Small(_)));
        assert_eq!(rec.get("a"), Some(&Data::Integer(1)));
        assert_eq!(rec.get("b"), Some(&Data::Integer(2)));

        // Growing past SMALL_RECORD_LIMIT promotes cleanly to Large while
        // preserving exact structural equality and sorted iteration order.
        let mut expected = BTreeMap::new();
        expected.insert("a".into(), Data::Integer(1));
        expected.insert("b".into(), Data::Integer(2));
        for i in 0..10 {
            let k = format!("k{:02}", i);
            rec.insert(k.clone(), Data::Integer(i));
            expected.insert(k, Data::Integer(i));
        }
        assert!(matches!(rec, RecordData::Large(_)));
        assert_eq!(rec.len(), 12);
        let keys: Vec<String> = rec.keys().cloned().collect();
        let expected_keys: Vec<String> = expected.keys().cloned().collect();
        assert_eq!(keys, expected_keys);
        assert_eq!(rec, RecordData::Large(expected));
    }
}
