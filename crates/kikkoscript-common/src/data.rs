use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::{
    any::Any,
    cmp::Ordering,
    fmt::{Debug, Display, Formatter, Result, Write as FmtWrite},
    hash::Hash,
    ops::Deref,
    sync::atomic::{AtomicU64, Ordering as AtomicOrdering},
};

static NEXT_HANDLE_ID: AtomicU64 = AtomicU64::new(1);

use crate::{
    closure::Closure,
    effect::EffectId,
    lambda::Lambda,
    rat::Rat,
    regex::RegexProgram,
    sync::Lock,
};

/// Newtype wrapper for passing [`Data::Bytes`] across Rust's [`Inject`](crate::Inject) boundary
/// without colliding with `Vec<T>` -> [`Data::List`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bytes(pub Vec<u8>);

/// Newtype wrapper for passing dense contiguous [`Data::FloatArray`] across Rust's
/// [`Inject`](crate::Inject) boundary without colliding with `Vec<f64>` -> [`Data::List`].
#[derive(Debug, Clone, PartialEq)]
pub struct FloatArray(pub Vec<f64>);

/// Nominal opaque sealing provenance attached to runtime [`Data::Record`] and
/// [`Data::Label`] values constructed inside a module declaring an `opaque`
/// type or record.
///
/// Outside the declaring lexical scope (`scope_id` absent from `active_scopes`),
/// `inspect`, REPL output, `to-string`, and error previews render the value as
/// `#<Opaque TypeName>` without exposing internal fields or payload.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OpaqueTag {
    pub type_name: Arc<str>,
    pub scope_id: u64,
}

impl OpaqueTag {
    /// Creates a new [`OpaqueTag`] with the given nominal type display name and
    /// runtime module-instance scope ID.
    #[inline]
    pub fn new(type_name: impl Into<Arc<str>>, scope_id: u64) -> Self {
        Self {
            type_name: type_name.into(),
            scope_id,
        }
    }
}

/// Zeroizes a mutable byte slice without `unsafe` using `core::hint::black_box`
/// plus a `SeqCst` compiler fence so dead-store elimination cannot elide the wipe.
#[inline(never)]
fn zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        *b = core::hint::black_box(0u8);
    }
    core::hint::black_box(&mut *buf);
    core::sync::atomic::compiler_fence(AtomicOrdering::SeqCst);
}

struct SecretBytesInner {
    bytes: Box<[u8]>,
}

impl Drop for SecretBytesInner {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
    }
}

/// Zeroize-on-drop immutable secret byte buffer (`8` bytes inline on 64-bit
/// targets).
///
/// - Wipes its heap buffer on final `Drop` (`core::hint::black_box` + `SeqCst`
///   compiler fence).
/// - Always formats as `"#<secret-bytes>"` in `Display`, `Debug`, `inspect`,
///   and error previews without exposing byte contents or length.
/// - Implements constant-time content comparison in [`Self::ct_eq`],
///   [`Self::ct_cmp`], [`PartialEq`], [`Eq`], and [`Ord`] so equality or
///   ordering checks never short-circuit on differing secret bytes.
#[derive(Clone)]
pub struct SecretBytes(Arc<SecretBytesInner>);

const _: () = assert!(core::mem::size_of::<SecretBytes>() <= 8);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<SecretBytes>() == 8);

impl SecretBytes {
    /// Wraps `bytes` in a zeroize-on-drop [`SecretBytes`] without leaving
    /// unzeroized slack capacity behind when `bytes.len() < bytes.capacity()`.
    pub fn new(mut bytes: Vec<u8>) -> Self {
        let boxed = if bytes.len() == bytes.capacity() {
            bytes.into_boxed_slice()
        } else {
            let exact: Box<[u8]> = Box::from(bytes.as_slice());
            let cap = bytes.capacity();
            bytes.resize(cap, 0u8);
            zeroize_bytes(&mut bytes);
            drop(bytes);
            exact
        };
        SecretBytes(Arc::new(SecretBytesInner { bytes: boxed }))
    }

    /// Copies `slice` into a freshly allocated exact-size [`SecretBytes`].
    pub fn from_slice(slice: &[u8]) -> Self {
        SecretBytes(Arc::new(SecretBytesInner {
            bytes: Box::from(slice),
        }))
    }

    /// Borrows the raw secret bytes explicitly.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.0.bytes
    }

    /// Returns the byte length of the secret buffer.
    #[inline]
    pub fn len(&self) -> usize {
        self.0.bytes.len()
    }

    /// Returns `true` if the secret buffer has length 0.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.bytes.is_empty()
    }

    /// Returns the number of live `Arc` handles referencing this secret buffer.
    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    /// Returns `true` if `self` and `other` reference the same backing allocation.
    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// Returns `(ptr, len)` for heap accounting and DAG deduplication.
    #[inline]
    pub fn heap_identity(&self) -> (usize, usize) {
        (Arc::as_ptr(&self.0) as usize, self.0.bytes.len())
    }

    /// Constant-time equality over byte contents (never short-circuits on
    /// differing bytes). Length inequality returns `false`.
    #[inline(never)]
    pub fn ct_eq(&self, other: &Self) -> bool {
        let a = self.as_bytes();
        let b = other.as_bytes();
        if a.len() != b.len() {
            return false;
        }
        let mut diff = 0u8;
        for (&x, &y) in a.iter().zip(b.iter()) {
            diff |= core::hint::black_box(x ^ y);
        }
        core::hint::black_box(diff) == 0
    }

    /// Constant-time shortlex total ordering over equal-length buffers: compares
    /// length first, then scans every byte branchlessly using bit operations so
    /// differing content bytes never alter control flow.
    #[inline(never)]
    pub fn ct_cmp(&self, other: &Self) -> Ordering {
        let a = self.as_bytes();
        let b = other.as_bytes();
        let len_ord = a.len().cmp(&b.len());
        if len_ord != Ordering::Equal {
            return len_ord;
        }
        let mut seen_diff = 0u8;
        let mut is_less = 0u8;
        for (&x, &y) in a.iter().zip(b.iter()) {
            let x = core::hint::black_box(x);
            let y = core::hint::black_box(y);
            let ne = x ^ y;
            let ne_nonzero = ((ne | ne.wrapping_neg()) >> 7) & 1;
            let ne_mask = ne_nonzero.wrapping_neg();
            let first_diff = (!seen_diff) & ne_mask;
            let lt_bit = (((x as u16).wrapping_sub(y as u16)) >> 8) as u8 & 1;
            is_less |= first_diff & lt_bit;
            seen_diff |= ne_mask;
        }
        let seen_diff = core::hint::black_box(seen_diff);
        let is_less = core::hint::black_box(is_less);
        if seen_diff == 0 {
            Ordering::Equal
        } else if is_less != 0 {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }
}

impl PartialEq for SecretBytes {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.ct_eq(other)
    }
}

impl Eq for SecretBytes {}

impl Ord for SecretBytes {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.ct_cmp(other)
    }
}

impl PartialOrd for SecretBytes {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for SecretBytes {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.as_bytes().hash(state);
    }
}

impl Display for SecretBytes {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("#<secret-bytes>")
    }
}

impl Debug for SecretBytes {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("#<secret-bytes>")
    }
}

pub use crate::builtins::Builtin;

/// Inner storage for a partially applied curried [`Builtin`] (`map-assoc 'k'`).
#[derive(Clone, Debug)]
pub(crate) struct PartialBuiltinInner {
    pub(crate) builtin: Builtin,
    pub(crate) args: Vec<Data>,
}

/// Compact `Arc`-wrapped partial application of a multi-argument curried
/// [`Builtin`] (occupies 8 bytes inside [`Data`], keeping `Data` at 24 bytes).
#[derive(Clone, Debug)]
pub struct PartialBuiltin(pub(crate) Arc<PartialBuiltinInner>);

impl PartialBuiltin {
    pub fn new(builtin: Builtin, args: Vec<Data>) -> Self {
        PartialBuiltin(Arc::new(PartialBuiltinInner { builtin, args }))
    }

    #[inline]
    pub fn builtin(&self) -> Builtin {
        self.0.builtin
    }

    #[inline]
    pub fn args(&self) -> &[Data] {
        &self.0.args
    }

    #[inline]
    pub fn backing_ptr(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// Consumes this [`PartialBuiltin`], moving its argument buffer out in O(1)
    /// without cloning whenever uniquely owned (`cloned == false`).
    pub fn into_parts(mut self) -> (Builtin, Vec<Data>, bool) {
        let builtin = self.0.builtin;
        if Arc::strong_count(&self.0) == 1 {
            let args = core::mem::take(&mut Arc::make_mut(&mut self.0).args);
            (builtin, args, false)
        } else {
            let mut v = Vec::with_capacity(builtin.arity());
            v.extend(self.0.args.iter().cloned());
            (builtin, v, true)
        }
    }
}

impl Drop for PartialBuiltin {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) == 1 && !self.0.args.is_empty() {
            let args = core::mem::take(&mut Arc::make_mut(&mut self.0).args);
            drain_drop_stack(args);
        }
    }
}

#[cfg(feature = "std")]
#[doc(hidden)]
pub type VmContinuationBox = Box<dyn Any + Send>;
#[cfg(not(feature = "std"))]
#[doc(hidden)]
pub type VmContinuationBox = Box<dyn Any>;

/// Inner storage for [`ContinuationHandle`], pairing the one-shot slot with a
/// deterministic monotonic ID so `Ord` never depends on ASLR heap addresses.
struct ContinuationInner {
    id: u64,
    slot: Lock<Option<VmContinuationBox>>,
}

impl Debug for ContinuationInner {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("ContinuationInner")
            .field("id", &self.id)
            .finish_non_exhaustive()
    }
}

/// Opaque handle to a one-shot delimited continuation captured by an
/// in-language `handle` block (downcast inside `Fiber`).
#[derive(Clone)]
pub struct ContinuationHandle(Arc<ContinuationInner>);

impl ContinuationHandle {
    #[doc(hidden)]
    pub fn from_vm_box(value: VmContinuationBox) -> Self {
        ContinuationHandle(Arc::new(ContinuationInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            slot: Lock::new(Some(value)),
        }))
    }

    #[doc(hidden)]
    pub fn take_vm_box(&self) -> Option<VmContinuationBox> {
        crate::sync::lock_unpoisoned(&self.0.slot).take()
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    #[inline]
    pub fn id(&self) -> u64 {
        self.0.id
    }
}

impl Debug for ContinuationHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "ContinuationHandle")
    }
}

impl PartialEq for ContinuationHandle {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id
    }
}

impl Eq for ContinuationHandle {}

impl Ord for ContinuationHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.id.cmp(&other.0.id)
    }
}

impl PartialOrd for ContinuationHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Inner storage for [`UserDataHandle`], boxed behind a thin `Arc` pointer so
/// [`Data::UserData`] occupies only 8 bytes inside [`Data`].
pub(crate) struct UserDataInner {
    id: u64,
    type_name: &'static str,
    value: Box<dyn Any + Send + Sync>,
}

impl Debug for UserDataInner {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("UserDataInner")
            .field("id", &self.id)
            .field("type_name", &self.type_name)
            .finish_non_exhaustive()
    }
}

/// Safe, opaque, `Send + Sync` handle to an arbitrary Rust value (`DBPool`,
/// `Regex`, `HttpClient`, etc.) passed into and returned from KikkoScript
/// scripts without serialization or `unsafe` code.
#[derive(Clone)]
pub struct UserDataHandle(Arc<UserDataInner>);

impl UserDataHandle {
    /// Wraps any `Send + Sync + 'static` Rust value into an opaque handle.
    pub fn new<T: Any + Send + Sync + 'static>(value: T) -> Self {
        UserDataHandle(Arc::new(UserDataInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            type_name: core::any::type_name::<T>(),
            value: Box::new(value),
        }))
    }

    /// Returns the deterministic monotonic creation ID of this handle.
    #[inline]
    pub fn id(&self) -> u64 {
        self.0.id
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
        self.0.id == other.0.id
    }
}

impl Eq for UserDataHandle {}

impl Ord for UserDataHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.id.cmp(&other.0.id)
    }
}

impl PartialOrd for UserDataHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

type UnaryHostCallback =
    Box<dyn Fn(Data) -> core::result::Result<Data, String> + Send + Sync>;
type CurriedHostCallback =
    Arc<dyn Fn(Vec<Data>) -> core::result::Result<Data, String> + Send + Sync>;

enum HostFnCallback {
    Unary(UnaryHostCallback),
    Curried {
        arity: u8,
        applied: Box<[Data]>,
        func: CurriedHostCallback,
    },
}

/// Inner storage for [`HostFnHandle`], boxed behind a thin `Arc` pointer so
/// [`Data::HostFn`] occupies only 8 bytes inside [`Data`].
pub(crate) struct HostFnInner {
    id: u64,
    name: String,
    is_pure: bool,
    callback: HostFnCallback,
}

impl Debug for HostFnInner {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let mut ds = f.debug_struct("HostFnInner");
        ds.field("id", &self.id)
            .field("name", &self.name)
            .field("is_pure", &self.is_pure);
        if let HostFnCallback::Curried { arity, applied, .. } = &self.callback {
            ds.field("arity", arity).field("applied_len", &applied.len());
        }
        ds.finish_non_exhaustive()
    }
}

/// First-class native Rust function callable directly inline from KikkoScript
/// (`Fiber::call`) with zero effect-suspension overhead.
#[derive(Clone)]
pub struct HostFnHandle(Arc<HostFnInner>);

impl HostFnHandle {
    /// Wraps a pure deterministic `Send + Sync + 'static` Rust callback into a
    /// callable handle.
    pub fn new<F>(name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        HostFnHandle(Arc::new(HostFnInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            name: name.into(),
            is_pure: true,
            callback: HostFnCallback::Unary(Box::new(func)),
        }))
    }

    /// Wraps a stateful or non-parallelizable `Send + Sync + 'static` Rust
    /// callback into a callable handle rejected by `std.par` / `Host::par_call`.
    pub fn new_impure<F>(name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        HostFnHandle(Arc::new(HostFnInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            name: name.into(),
            is_pure: false,
            callback: HostFnCallback::Unary(Box::new(func)),
        }))
    }

    /// Wraps a multi-argument curried `Send + Sync + 'static` Rust callback
    /// expecting `arity` arguments (`>= 1`). Calling [`HostFnHandle::invoke`] or
    /// [`HostFnHandle::invoke_many`] with fewer than `arity` arguments returns a
    /// new partially applied [`Data::HostFn`] sharing the underlying callback
    /// `Arc` and preserving `name` and `is_pure`.
    pub fn new_curried<F>(name: impl Into<String>, arity: u8, is_pure: bool, func: F) -> Self
    where
        F: Fn(Vec<Data>) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        HostFnHandle(Arc::new(HostFnInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            name: name.into(),
            is_pure,
            callback: HostFnCallback::Curried {
                arity: arity.max(1),
                applied: Box::new([]),
                func: Arc::new(func),
            },
        }))
    }

    /// Returns the deterministic monotonic creation ID of this handle.
    #[inline]
    pub fn id(&self) -> u64 {
        self.0.id
    }

    /// Returns whether this native callback is marked pure/parallel-safe.
    #[inline]
    pub fn is_pure(&self) -> bool {
        self.0.is_pure
    }

    /// Returns the diagnostic name of this native host function.
    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// Returns the number of arguments still required before this native host
    /// function saturates and executes (`1` for unary handles).
    #[inline]
    pub fn remaining_arity(&self) -> usize {
        match &self.0.callback {
            HostFnCallback::Unary(_) => 1,
            HostFnCallback::Curried { arity, applied, .. } => {
                (*arity as usize).saturating_sub(applied.len()).max(1)
            }
        }
    }

    /// Returns the slice of already partially applied arguments captured inside
    /// a curried handle (empty for unary or unapplied handles).
    #[inline]
    pub fn captured_args(&self) -> &[Data] {
        match &self.0.callback {
            HostFnCallback::Unary(_) => &[],
            HostFnCallback::Curried { applied, .. } => applied,
        }
    }

    /// Returns the backing `Arc` allocation address of this handle.
    #[inline]
    pub fn backing_ptr(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    /// Returns the strong reference count of this handle's backing `Arc`.
    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    fn with_captured_args_inner(&self, new_applied: Vec<Data>, preserve_id: bool) -> Option<Self> {
        match &self.0.callback {
            HostFnCallback::Unary(_) => {
                if new_applied.is_empty() {
                    Some(self.clone())
                } else {
                    None
                }
            }
            HostFnCallback::Curried {
                arity,
                applied,
                func,
            } => {
                if new_applied.len() != applied.len() {
                    return None;
                }
                let id = if preserve_id {
                    self.0.id
                } else {
                    NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed)
                };
                Some(HostFnHandle(Arc::new(HostFnInner {
                    id,
                    name: self.0.name.clone(),
                    is_pure: self.0.is_pure,
                    callback: HostFnCallback::Curried {
                        arity: *arity,
                        applied: new_applied.into_boxed_slice(),
                        func: Arc::clone(func),
                    },
                })))
            }
        }
    }

    /// Clones this handle while replacing its partially applied argument buffer
    /// (used by deterministic `EffectTrace` replay snapshotting).
    ///
    /// Returns `None` if `new_applied.len()` does not match the handle's
    /// existing captured argument count (`0` for unary handles), preserving the
    /// `applied.len() < arity` invariant on curried handles.
    #[doc(hidden)]
    pub fn with_captured_args(&self, new_applied: Vec<Data>) -> Option<Self> {
        self.with_captured_args_inner(new_applied, false)
    }

    /// Clones this handle while replacing its partially applied argument buffer
    /// and preserving `self.0.id` (used by `RecGroup` ownership stripping and
    /// re-attachment so repeated loads retain `PartialEq` and `Ord` identity
    /// while allocating a fresh `Arc<HostFnInner>` for copy-on-write isolation).
    ///
    /// Returns `None` if `new_applied.len()` does not match the handle's
    /// existing captured argument count (`0` for unary handles), preserving the
    /// `applied.len() < arity` invariant on curried handles.
    pub(crate) fn with_captured_args_preserving_id(&self, new_applied: Vec<Data>) -> Option<Self> {
        self.with_captured_args_inner(new_applied, true)
    }

    /// Invokes the underlying native Rust function with a single argument `arg`,
    /// returning a partially applied [`Data::HostFn`] when a curried callback
    /// still expects additional arguments.
    #[inline]
    pub fn invoke(&self, arg: Data) -> core::result::Result<Data, String> {
        match &self.0.callback {
            HostFnCallback::Unary(f) => f(arg),
            HostFnCallback::Curried {
                arity,
                applied,
                func,
            } => {
                let total_arity = *arity as usize;
                let next_len = applied.len() + 1;
                let mut all = Vec::with_capacity(next_len);
                all.extend(applied.iter().cloned());
                all.push(arg);
                if next_len < total_arity {
                    Ok(Data::HostFn(HostFnHandle(Arc::new(HostFnInner {
                        id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
                        name: self.0.name.clone(),
                        is_pure: self.0.is_pure,
                        callback: HostFnCallback::Curried {
                            arity: *arity,
                            applied: all.into_boxed_slice(),
                            func: Arc::clone(func),
                        },
                    }))))
                } else {
                    func(all)
                }
            }
        }
    }

    /// Invokes the underlying native Rust function with `args` in left-to-right
    /// application order. For saturated curried calls (`applied.len() + args.len() == arity`)
    /// this executes directly with zero intermediate handle allocations; for
    /// under-saturated calls it allocates a single partially applied handle.
    pub fn invoke_many(&self, args: Vec<Data>) -> core::result::Result<Data, String> {
        if args.is_empty() {
            return Ok(Data::HostFn(self.clone()));
        }
        match &self.0.callback {
            HostFnCallback::Unary(f) => {
                if args.len() == 1 {
                    f(args.into_iter().next().unwrap())
                } else {
                    Err(alloc::format!(
                        "Host function `{}` expects 1 argument, received {}",
                        self.0.name,
                        args.len()
                    ))
                }
            }
            HostFnCallback::Curried {
                arity,
                applied,
                func,
            } => {
                let total_arity = *arity as usize;
                let next_len = applied.len().saturating_add(args.len());
                if next_len > total_arity {
                    return Err(alloc::format!(
                        "Host function `{}` expects {} remaining argument(s), received {}",
                        self.0.name,
                        total_arity.saturating_sub(applied.len()),
                        args.len()
                    ));
                }
                let mut all = Vec::with_capacity(next_len);
                all.extend(applied.iter().cloned());
                all.extend(args);
                if next_len < total_arity {
                    Ok(Data::HostFn(HostFnHandle(Arc::new(HostFnInner {
                        id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
                        name: self.0.name.clone(),
                        is_pure: self.0.is_pure,
                        callback: HostFnCallback::Curried {
                            arity: *arity,
                            applied: all.into_boxed_slice(),
                            func: Arc::clone(func),
                        },
                    }))))
                } else {
                    func(all)
                }
            }
        }
    }
}

impl Drop for HostFnHandle {
    fn drop(&mut self) {
        if let Some(inner) = Arc::get_mut(&mut self.0) {
            if let HostFnCallback::Curried { applied, .. } = &mut inner.callback {
                if !applied.is_empty() {
                    let args = core::mem::take(applied).into_vec();
                    drain_drop_stack(args);
                }
            }
        }
    }
}

impl Debug for HostFnHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "HostFn({:?})", self.0.name)
    }
}

impl PartialEq for HostFnHandle {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id
    }
}

impl Eq for HostFnHandle {}

impl Ord for HostFnHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.id.cmp(&other.0.id)
    }
}

impl PartialOrd for HostFnHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Maximum number of fields stored in a cache-friendly flat sorted array inside
/// [`RecordData`] before automatically promoting to a [`BTreeMap`].
pub const SMALL_RECORD_LIMIT: usize = 16;

#[derive(Clone)]
enum RecordEntries {
    Small(Vec<(String, Data)>),
    Large(BTreeMap<String, Data>),
}

/// Copy-on-write storage backing [`Data::Record`].
///
/// Small records (`<= 16` fields, the overwhelming majority of KikkoScript
/// records, config entries, and condition payloads) live in a single flat
/// sorted `Vec<(String, Data)>` with zero B-tree node allocations; wider
/// records promote transparently to a [`BTreeMap`] while preserving identical
/// deterministic ordering, structural equality, and optional [`OpaqueTag`]
/// sealing provenance.
#[derive(Clone)]
pub struct RecordData {
    entries: RecordEntries,
    opaque: Option<Arc<OpaqueTag>>,
}

const _: () =
    assert!(core::mem::size_of::<Option<Arc<OpaqueTag>>>() == core::mem::size_of::<usize>());

impl RecordData {
    /// Creates an empty small record.
    pub fn empty() -> Self {
        RecordData {
            entries: RecordEntries::Small(Vec::new()),
            opaque: None,
        }
    }

    /// Builds a [`RecordData`] from a [`BTreeMap`], automatically choosing the
    /// flat small-record representation when `map.len() <= SMALL_RECORD_LIMIT`.
    pub fn from_btree_map(map: BTreeMap<String, Data>) -> Self {
        let entries = if map.len() <= SMALL_RECORD_LIMIT {
            RecordEntries::Small(map.into_iter().collect())
        } else {
            RecordEntries::Large(map)
        };
        RecordData {
            entries,
            opaque: None,
        }
    }

    /// Builds a [`RecordData`] directly from strictly ascending, unique
    /// `(key, value)` pairs without allocating an intermediate [`BTreeMap`]
    /// or re-sorting when `entries.len() <= SMALL_RECORD_LIMIT`.
    ///
    /// # Preconditions
    ///
    /// Callers must pass `entries` sorted in strictly ascending lexicographical
    /// order by key with no duplicate keys (`entries[i].0 < entries[i + 1].0`
    /// for every adjacent pair). Violating this precondition triggers a
    /// `debug_assert` in debug builds and breaks binary-search operations
    /// (`get`, `insert`, `PartialEq`, `Ord`) in release builds when
    /// `entries.len() <= SMALL_RECORD_LIMIT`. Use [`RecordData::from_pairs`]
    /// when key ordering or uniqueness is not guaranteed.
    ///
    /// Falls back safely to [`RecordData::from_btree_map`] (sorting and
    /// deduplicating into a [`BTreeMap`]) if `entries.len()` exceeds
    /// [`SMALL_RECORD_LIMIT`].
    #[inline]
    pub fn from_sorted_small(entries: Vec<(String, Data)>) -> Self {
        debug_assert!(entries.windows(2).all(|w| w[0].0 < w[1].0));
        if entries.len() <= SMALL_RECORD_LIMIT {
            RecordData {
                entries: RecordEntries::Small(entries),
                opaque: None,
            }
        } else {
            let map: BTreeMap<String, Data> = entries.into_iter().collect();
            RecordData::from_btree_map(map)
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
            RecordData {
                entries: RecordEntries::Small(entries),
                opaque: None,
            }
        } else {
            let mut map = BTreeMap::new();
            for (k, v) in pairs {
                map.insert(k, v);
            }
            RecordData::from_btree_map(map)
        }
    }

    /// Returns the optional opaque sealing provenance of this record.
    #[inline]
    pub fn opaque(&self) -> Option<&OpaqueTag> {
        self.opaque.as_deref()
    }

    /// Updates the optional opaque sealing provenance of this record in place.
    #[inline]
    pub fn set_opaque(&mut self, tag: Option<OpaqueTag>) {
        self.opaque = tag.map(Arc::new);
    }

    /// Attaches an [`OpaqueTag`] sealing provenance to this record.
    #[inline]
    pub fn with_opaque(mut self, tag: OpaqueTag) -> Self {
        self.opaque = Some(Arc::new(tag));
        self
    }

    /// Returns `true` when this record uses the flat small-record layout.
    #[inline]
    pub fn is_small(&self) -> bool {
        matches!(self.entries, RecordEntries::Small(_))
    }

    /// Returns `true` when this record uses the promoted `BTreeMap` layout.
    #[inline]
    pub fn is_large(&self) -> bool {
        matches!(self.entries, RecordEntries::Large(_))
    }

    /// Visits every field value mutably in deterministic key order.
    #[inline]
    pub(crate) fn for_each_value_mut(&mut self, mut f: impl FnMut(&mut Data)) {
        match &mut self.entries {
            RecordEntries::Small(v) => {
                for (_, val) in v.iter_mut() {
                    f(val);
                }
            }
            RecordEntries::Large(m) => {
                for val in m.values_mut() {
                    f(val);
                }
            }
        }
    }

    /// Returns the number of fields in this record.
    #[inline]
    pub fn len(&self) -> usize {
        match &self.entries {
            RecordEntries::Small(v) => v.len(),
            RecordEntries::Large(m) => m.len(),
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
        match &self.entries {
            RecordEntries::Small(v) => v
                .binary_search_by(|(k, _)| k.as_str().cmp(key))
                .ok()
                .map(|i| &v[i].1),
            RecordEntries::Large(m) => m.get(key),
        }
    }

    /// Guarded O(1) slot lookup used by `Opcode::FieldAt` and `Opcode::LoadFieldAt`.
    /// Checks `Small[slot].0 == expected_key` first, falling back transparently
    /// to `self.get(expected_key)` on slot mismatch or promoted `Large` storage.
    #[inline]
    pub fn get_at_guarded(&self, slot: usize, expected_key: &str) -> Option<&Data> {
        if let RecordEntries::Small(v) = &self.entries {
            if let Some((k, val)) = v.get(slot) {
                if k.as_bytes() == expected_key.as_bytes() {
                    return Some(val);
                }
            }
        }
        self.get(expected_key)
    }

    /// Looks up a mutable field reference by key (`O(log n)` binary search on small flat slice).
    #[inline]
    pub fn get_mut(&mut self, key: &str) -> Option<&mut Data> {
        match &mut self.entries {
            RecordEntries::Small(v) => v
                .binary_search_by(|(k, _)| k.as_str().cmp(key))
                .ok()
                .map(|i| &mut v[i].1),
            RecordEntries::Large(m) => m.get_mut(key),
        }
    }

    /// Guarded O(1) mutable slot lookup used by `Opcode::TakeFieldAt`.
    #[inline]
    pub fn get_mut_at_guarded(&mut self, slot: usize, expected_key: &str) -> Option<&mut Data> {
        match &mut self.entries {
            RecordEntries::Small(v) => {
                if v.get(slot)
                    .is_some_and(|(k, _)| k.as_bytes() == expected_key.as_bytes())
                {
                    return Some(&mut v[slot].1);
                }
                v.binary_search_by(|(k, _)| k.as_str().cmp(expected_key))
                    .ok()
                    .map(|i| &mut v[i].1)
            }
            RecordEntries::Large(m) => m.get_mut(expected_key),
        }
    }

    /// Updates an existing field in place without allocating a `String` key,
    /// allocating only if inserting a brand-new key. Preserves [`Self::opaque`]
    /// across updates and `Small -> Large` promotion.
    #[inline]
    pub fn insert_str(&mut self, key: &str, value: Data) -> Option<Data> {
        match &mut self.entries {
            RecordEntries::Small(v) => match v.binary_search_by(|(k, _)| k.as_str().cmp(key)) {
                Ok(idx) => Some(core::mem::replace(&mut v[idx].1, value)),
                Err(idx) => {
                    if v.len() < SMALL_RECORD_LIMIT {
                        v.insert(idx, (String::from(key), value));
                        None
                    } else {
                        let mut map: BTreeMap<String, Data> =
                            core::mem::take(v).into_iter().collect();
                        let prev = map.insert(String::from(key), value);
                        self.entries = RecordEntries::Large(map);
                        prev
                    }
                }
            },
            RecordEntries::Large(m) => {
                if let Some(existing) = m.get_mut(key) {
                    Some(core::mem::replace(existing, value))
                } else {
                    m.insert(String::from(key), value)
                }
            }
        }
    }

    /// Returns whether `key` is present in this record.
    #[inline]
    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    /// Inserts or updates a field in place, promoting to a `BTreeMap` if the
    /// record grows past [`SMALL_RECORD_LIMIT`]. Preserves [`Self::opaque`].
    pub fn insert(&mut self, key: String, value: Data) -> Option<Data> {
        match &mut self.entries {
            RecordEntries::Small(v) => {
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
                            self.entries = RecordEntries::Large(map);
                            prev
                        }
                    }
                }
            }
            RecordEntries::Large(m) => m.insert(key, value),
        }
    }

    /// Returns a sorted iterator over `(&String, &Data)` field entries.
    pub fn iter(&self) -> RecordIter<'_> {
        match &self.entries {
            RecordEntries::Small(v) => RecordIter::Small(v.iter()),
            RecordEntries::Large(m) => RecordIter::Large(m.iter()),
        }
    }

    /// Returns a sorted iterator over `&str` field names.
    pub fn keys(&self) -> impl Iterator<Item = &str> {
        self.iter().map(|(k, _)| k.as_str())
    }

    /// Returns a new [`RecordData`] containing every field of `self` whose key
    /// is not present in `excluded`. Preserves flat small-record storage
    /// whenever the remaining field count fits within [`SMALL_RECORD_LIMIT`].
    pub fn without_keys(&self, excluded: &[&str]) -> RecordData {
        let mut kept: Vec<(String, Data)> = Vec::with_capacity(self.len());
        for (k, v) in self.iter() {
            if !excluded.contains(&k.as_str()) {
                kept.push((k.clone(), v.clone()));
            }
        }
        let entries = if kept.len() <= SMALL_RECORD_LIMIT {
            RecordEntries::Small(kept)
        } else {
            RecordEntries::Large(kept.into_iter().collect())
        };
        RecordData {
            entries,
            opaque: None,
        }
    }

    /// Consumes `self` into a [`BTreeMap<String, Data>`].
    pub fn into_btree_map(mut self) -> BTreeMap<String, Data> {
        match &mut self.entries {
            RecordEntries::Small(v) => core::mem::take(v).into_iter().collect(),
            RecordEntries::Large(m) => core::mem::take(m),
        }
    }

    /// Clones `self` into a [`BTreeMap<String, Data>`].
    pub fn to_btree_map(&self) -> BTreeMap<String, Data> {
        match &self.entries {
            RecordEntries::Small(v) => v.iter().cloned().collect(),
            RecordEntries::Large(m) => m.clone(),
        }
    }
}

/// Deterministic sorted iterator over [`RecordData`] entries.
#[derive(Debug)]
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
        if self.opaque() != other.opaque() {
            return false;
        }
        if self.len() != other.len() {
            return false;
        }
        self.iter().eq(other.iter())
    }
}

impl Eq for RecordData {}

impl Ord for RecordData {
    fn cmp(&self, other: &Self) -> Ordering {
        self.opaque()
            .cmp(&other.opaque())
            .then_with(|| self.iter().cmp(other.iter()))
    }
}

impl PartialOrd for RecordData {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for RecordData {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        if let Some(tag) = self.opaque() {
            return write!(f, "#<Opaque {}>", tag.type_name);
        }
        f.debug_map().entries(self.iter()).finish()
    }
}

impl From<BTreeMap<String, Data>> for RecordData {
    fn from(map: BTreeMap<String, Data>) -> Self {
        RecordData::from_btree_map(map)
    }
}

impl Drop for RecordData {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        match &mut self.entries {
            RecordEntries::Small(v) => {
                if v.is_empty() {
                    return;
                }
                for (_, d) in core::mem::take(v) {
                    stack.push(d);
                }
            }
            RecordEntries::Large(m) => {
                if m.is_empty() {
                    return;
                }
                for (_, d) in core::mem::take(m) {
                    stack.push(d);
                }
            }
        }
        drain_drop_stack(stack);
    }
}

/// Maximum UTF-8 byte length stored inline inside a 16-byte [`KkStr`] with
/// zero heap allocation.
pub const KKSTR_INLINE_CAP: usize = 14;

/// Maximum slice length encodable in the 23-bit inline `(len_hi & 0x7F, len_lo)` field
/// of [`KkStrRepr::SliceSmall`] (8 MiB - 1; bit 7 of `len_hi` caches `flat_ascii`).
const KKSTR_SMALL_SLICE_MAX_LEN: usize = 0x007F_FFFF;

/// Retention-bomb threshold: slicing a window representing `<= 1/4` of a
/// `>= 4 KiB` heap string materializes a fresh owned copy so small slices of
/// any size (including `> 256` bytes) never pin huge parent buffers indefinitely.
const KKSTR_RETENTION_BACKING_THRESHOLD: usize = 4 * 1024;
const KKSTR_RETENTION_RATIO: usize = 4;

/// High-bit flag stored in `Inline::len_and_flag` and `SliceSmall::len_hi_and_flag`
/// indicating every byte is ASCII (`< 0x80`) with no `\r\n` cluster (so 1 UTF-8 byte
/// == 1 Unicode scalar == 1 UAX #29 extended grapheme cluster).
const KKSTR_FLAT_ASCII_FLAG: u8 = 0x80;

/// Returns `true` when every byte in `bytes` is strict ASCII (`< 0x80`) and
/// contains no `\r\n` sequence, guaranteeing 1 byte == 1 scalar == 1 UAX #29
/// extended grapheme cluster across the string and all of its substrings.
#[inline]
pub(crate) fn is_flat_ascii_bytes(bytes: &[u8]) -> bool {
    let mut prev_cr = false;
    for &b in bytes {
        if b >= 0x80 || (prev_cr && b == b'\n') {
            return false;
        }
        prev_cr = b == b'\r';
    }
    true
}

#[derive(Clone)]
struct LargeStrSlice {
    backing: Arc<String>,
    start: usize,
    len: usize,
    flat_ascii: bool,
}

#[derive(Clone)]
enum KkStrRepr {
    /// 0..=14 UTF-8 bytes stored inline; unused tail `len..14` always zeroed.
    /// Low 7 bits of `len_and_flag` hold byte length (`0..=14`); bit 7 caches `flat_ascii`.
    /// Layout: tag(1B) + len_and_flag(1B) + buf(14B) = 16 bytes, align 1.
    Inline {
        len_and_flag: u8,
        buf: [u8; KKSTR_INLINE_CAP],
    },
    /// Whole owned shared string (`start == 0, len == backing.len()`).
    /// Supports Vaporized in-place `push_str` via `Arc::make_mut` when unique.
    /// Layout: tag(1B) + flat_ascii(1B) + pad(6B) + Arc<String>(8B) = 16 bytes, align 8.
    Owned {
        flat_ascii: bool,
        backing: Arc<String>,
    },
    /// Zero-allocation O(1) UTF-8-boundary slice into a shared backing
    /// (`start <= u32::MAX`, `len <= 0x007F_FFFF`).
    /// Low 7 bits of `len_hi_and_flag` hold `len >> 16`; bit 7 caches `flat_ascii`.
    /// Layout: tag(1B) + len_hi_and_flag(1B) + len_lo(2B) + start(4B) + Arc<String>(8B) = 16 bytes.
    SliceSmall {
        len_hi_and_flag: u8,
        len_lo: u16,
        start: u32,
        backing: Arc<String>,
    },
    /// Fallback for slices with `start > u32::MAX` or `len >= 8 MiB`.
    /// Layout: tag(1B) + pad(7B) + Arc<LargeStrSlice>(8B) = 16 bytes, align 8.
    SliceLarge(Arc<LargeStrSlice>),
}

/// 16-byte, `#![forbid(unsafe_code)]`, `#![no_std] + alloc` copy-on-write
/// UTF-8 string with 14-byte inline SSO, cached flat-ASCII metadata for O(1)
/// grapheme indexing, Vaporized in-place append, and zero-allocation O(1) UTF-8 slicing.
#[derive(Clone)]
pub struct KkStr(KkStrRepr);

/// Backward-compatible alias for [`KkStr`].
pub type SharedString = KkStr;

const _: () = assert!(core::mem::size_of::<KkStr>() == 16);

impl KkStr {
    /// Constructs a [`KkStr`] from an owned [`String`], storing `<= 14` UTF-8
    /// bytes inline with zero heap retention.
    #[inline]
    pub fn new(s: String) -> Self {
        if s.len() <= KKSTR_INLINE_CAP {
            Self::from_inline_bytes(s.as_bytes())
        } else {
            let flat_ascii = is_flat_ascii_bytes(s.as_bytes());
            KkStr(KkStrRepr::Owned {
                flat_ascii,
                backing: Arc::new(s),
            })
        }
    }

    /// Constructs a [`KkStr`] from a borrowed UTF-8 `&str`, avoiding any heap
    /// allocation when `s.len() <= 14`.
    #[inline]
    pub fn from_str_slice(s: &str) -> Self {
        if s.len() <= KKSTR_INLINE_CAP {
            Self::from_inline_bytes(s.as_bytes())
        } else {
            let flat_ascii = is_flat_ascii_bytes(s.as_bytes());
            KkStr(KkStrRepr::Owned {
                flat_ascii,
                backing: Arc::new(s.to_string()),
            })
        }
    }

    #[inline]
    fn from_inline_bytes(bytes: &[u8]) -> Self {
        debug_assert!(bytes.len() <= KKSTR_INLINE_CAP);
        let mut buf = [0u8; KKSTR_INLINE_CAP];
        buf[..bytes.len()].copy_from_slice(bytes);
        let flag = if is_flat_ascii_bytes(bytes) {
            KKSTR_FLAT_ASCII_FLAG
        } else {
            0
        };
        KkStr(KkStrRepr::Inline {
            len_and_flag: (bytes.len() as u8) | flag,
            buf,
        })
    }

    /// Returns `true` when this string is statically known to contain only
    /// ASCII bytes (`< 0x80`) with no `\r\n` cluster (guaranteeing O(1)
    /// grapheme/scalar length and indexing: 1 byte == 1 scalar == 1 grapheme).
    #[inline]
    pub fn is_flat_ascii(&self) -> bool {
        match &self.0 {
            KkStrRepr::Inline { len_and_flag, .. } => (*len_and_flag & KKSTR_FLAT_ASCII_FLAG) != 0,
            KkStrRepr::Owned { flat_ascii, .. } => *flat_ascii,
            KkStrRepr::SliceSmall {
                len_hi_and_flag, ..
            } => (*len_hi_and_flag & KKSTR_FLAT_ASCII_FLAG) != 0,
            KkStrRepr::SliceLarge(sl) => sl.flat_ascii,
        }
    }

    /// Returns `true` when this string is stored inline (0 heap bytes).
    #[inline]
    pub fn is_inline(&self) -> bool {
        matches!(self.0, KkStrRepr::Inline { .. })
    }

    /// Returns the UTF-8 byte length in O(1) time without UTF-8 validation.
    #[inline]
    pub fn len(&self) -> usize {
        match &self.0 {
            KkStrRepr::Inline { len_and_flag, .. } => (*len_and_flag & !KKSTR_FLAT_ASCII_FLAG) as usize,
            KkStrRepr::Owned { backing, .. } => backing.len(),
            KkStrRepr::SliceSmall {
                len_hi_and_flag,
                len_lo,
                ..
            } => (((*len_hi_and_flag & !KKSTR_FLAT_ASCII_FLAG) as usize) << 16) | (*len_lo as usize),
            KkStrRepr::SliceLarge(sl) => sl.len,
        }
    }

    /// Returns `true` if the string has byte length 0.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the raw UTF-8 bytes in O(1) time with zero validation overhead.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match &self.0 {
            KkStrRepr::Inline { len_and_flag, buf } => {
                &buf[..(*len_and_flag & !KKSTR_FLAT_ASCII_FLAG) as usize]
            }
            KkStrRepr::Owned { backing, .. } => backing.as_bytes(),
            KkStrRepr::SliceSmall {
                len_hi_and_flag,
                len_lo,
                start,
                backing,
            } => {
                let start = *start as usize;
                let len =
                    (((*len_hi_and_flag & !KKSTR_FLAT_ASCII_FLAG) as usize) << 16) | (*len_lo as usize);
                &backing.as_bytes()[start..start + len]
            }
            KkStrRepr::SliceLarge(sl) => &sl.backing.as_bytes()[sl.start..sl.start + sl.len],
        }
    }

    /// Returns a borrowed `&str` view of this string.
    #[inline]
    pub fn as_str(&self) -> &str {
        match &self.0 {
            KkStrRepr::Inline { len_and_flag, buf } => {
                let len = (*len_and_flag & !KKSTR_FLAT_ASCII_FLAG) as usize;
                core::str::from_utf8(&buf[..len]).expect("KkStr inline UTF-8 invariant")
            }
            KkStrRepr::Owned { backing, .. } => backing.as_str(),
            KkStrRepr::SliceSmall {
                len_hi_and_flag,
                len_lo,
                start,
                backing,
            } => {
                let start = *start as usize;
                let len =
                    (((*len_hi_and_flag & !KKSTR_FLAT_ASCII_FLAG) as usize) << 16) | (*len_lo as usize);
                &backing.as_str()[start..start + len]
            }
            KkStrRepr::SliceLarge(sl) => &sl.backing.as_str()[sl.start..sl.start + sl.len],
        }
    }

    /// Returns the strong reference count of the underlying heap allocation,
    /// or `1` for inline strings.
    #[inline]
    pub fn strong_count(&self) -> usize {
        match &self.0 {
            KkStrRepr::Inline { .. } => 1,
            KkStrRepr::Owned { backing, .. } => Arc::strong_count(backing),
            KkStrRepr::SliceSmall { backing, .. } => Arc::strong_count(backing),
            KkStrRepr::SliceLarge(sl) => Arc::strong_count(&sl.backing),
        }
    }

    /// Fast O(1) identity equality check: returns `true` only when both values
    /// are guaranteed equal (either identical inline bytes or identical slice
    /// window `(backing, start, len)` into the same `Arc<String>`).
    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (
                KkStrRepr::Inline {
                    len_and_flag: l1,
                    buf: b1,
                },
                KkStrRepr::Inline {
                    len_and_flag: l2,
                    buf: b2,
                },
            ) => (*l1 & !KKSTR_FLAT_ASCII_FLAG) == (*l2 & !KKSTR_FLAT_ASCII_FLAG) && b1 == b2,
            (KkStrRepr::Owned { backing: a, .. }, KkStrRepr::Owned { backing: b, .. }) => {
                Arc::ptr_eq(a, b)
            }
            (
                KkStrRepr::SliceSmall {
                    len_hi_and_flag: h1,
                    len_lo: l1,
                    start: s1,
                    backing: b1,
                },
                KkStrRepr::SliceSmall {
                    len_hi_and_flag: h2,
                    len_lo: l2,
                    start: s2,
                    backing: b2,
                },
            ) => {
                (*h1 & !KKSTR_FLAT_ASCII_FLAG) == (*h2 & !KKSTR_FLAT_ASCII_FLAG)
                    && l1 == l2
                    && s1 == s2
                    && Arc::ptr_eq(b1, b2)
            }
            (KkStrRepr::SliceLarge(a), KkStrRepr::SliceLarge(b)) => {
                Arc::ptr_eq(a, b)
                    || (Arc::ptr_eq(&a.backing, &b.backing) && a.start == b.start && a.len == b.len)
            }
            _ => false,
        }
    }

    /// Returns `(backing_arc_ptr, backing_len)` for heap-backed strings, or
    /// `None` for inline SSO strings (which carry no heap allocation).
    /// Used for heap-backing memory deduplication (e.g. `charge_host_value`).
    #[inline]
    pub fn heap_identity(&self) -> Option<(usize, usize)> {
        match &self.0 {
            KkStrRepr::Inline { .. } => None,
            KkStrRepr::Owned { backing: b, .. } | KkStrRepr::SliceSmall { backing: b, .. } => {
                Some((Arc::as_ptr(b) as usize, b.len()))
            }
            KkStrRepr::SliceLarge(sl) => Some((Arc::as_ptr(&sl.backing) as usize, sl.backing.len())),
        }
    }

    /// Returns `(slice_data_ptr, slice_len)` for heap-backed strings, uniquely
    /// identifying the exact byte slice (never colliding across distinct
    /// substrings sliced from the same `Arc<String>` backing).
    #[inline]
    pub fn slice_identity(&self) -> Option<(usize, usize)> {
        match &self.0 {
            KkStrRepr::Inline { .. } => None,
            KkStrRepr::Owned { .. } | KkStrRepr::SliceSmall { .. } | KkStrRepr::SliceLarge(_) => {
                let s = self.as_str();
                Some((s.as_ptr() as usize, s.len()))
            }
        }
    }

    /// Returns the heap backing byte footprint retained by this string (`0` for
    /// inline SSO strings, `backing.len()` for owned or sliced heap strings).
    #[inline]
    pub fn heap_backing_bytes(&self) -> usize {
        match &self.0 {
            KkStrRepr::Inline { .. } => 0,
            KkStrRepr::Owned { backing: b, .. } | KkStrRepr::SliceSmall { backing: b, .. } => b.len(),
            KkStrRepr::SliceLarge(sl) => sl.backing.len(),
        }
    }

    /// Exact heap allocation delta in bytes incurred by appending `extra_len`
    /// UTF-8 bytes via [`KkStr::push_str`].
    #[inline]
    pub fn push_str_heap_delta(&self, extra_len: usize) -> usize {
        if extra_len == 0 {
            return 0;
        }
        match &self.0 {
            KkStrRepr::Inline { len_and_flag, .. } => {
                let cur = (*len_and_flag & !KKSTR_FLAT_ASCII_FLAG) as usize;
                let total = cur.saturating_add(extra_len);
                if total <= KKSTR_INLINE_CAP {
                    0
                } else {
                    total
                }
            }
            KkStrRepr::Owned { backing, .. } if Arc::strong_count(backing) == 1 => extra_len,
            _ => self.len().saturating_add(extra_len),
        }
    }

    /// Appends `rhs` to this string, staying inline when total length `<= 14`,
    /// mutating in-place via `Arc::make_mut` when uniquely owned, and copying
    /// only when shared or sliced. Maintains `flat_ascii` in O(`rhs.len()`).
    #[inline]
    pub fn push_str(&mut self, rhs: &str) {
        if rhs.is_empty() {
            return;
        }
        let boundary_crlf =
            self.as_bytes().last() == Some(&b'\r') && rhs.as_bytes().first() == Some(&b'\n');
        let new_flat = self.is_flat_ascii() && !boundary_crlf && is_flat_ascii_bytes(rhs.as_bytes());
        match &mut self.0 {
            KkStrRepr::Inline { len_and_flag, buf } => {
                let cur = (*len_and_flag & !KKSTR_FLAT_ASCII_FLAG) as usize;
                let total = cur.saturating_add(rhs.len());
                if total <= KKSTR_INLINE_CAP {
                    buf[cur..total].copy_from_slice(rhs.as_bytes());
                    let flag = if new_flat { KKSTR_FLAT_ASCII_FLAG } else { 0 };
                    *len_and_flag = (total as u8) | flag;
                    return;
                }
                let mut owned = String::with_capacity(total);
                let cur_str = core::str::from_utf8(&buf[..cur])
                    .expect("KkStr inline UTF-8 invariant");
                owned.push_str(cur_str);
                owned.push_str(rhs);
                self.0 = KkStrRepr::Owned {
                    flat_ascii: new_flat,
                    backing: Arc::new(owned),
                };
            }
            KkStrRepr::Owned {
                flat_ascii,
                backing,
            } => {
                *flat_ascii = new_flat;
                Arc::make_mut(backing).push_str(rhs);
            }
            KkStrRepr::SliceSmall { .. } | KkStrRepr::SliceLarge(_) => {
                let mut owned = String::with_capacity(self.len().saturating_add(rhs.len()));
                owned.push_str(self.as_str());
                owned.push_str(rhs);
                self.0 = KkStrRepr::Owned {
                    flat_ascii: new_flat,
                    backing: Arc::new(owned),
                };
            }
        }
    }

    /// Exact heap allocation cost in bytes that [`KkStr::slice_bytes_with_alloc`]
    /// would incur for byte range `[lo..hi)`, or `None` if `lo`/`hi` are out of
    /// bounds or not valid UTF-8 char boundaries.
    ///
    /// Callers with strict memory budgets can pre-charge this cost before
    /// slicing so retention-compaction copies never allocate past the budget.
    #[inline]
    pub fn slice_bytes_alloc_cost(&self, lo: usize, hi: usize) -> Option<usize> {
        let s = self.as_str();
        if lo > hi || hi > s.len() || !s.is_char_boundary(lo) || !s.is_char_boundary(hi) {
            return None;
        }
        let new_len = hi - lo;
        if new_len <= KKSTR_INLINE_CAP {
            return Some(0);
        }
        let (backing_len, base_start) = match &self.0 {
            KkStrRepr::Inline { .. } => {
                unreachable!("inline KkStr length cannot exceed KKSTR_INLINE_CAP")
            }
            KkStrRepr::Owned { backing, .. } => (backing.len(), 0usize),
            KkStrRepr::SliceSmall { start, backing, .. } => (backing.len(), *start as usize),
            KkStrRepr::SliceLarge(sl) => (sl.backing.len(), sl.start),
        };
        if backing_len >= KKSTR_RETENTION_BACKING_THRESHOLD
            && new_len.saturating_mul(KKSTR_RETENTION_RATIO) <= backing_len
        {
            return Some(new_len);
        }
        let abs_start = base_start + lo;
        if (abs_start == 0 && new_len == backing_len)
            || (abs_start <= u32::MAX as usize && new_len <= KKSTR_SMALL_SLICE_MAX_LEN)
        {
            Some(0)
        } else {
            Some(core::mem::size_of::<LargeStrSlice>())
        }
    }

    /// Zero-allocation O(1) UTF-8-boundary-checked byte slice `[lo..hi)` with
    /// retention-bomb protection:
    /// - Slices of `<= 14` bytes materialize into `Inline` immediately (0 heap
    ///   allocations and drops the parent `Arc`).
    /// - Small windows (`<= 1/4` of a `>= 4 KiB` backing) materialize into a
    ///   fresh owned copy so they never pin large buffers.
    /// - All other valid slices share the parent `Arc<String>` in O(1) with
    ///   zero heap allocation (`SliceSmall`) or a tiny fallback descriptor
    ///   (`SliceLarge`).
    ///
    /// Returns `(sliced, newly_allocated_heap_bytes)` or `None` if `lo`/`hi`
    /// are out of bounds or not valid UTF-8 char boundaries.
    pub fn slice_bytes_with_alloc(&self, lo: usize, hi: usize) -> Option<(Self, usize)> {
        let s = self.as_str();
        if lo > hi || hi > s.len() || !s.is_char_boundary(lo) || !s.is_char_boundary(hi) {
            return None;
        }
        let new_len = hi - lo;
        if new_len <= KKSTR_INLINE_CAP {
            return Some((Self::from_inline_bytes(&s.as_bytes()[lo..hi]), 0));
        }
        let self_flat = self.is_flat_ascii();
        let (backing, base_start) = match &self.0 {
            KkStrRepr::Inline { .. } => {
                unreachable!("inline KkStr length cannot exceed KKSTR_INLINE_CAP")
            }
            KkStrRepr::Owned { backing, .. } => (backing, 0usize),
            KkStrRepr::SliceSmall { start, backing, .. } => (backing, *start as usize),
            KkStrRepr::SliceLarge(sl) => (&sl.backing, sl.start),
        };
        if backing.len() >= KKSTR_RETENTION_BACKING_THRESHOLD
            && new_len.saturating_mul(KKSTR_RETENTION_RATIO) <= backing.len()
        {
            let slice_str = &s[lo..hi];
            let flat_ascii = self_flat || is_flat_ascii_bytes(slice_str.as_bytes());
            return Some((
                KkStr(KkStrRepr::Owned {
                    flat_ascii,
                    backing: Arc::new(slice_str.to_string()),
                }),
                new_len,
            ));
        }
        let abs_start = base_start + lo;
        if abs_start == 0 && new_len == backing.len() {
            return Some((
                KkStr(KkStrRepr::Owned {
                    flat_ascii: self_flat,
                    backing: Arc::clone(backing),
                }),
                0,
            ));
        }
        if abs_start <= u32::MAX as usize && new_len <= KKSTR_SMALL_SLICE_MAX_LEN {
            let flag = if self_flat { KKSTR_FLAT_ASCII_FLAG } else { 0 };
            Some((
                KkStr(KkStrRepr::SliceSmall {
                    len_hi_and_flag: ((new_len >> 16) as u8) | flag,
                    len_lo: (new_len & 0xFFFF) as u16,
                    start: abs_start as u32,
                    backing: Arc::clone(backing),
                }),
                0,
            ))
        } else {
            Some((
                KkStr(KkStrRepr::SliceLarge(Arc::new(LargeStrSlice {
                    backing: Arc::clone(backing),
                    start: abs_start,
                    len: new_len,
                    flat_ascii: self_flat,
                }))),
                core::mem::size_of::<LargeStrSlice>(),
            ))
        }
    }

    /// Convenience wrapper over [`KkStr::slice_bytes_with_alloc`] returning just
    /// the sliced [`KkStr`].
    #[inline]
    pub fn slice_bytes(&self, lo: usize, hi: usize) -> Option<Self> {
        self.slice_bytes_with_alloc(lo, hi).map(|(s, _)| s)
    }

    /// Ensures this string is backed by a uniquely owned [`String`] and returns
    /// a mutable reference to it (conservatively clearing the cached `flat_ascii`
    /// flag because callers may write arbitrary UTF-8).
    pub fn make_mut(&mut self) -> &mut String {
        if !matches!(self.0, KkStrRepr::Owned { .. }) {
            let owned = self.as_str().to_string();
            self.0 = KkStrRepr::Owned {
                flat_ascii: false,
                backing: Arc::new(owned),
            };
        }
        match &mut self.0 {
            KkStrRepr::Owned {
                flat_ascii,
                backing,
            } => {
                *flat_ascii = false;
                Arc::make_mut(backing)
            }
            _ => unreachable!(),
        }
    }

    /// Consumes this [`KkStr`] into an owned [`String`], avoiding allocation
    /// when uniquely owned on the heap.
    #[inline]
    pub fn into_string(self) -> String {
        match self.0 {
            KkStrRepr::Owned { backing: arc, .. } => match Arc::try_unwrap(arc) {
                Ok(s) => s,
                Err(shared) => (*shared).clone(),
            },
            _ => self.as_str().to_string(),
        }
    }
}

impl PartialEq for KkStr {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if self.ptr_eq(other) {
            return true;
        }
        self.as_bytes() == other.as_bytes()
    }
}

impl Eq for KkStr {}

impl Ord for KkStr {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if self.ptr_eq(other) {
            Ordering::Equal
        } else {
            // UTF-8 byte order is identical to Unicode scalar value order.
            self.as_bytes().cmp(other.as_bytes())
        }
    }
}

impl PartialOrd for KkStr {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for KkStr {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl core::borrow::Borrow<str> for KkStr {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl Deref for KkStr {
    type Target = str;
    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<str> for KkStr {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl From<String> for KkStr {
    #[inline]
    fn from(s: String) -> Self {
        KkStr::new(s)
    }
}

impl From<&str> for KkStr {
    #[inline]
    fn from(s: &str) -> Self {
        KkStr::from_str_slice(s)
    }
}

impl From<KkStr> for String {
    #[inline]
    fn from(s: KkStr) -> Self {
        s.into_string()
    }
}

impl PartialEq<str> for KkStr {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl PartialEq<&str> for KkStr {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl PartialEq<KkStr> for &str {
    #[inline]
    fn eq(&self, other: &KkStr) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl PartialEq<String> for KkStr {
    #[inline]
    fn eq(&self, other: &String) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl PartialEq<KkStr> for String {
    #[inline]
    fn eq(&self, other: &KkStr) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl Display for KkStr {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Display::fmt(self.as_str(), f)
    }
}

impl Debug for KkStr {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(self.as_str(), f)
    }
}

/// Maximum slice length encodable in the 24-bit inline `(len_hi, len_lo)` field
/// of [`KkBytesRepr::SliceSmall`] (16 MiB - 1).
const KKBYTES_SMALL_SLICE_MAX_LEN: usize = 0x00FF_FFFF;

/// Retention-bomb threshold for [`KkBytes`]: slicing a window representing
/// `<= 1/4` of a `>= 4 KiB` backing buffer materializes a fresh owned copy so
/// tiny slices never pin large parent buffers indefinitely.
const KKBYTES_RETENTION_BACKING_THRESHOLD: usize = 4 * 1024;
const KKBYTES_RETENTION_RATIO: usize = 4;

#[derive(Clone)]
struct LargeBytesSlice {
    backing: Arc<Vec<u8>>,
    start: usize,
    len: usize,
}

#[derive(Clone)]
enum KkBytesRepr {
    /// Whole owned shared buffer (`start == 0, len == backing.len()`).
    /// Supports Vaporized in-place mutation (`push`, `set`, `++`) via
    /// `Arc::make_mut` when uniquely owned.
    /// Layout: tag(1B) + pad(7B) + Arc<Vec<u8>>(8B) = 16 bytes, align 8.
    Owned(Arc<Vec<u8>>),
    /// Zero-allocation O(1) byte slice into a shared backing
    /// (`start <= u32::MAX`, `len <= 0x00FF_FFFF`).
    /// Layout: tag(1B) + len_hi(1B) + len_lo(2B) + start(4B) + Arc<Vec<u8>>(8B) = 16 bytes.
    SliceSmall {
        len_hi: u8,
        len_lo: u16,
        start: u32,
        backing: Arc<Vec<u8>>,
    },
    /// Fallback for slices with `start > u32::MAX` or `len >= 16 MiB`.
    /// Layout: tag(1B) + pad(7B) + Arc<LargeBytesSlice>(8B) = 16 bytes, align 8.
    SliceLarge(Arc<LargeBytesSlice>),
}

/// 16-byte, `#![forbid(unsafe_code)]`, `#![no_std] + alloc` copy-on-write
/// immutable byte buffer supporting Vaporized in-place updates and O(1)
/// zero-copy slicing with retention-bomb compaction.
#[derive(Clone)]
pub struct KkBytes(KkBytesRepr);

const _: () = assert!(core::mem::size_of::<KkBytes>() == 16);

impl KkBytes {
    /// Constructs a [`KkBytes`] from an owned [`Vec<u8>`].
    #[inline]
    pub fn new(buf: Vec<u8>) -> Self {
        KkBytes(KkBytesRepr::Owned(Arc::new(buf)))
    }

    /// Returns the length of this byte slice in O(1) time.
    #[inline]
    pub fn len(&self) -> usize {
        match &self.0 {
            KkBytesRepr::Owned(v) => v.len(),
            KkBytesRepr::SliceSmall { len_hi, len_lo, .. } => {
                ((*len_hi as usize) << 16) | (*len_lo as usize)
            }
            KkBytesRepr::SliceLarge(sl) => sl.len,
        }
    }

    /// Returns `true` if this byte buffer is empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the borrowed `&[u8]` slice in O(1) time.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        match &self.0 {
            KkBytesRepr::Owned(v) => v.as_slice(),
            KkBytesRepr::SliceSmall {
                len_hi,
                len_lo,
                start,
                backing,
            } => {
                let start = *start as usize;
                let len = ((*len_hi as usize) << 16) | (*len_lo as usize);
                &backing.as_slice()[start..start + len]
            }
            KkBytesRepr::SliceLarge(sl) => &sl.backing.as_slice()[sl.start..sl.start + sl.len],
        }
    }

    /// Returns the strong reference count of the underlying `Arc<Vec<u8>>`.
    #[inline]
    pub fn strong_count(&self) -> usize {
        match &self.0 {
            KkBytesRepr::Owned(b) | KkBytesRepr::SliceSmall { backing: b, .. } => {
                Arc::strong_count(b)
            }
            KkBytesRepr::SliceLarge(sl) => Arc::strong_count(&sl.backing),
        }
    }

    /// Returns `true` when this buffer is a uniquely owned, non-sliced `Vec<u8>`
    /// eligible for O(1) in-place CoW mutation.
    #[inline]
    pub fn is_unique_owned(&self) -> bool {
        matches!(&self.0, KkBytesRepr::Owned(b) if Arc::strong_count(b) == 1)
    }

    /// Fast O(1) identity equality check: returns `true` only when both values
    /// refer to the exact same `(backing, start, len)` window.
    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (KkBytesRepr::Owned(a), KkBytesRepr::Owned(b)) => Arc::ptr_eq(a, b),
            (
                KkBytesRepr::SliceSmall {
                    len_hi: h1,
                    len_lo: l1,
                    start: s1,
                    backing: b1,
                },
                KkBytesRepr::SliceSmall {
                    len_hi: h2,
                    len_lo: l2,
                    start: s2,
                    backing: b2,
                },
            ) => h1 == h2 && l1 == l2 && s1 == s2 && Arc::ptr_eq(b1, b2),
            (KkBytesRepr::SliceLarge(a), KkBytesRepr::SliceLarge(b)) => {
                Arc::ptr_eq(a, b)
                    || (Arc::ptr_eq(&a.backing, &b.backing) && a.start == b.start && a.len == b.len)
            }
            _ => false,
        }
    }

    /// Returns `(backing_arc_ptr, backing_len)` for memory-budget deduplication.
    #[inline]
    pub fn heap_identity(&self) -> Option<(usize, usize)> {
        match &self.0 {
            KkBytesRepr::Owned(b) | KkBytesRepr::SliceSmall { backing: b, .. } => {
                Some((Arc::as_ptr(b) as usize, b.len()))
            }
            KkBytesRepr::SliceLarge(sl) => Some((Arc::as_ptr(&sl.backing) as usize, sl.backing.len())),
        }
    }

    /// Returns `(slice_data_ptr, slice_len)` identifying the exact byte window
    /// (never colliding across distinct slices of the same backing buffer).
    #[inline]
    pub fn slice_identity(&self) -> Option<(usize, usize)> {
        let s = self.as_slice();
        Some((s.as_ptr() as usize, s.len()))
    }

    /// Returns the heap backing byte footprint retained by this buffer.
    #[inline]
    pub fn heap_backing_bytes(&self) -> usize {
        match &self.0 {
            KkBytesRepr::Owned(b) | KkBytesRepr::SliceSmall { backing: b, .. } => b.len(),
            KkBytesRepr::SliceLarge(sl) => sl.backing.len(),
        }
    }

    /// Zero-copy O(1) clamped slice `[lo..hi)` with retention-bomb compaction.
    /// Returns `(sliced, newly_allocated_heap_bytes)`.
    pub fn slice_with_alloc(&self, lo: usize, hi: usize) -> (Self, usize) {
        let cur_len = self.len();
        let s = lo.min(cur_len);
        let e = hi.min(cur_len).max(s);
        let new_len = e - s;
        if new_len == 0 {
            return (KkBytes::new(Vec::new()), 0);
        }
        let (backing, base_start) = match &self.0 {
            KkBytesRepr::Owned(b) => (b, 0usize),
            KkBytesRepr::SliceSmall { start, backing, .. } => (backing, *start as usize),
            KkBytesRepr::SliceLarge(sl) => (&sl.backing, sl.start),
        };
        if backing.len() >= KKBYTES_RETENTION_BACKING_THRESHOLD
            && new_len.saturating_mul(KKBYTES_RETENTION_RATIO) <= backing.len()
        {
            let copied = self.as_slice()[s..e].to_vec();
            return (KkBytes::new(copied), new_len);
        }
        let abs_start = base_start + s;
        if abs_start == 0 && new_len == backing.len() {
            return (KkBytes(KkBytesRepr::Owned(Arc::clone(backing))), 0);
        }
        if abs_start <= u32::MAX as usize && new_len <= KKBYTES_SMALL_SLICE_MAX_LEN {
            (
                KkBytes(KkBytesRepr::SliceSmall {
                    len_hi: (new_len >> 16) as u8,
                    len_lo: (new_len & 0xFFFF) as u16,
                    start: abs_start as u32,
                    backing: Arc::clone(backing),
                }),
                0,
            )
        } else {
            (
                KkBytes(KkBytesRepr::SliceLarge(Arc::new(LargeBytesSlice {
                    backing: Arc::clone(backing),
                    start: abs_start,
                    len: new_len,
                }))),
                core::mem::size_of::<LargeBytesSlice>(),
            )
        }
    }

    /// Ensures this buffer is backed by a uniquely owned [`Vec<u8>`] and returns
    /// a mutable reference to it (cloning only when shared or sliced).
    #[inline]
    pub fn make_mut(&mut self) -> &mut Vec<u8> {
        if !matches!(self.0, KkBytesRepr::Owned(_)) {
            let owned = self.as_slice().to_vec();
            self.0 = KkBytesRepr::Owned(Arc::new(owned));
        }
        match &mut self.0 {
            KkBytesRepr::Owned(v) => Arc::make_mut(v),
            _ => unreachable!(),
        }
    }

    /// Consumes this [`KkBytes`] into an owned [`Vec<u8>`], avoiding allocation
    /// when uniquely owned and non-sliced.
    #[inline]
    pub fn into_vec(self) -> Vec<u8> {
        match self.0 {
            KkBytesRepr::Owned(arc) => match Arc::try_unwrap(arc) {
                Ok(v) => v,
                Err(shared) => (*shared).clone(),
            },
            _ => self.as_slice().to_vec(),
        }
    }
}

impl core::ops::Deref for KkBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl PartialEq for KkBytes {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.ptr_eq(other) || self.as_slice() == other.as_slice()
    }
}

impl Eq for KkBytes {}

impl Ord for KkBytes {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if self.ptr_eq(other) {
            Ordering::Equal
        } else {
            self.as_slice().cmp(other.as_slice())
        }
    }
}

impl PartialOrd for KkBytes {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for KkBytes {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(self.as_slice(), f)
    }
}

/// Maximum slice length encodable in the 24-bit inline `(len_hi, len_lo)` field
/// of [`ListSliceRepr::SliceSmall`] (16,777,215 elements).
const LISTSLICE_SMALL_MAX_LEN: usize = 0x00FF_FFFF;

/// Retention-bomb threshold for [`ListSlice`]: slicing a window representing
/// `<= 1/4` of a backing vector with `>= 128` elements materializes a fresh
/// owned copy so tiny slices never pin huge parent lists indefinitely.
const LISTSLICE_RETENTION_BACKING_THRESHOLD: usize = 128;
const LISTSLICE_RETENTION_RATIO: usize = 4;

#[derive(Clone)]
struct LargeListSlice {
    backing: Arc<Vec<Data>>,
    start: usize,
    len: usize,
}

#[derive(Clone)]
enum ListSliceRepr {
    /// Whole owned shared list (`start == 0, len == backing.len()`).
    /// Supports Vaporized in-place mutation (`++`, `list-reverse`, `list-set`)
    /// when uniquely owned.
    /// Layout: tag(1B) + pad(7B) + Arc<Vec<Data>>(8B) = 16 bytes, align 8.
    Owned(Arc<Vec<Data>>),
    /// Zero-allocation O(1) dual-ended list slice into a shared backing
    /// (`start <= u32::MAX`, `len <= 0x00FF_FFFF`).
    /// Layout: tag(1B) + len_hi(1B) + len_lo(2B) + start(4B) + Arc<Vec<Data>>(8B) = 16 bytes.
    SliceSmall {
        len_hi: u8,
        len_lo: u16,
        start: u32,
        backing: Arc<Vec<Data>>,
    },
    /// Fallback for slices with `start > u32::MAX` or `len >= 16,777,216`.
    /// Layout: tag(1B) + pad(7B) + Arc<LargeListSlice>(8B) = 16 bytes, align 8.
    SliceLarge(Arc<LargeListSlice>),
}

/// 16-byte, `#![forbid(unsafe_code)]`, `#![no_std] + alloc` O(1)-sliceable,
/// copy-on-write list view with Vaporized in-place updates and retention-bomb
/// compaction.
///
/// `[head, ..tail]` (`Opcode::UnListSlice`) advances `start` in O(1) time with
/// zero heap allocation and no compaction, keeping recursive list traversals
/// strictly `O(N)`. Explicit `list-slice` (`slice_with_alloc`) supports
/// dual-ended O(1) slicing with retention-bomb compaction. Uniquely owned,
/// non-sliced lists mutate in-place during Vaporized appends, reversals, and
/// `list-set` updates.
#[derive(Clone)]
pub struct ListSlice(ListSliceRepr);

const _: () = assert!(core::mem::size_of::<ListSlice>() <= 16);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<ListSlice>() == 16);

impl ListSlice {
    #[inline]
    pub fn new(items: Vec<Data>) -> Self {
        ListSlice(ListSliceRepr::Owned(Arc::new(items)))
    }

    /// Returns a canonical shared empty [`ListSlice`] (zero allocation per call
    /// under `std` via `OnceLock`, fresh empty backing under `no_std`).
    #[inline]
    pub fn empty_shared() -> Self {
        #[cfg(feature = "std")]
        {
            static EMPTY_LIST: std::sync::OnceLock<ListSlice> = std::sync::OnceLock::new();
            EMPTY_LIST.get_or_init(|| ListSlice::new(Vec::new())).clone()
        }
        #[cfg(not(feature = "std"))]
        {
            ListSlice::new(Vec::new())
        }
    }

    #[inline]
    fn backing_and_start(&self) -> (&Arc<Vec<Data>>, usize) {
        match &self.0 {
            ListSliceRepr::Owned(b) => (b, 0usize),
            ListSliceRepr::SliceSmall { start, backing, .. } => (backing, *start as usize),
            ListSliceRepr::SliceLarge(sl) => (&sl.backing, sl.start),
        }
    }

    /// Constructs a zero-copy view `abs_start..abs_start + new_len` into
    /// `backing`, returning `(view, newly_allocated_descriptor_bytes)`.
    #[inline]
    fn from_backing_window_with_limit(
        backing: &Arc<Vec<Data>>,
        abs_start: usize,
        new_len: usize,
        small_max_len: usize,
    ) -> (Self, usize) {
        debug_assert!(abs_start.saturating_add(new_len) <= backing.len());
        if abs_start == 0 && new_len == backing.len() {
            return (ListSlice(ListSliceRepr::Owned(Arc::clone(backing))), 0);
        }
        if abs_start <= u32::MAX as usize && new_len <= small_max_len {
            (
                ListSlice(ListSliceRepr::SliceSmall {
                    len_hi: (new_len >> 16) as u8,
                    len_lo: (new_len & 0xFFFF) as u16,
                    start: abs_start as u32,
                    backing: Arc::clone(backing),
                }),
                0,
            )
        } else {
            (
                ListSlice(ListSliceRepr::SliceLarge(Arc::new(LargeListSlice {
                    backing: Arc::clone(backing),
                    start: abs_start,
                    len: new_len,
                }))),
                core::mem::size_of::<LargeListSlice>(),
            )
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match &self.0 {
            ListSliceRepr::Owned(v) => v.len(),
            ListSliceRepr::SliceSmall { len_hi, len_lo, .. } => {
                ((*len_hi as usize) << 16) | (*len_lo as usize)
            }
            ListSliceRepr::SliceLarge(sl) => sl.len,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn as_slice(&self) -> &[Data] {
        match &self.0 {
            ListSliceRepr::Owned(v) => v.as_slice(),
            ListSliceRepr::SliceSmall {
                len_hi,
                len_lo,
                start,
                backing,
            } => {
                let start = *start as usize;
                let len = ((*len_hi as usize) << 16) | (*len_lo as usize);
                &backing.as_slice()[start..start + len]
            }
            ListSliceRepr::SliceLarge(sl) => &sl.backing.as_slice()[sl.start..sl.start + sl.len],
        }
    }

    #[inline]
    pub fn iter(&self) -> core::slice::Iter<'_, Data> {
        self.as_slice().iter()
    }

    /// Computes the exact newly allocated heap descriptor bytes
    /// (`size_of::<LargeListSlice>()` or `0`) that [`Self::slice_from_with_alloc`]
    /// will incur for `start`, without performing any heap allocation.
    #[inline]
    pub fn slice_from_alloc_cost(&self, start: usize) -> usize {
        self.slice_from_alloc_cost_with_limit(start, LISTSLICE_SMALL_MAX_LEN)
    }

    #[inline]
    fn slice_from_alloc_cost_with_limit(&self, start: usize, small_max_len: usize) -> usize {
        if start == 0 {
            return 0;
        }
        let cur_len = self.len();
        if start >= cur_len {
            return 0;
        }
        let (backing, base_start) = self.backing_and_start();
        let abs_start = base_start + start;
        let new_len = cur_len - start;
        if (abs_start == 0 && new_len == backing.len())
            || (abs_start <= u32::MAX as usize && new_len <= small_max_len)
        {
            0
        } else {
            core::mem::size_of::<LargeListSlice>()
        }
    }

    /// O(1) zero-copy suffix slice used by `[h, ..t]` pattern matching
    /// (`Opcode::UnListSlice`), returning `(sliced, newly_allocated_descriptor_bytes)`.
    /// Intentionally avoids retention compaction so recursive list traversals
    /// stay strictly `O(N)`.
    #[inline]
    pub fn slice_from_with_alloc(&self, start: usize) -> (Self, usize) {
        self.slice_from_with_alloc_with_limit(start, LISTSLICE_SMALL_MAX_LEN)
    }

    #[inline]
    fn slice_from_with_alloc_with_limit(
        &self,
        start: usize,
        small_max_len: usize,
    ) -> (Self, usize) {
        if start == 0 {
            return (self.clone(), 0);
        }
        let cur_len = self.len();
        if start >= cur_len {
            let empty = if matches!(&self.0, ListSliceRepr::Owned(v) if v.is_empty()) {
                self.clone()
            } else {
                ListSlice::new(Vec::new())
            };
            return (empty, 0);
        }
        let (backing, base_start) = self.backing_and_start();
        let abs_start = base_start + start;
        let new_len = cur_len - start;
        Self::from_backing_window_with_limit(backing, abs_start, new_len, small_max_len)
    }

    /// O(1) zero-copy suffix slice used by `[h, ..t]` pattern matching
    /// (`Opcode::UnListSlice`). Intentionally avoids retention compaction so
    /// recursive list traversals stay strictly `O(N)`.
    #[inline]
    pub fn slice_from(&self, start: usize) -> Self {
        self.slice_from_with_alloc(start).0
    }

    /// Internal test helper constructing a `SliceLarge` view of `[start..end)`
    /// into `self`'s backing with a fresh `Arc<LargeListSlice>` descriptor.
    #[doc(hidden)]
    pub fn slice_large_for_test(&self, start: usize, end: usize) -> Self {
        let cur_len = self.len();
        let s = start.min(cur_len);
        let e = end.min(cur_len).max(s);
        let (backing, base_start) = self.backing_and_start();
        ListSlice(ListSliceRepr::SliceLarge(Arc::new(LargeListSlice {
            backing: Arc::clone(backing),
            start: base_start + s,
            len: e - s,
        })))
    }

    /// Computes the exact `(copied_elems, newly_allocated_heap_bytes)` cost
    /// that [`Self::slice_with_alloc`] will incur for `[start..end)` without
    /// performing any heap allocation, allowing callers to pre-charge work and
    /// memory budgets before allocating a compacted copy or `SliceLarge`
    /// descriptor.
    #[inline]
    pub fn slice_alloc_cost(&self, start: usize, end: usize) -> (usize, usize) {
        self.slice_alloc_cost_with_limit(start, end, LISTSLICE_SMALL_MAX_LEN)
    }

    #[inline]
    fn slice_alloc_cost_with_limit(
        &self,
        start: usize,
        end: usize,
        small_max_len: usize,
    ) -> (usize, usize) {
        let cur_len = self.len();
        let s = start.min(cur_len);
        let e = end.min(cur_len).max(s);
        let new_len = e - s;
        if new_len == 0 {
            return (0, 0);
        }
        let (backing, base_start) = self.backing_and_start();
        if backing.len() >= LISTSLICE_RETENTION_BACKING_THRESHOLD
            && new_len.saturating_mul(LISTSLICE_RETENTION_RATIO) <= backing.len()
        {
            return (new_len, new_len.saturating_mul(core::mem::size_of::<Data>()));
        }
        if s == 0 && e == cur_len {
            return (0, 0);
        }
        let abs_start = base_start + s;
        if (abs_start == 0 && new_len == backing.len())
            || (abs_start <= u32::MAX as usize && new_len <= small_max_len)
        {
            (0, 0)
        } else {
            (0, core::mem::size_of::<LargeListSlice>())
        }
    }

    /// Zero-copy O(1) dual-ended clamped slice `[start..end)` with
    /// retention-bomb compaction.
    ///
    /// Returns `(sliced, copied_elems, newly_allocated_heap_bytes)`:
    /// - Empty slices (`s == e`) return an empty owned list with `(0, 0)`.
    /// - Windows representing `<= 1/4` of a backing vector with `>= 128`
    ///   elements materialize into a fresh owned `Vec<Data>` with
    ///   `(new_len, new_len * size_of::<Data>())`.
    /// - All other slices share the parent `Arc<Vec<Data>>` in O(1) with `0`
    ///   copied elements (and `size_of::<LargeListSlice>()` bytes only when a
    ///   new `SliceLarge` descriptor is allocated).
    pub fn slice_with_alloc(&self, start: usize, end: usize) -> (Self, usize, usize) {
        self.slice_with_alloc_with_limit(start, end, LISTSLICE_SMALL_MAX_LEN)
    }

    fn slice_with_alloc_with_limit(
        &self,
        start: usize,
        end: usize,
        small_max_len: usize,
    ) -> (Self, usize, usize) {
        let cur_len = self.len();
        let s = start.min(cur_len);
        let e = end.min(cur_len).max(s);
        let new_len = e - s;
        if new_len == 0 {
            let empty = if matches!(&self.0, ListSliceRepr::Owned(v) if v.is_empty()) {
                self.clone()
            } else {
                ListSlice::new(Vec::new())
            };
            return (empty, 0, 0);
        }
        let (backing, base_start) = self.backing_and_start();
        if backing.len() >= LISTSLICE_RETENTION_BACKING_THRESHOLD
            && new_len.saturating_mul(LISTSLICE_RETENTION_RATIO) <= backing.len()
        {
            let copied = self.as_slice()[s..e].to_vec();
            let alloc_bytes = new_len.saturating_mul(core::mem::size_of::<Data>());
            return (ListSlice::new(copied), new_len, alloc_bytes);
        }
        if s == 0 && e == cur_len {
            return (self.clone(), 0, 0);
        }
        let abs_start = base_start + s;
        let (sliced, desc_bytes) =
            Self::from_backing_window_with_limit(backing, abs_start, new_len, small_max_len);
        (sliced, 0, desc_bytes)
    }

    /// Returns the strong reference count of the underlying `Arc<Vec<Data>>`.
    #[inline]
    pub fn strong_count(&self) -> usize {
        match &self.0 {
            ListSliceRepr::Owned(b) | ListSliceRepr::SliceSmall { backing: b, .. } => {
                Arc::strong_count(b)
            }
            ListSliceRepr::SliceLarge(sl) => Arc::strong_count(&sl.backing),
        }
    }

    /// Returns `true` iff this list is a uniquely owned, non-sliced `Vec<Data>`
    /// eligible for O(1) in-place CoW mutation.
    #[inline]
    pub fn is_unique_owned(&self) -> bool {
        matches!(&self.0, ListSliceRepr::Owned(b) if Arc::strong_count(b) == 1)
    }

    /// Raw pointer identity of the underlying `Arc<Vec<Data>>` allocation.
    #[inline]
    pub fn backing_ptr(&self) -> usize {
        match &self.0 {
            ListSliceRepr::Owned(b) | ListSliceRepr::SliceSmall { backing: b, .. } => {
                Arc::as_ptr(b) as usize
            }
            ListSliceRepr::SliceLarge(sl) => Arc::as_ptr(&sl.backing) as usize,
        }
    }

    /// Full backing slice (including elements outside the visible slice window)
    /// for exact cycle-collector reachability and host memory accounting.
    #[inline]
    pub fn backing_slice(&self) -> &[Data] {
        match &self.0 {
            ListSliceRepr::Owned(b) | ListSliceRepr::SliceSmall { backing: b, .. } => b.as_slice(),
            ListSliceRepr::SliceLarge(sl) => sl.backing.as_slice(),
        }
    }

    /// Returns `(descriptor_ptr, descriptor_strong_count)` when backed by an
    /// out-of-line `Arc<LargeListSlice>` descriptor, or `None` for `Owned` and
    /// `SliceSmall`.
    #[inline]
    pub fn large_descriptor_ref(&self) -> Option<(usize, usize)> {
        match &self.0 {
            ListSliceRepr::SliceLarge(sl) => {
                Some((Arc::as_ptr(sl) as usize, Arc::strong_count(sl)))
            }
            ListSliceRepr::Owned(_) | ListSliceRepr::SliceSmall { .. } => None,
        }
    }

    /// Returns the heap footprint of an out-of-line `LargeListSlice` descriptor
    /// (`0` for `Owned` and `SliceSmall`).
    #[inline]
    pub fn large_descriptor_bytes(&self) -> usize {
        match &self.0 {
            ListSliceRepr::SliceLarge(_) => core::mem::size_of::<LargeListSlice>(),
            ListSliceRepr::Owned(_) | ListSliceRepr::SliceSmall { .. } => 0,
        }
    }

    /// Fast O(1) identity equality check: returns `true` only when both values
    /// refer to the exact same `(backing, start, len)` window.
    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (ListSliceRepr::Owned(a), ListSliceRepr::Owned(b)) => Arc::ptr_eq(a, b),
            (
                ListSliceRepr::SliceSmall {
                    len_hi: h1,
                    len_lo: l1,
                    start: s1,
                    backing: b1,
                },
                ListSliceRepr::SliceSmall {
                    len_hi: h2,
                    len_lo: l2,
                    start: s2,
                    backing: b2,
                },
            ) => h1 == h2 && l1 == l2 && s1 == s2 && Arc::ptr_eq(b1, b2),
            (ListSliceRepr::SliceLarge(a), ListSliceRepr::SliceLarge(b)) => {
                Arc::ptr_eq(a, b)
                    || (Arc::ptr_eq(&a.backing, &b.backing) && a.start == b.start && a.len == b.len)
            }
            _ => false,
        }
    }

    /// Consumes `self` into an owned `Vec<Data>` (zero-copy when uniquely owned
    /// and non-sliced, or draining in-place when this slice holds the sole
    /// reference to its backing vector).
    pub fn into_vec(mut self) -> Vec<Data> {
        match &mut self.0 {
            ListSliceRepr::Owned(backing) => {
                if let Some(vec) = Arc::get_mut(backing) {
                    core::mem::take(vec)
                } else {
                    (**backing).clone()
                }
            }
            ListSliceRepr::SliceSmall {
                len_hi,
                len_lo,
                start,
                backing,
            } => {
                let s = *start as usize;
                let len = ((*len_hi as usize) << 16) | (*len_lo as usize);
                if let Some(vec) = Arc::get_mut(backing) {
                    let mut v = core::mem::take(vec);
                    *len_hi = 0;
                    *len_lo = 0;
                    *start = 0;
                    v.truncate(s + len);
                    if s > 0 {
                        v.drain(..s);
                    }
                    v
                } else {
                    backing[s..s + len].to_vec()
                }
            }
            ListSliceRepr::SliceLarge(sl) => {
                let s = sl.start;
                let len = sl.len;
                if let Some(inner) = Arc::get_mut(sl) {
                    if let Some(vec) = Arc::get_mut(&mut inner.backing) {
                        let mut v = core::mem::take(vec);
                        inner.start = 0;
                        inner.len = 0;
                        v.truncate(s + len);
                        if s > 0 {
                            v.drain(..s);
                        }
                        return v;
                    }
                }
                sl.backing[s..s + len].to_vec()
            }
        }
    }

    /// Functional-but-in-place list concatenation: reuses `self`'s buffer when
    /// uniquely owned and non-sliced, and moves `rhs` elements when uniquely owned.
    pub fn extend_owned(&mut self, rhs: ListSlice) {
        if let ListSliceRepr::Owned(backing) = &mut self.0 {
            if let Some(target) = Arc::get_mut(backing) {
                if rhs.is_unique_owned() {
                    target.extend(rhs.into_vec());
                } else {
                    target.extend_from_slice(rhs.as_slice());
                }
                return;
            }
        }
        let mut out = Vec::with_capacity(self.len().saturating_add(rhs.len()));
        out.extend_from_slice(self.as_slice());
        if rhs.is_unique_owned() {
            out.extend(rhs.into_vec());
        } else {
            out.extend_from_slice(rhs.as_slice());
        }
        *self = ListSlice::new(out);
    }

    /// Reverses the list in O(N) time (in-place when uniquely owned and non-sliced).
    pub fn reverse_in_place(&mut self) {
        if let ListSliceRepr::Owned(backing) = &mut self.0 {
            if let Some(vec) = Arc::get_mut(backing) {
                vec.reverse();
                return;
            }
        }
        let mut v = self.as_slice().to_vec();
        v.reverse();
        *self = ListSlice::new(v);
    }

    /// Returns a mutable slice view when this list is uniquely owned and
    /// non-sliced, allowing in-place element updates without cloning.
    #[inline]
    pub fn as_mut_slice_if_unique(&mut self) -> Option<&mut [Data]> {
        match &mut self.0 {
            ListSliceRepr::Owned(backing) => Arc::get_mut(backing).map(Vec::as_mut_slice),
            ListSliceRepr::SliceSmall { .. } | ListSliceRepr::SliceLarge(_) => None,
        }
    }

    /// Replaces element `idx` in place in O(1) when this list is uniquely owned
    /// and non-sliced and `idx < self.len()`, returning `Ok(())`.
    /// Otherwise leaves `self` unchanged and returns `Err(val)`.
    #[inline]
    pub fn set_at_if_unique(&mut self, idx: usize, val: Data) -> core::result::Result<(), Data> {
        if let Some(slice) = self.as_mut_slice_if_unique() {
            if let Some(slot) = slice.get_mut(idx) {
                *slot = val;
                return Ok(());
            }
        }
        Err(val)
    }

    /// Detaches and returns the underlying `Vec<Data>` when dropping `self`
    /// would release the last strong reference to the backing vector (handling
    /// `Owned`, `SliceSmall`, and `SliceLarge`). Resets slice bounds to `0..0`.
    fn take_unique_backing(&mut self, only_if_nested: bool) -> Option<Vec<Data>> {
        match &mut self.0 {
            ListSliceRepr::Owned(backing) => {
                if let Some(vec) = Arc::get_mut(backing) {
                    if !vec.is_empty()
                        && (!only_if_nested || vec.iter().any(Data::may_nest_containers))
                    {
                        return Some(core::mem::take(vec));
                    }
                }
                None
            }
            ListSliceRepr::SliceSmall {
                len_hi,
                len_lo,
                start,
                backing,
            } => {
                if let Some(vec) = Arc::get_mut(backing) {
                    if !vec.is_empty()
                        && (!only_if_nested || vec.iter().any(Data::may_nest_containers))
                    {
                        *len_hi = 0;
                        *len_lo = 0;
                        *start = 0;
                        return Some(core::mem::take(vec));
                    }
                }
                None
            }
            ListSliceRepr::SliceLarge(sl) => {
                if let Some(inner) = Arc::get_mut(sl) {
                    if let Some(vec) = Arc::get_mut(&mut inner.backing) {
                        if !vec.is_empty()
                            && (!only_if_nested || vec.iter().any(Data::may_nest_containers))
                        {
                            inner.start = 0;
                            inner.len = 0;
                            return Some(core::mem::take(vec));
                        }
                    }
                }
                None
            }
        }
    }
}

impl Deref for ListSlice {
    type Target = [Data];
    #[inline]
    fn deref(&self) -> &[Data] {
        self.as_slice()
    }
}

impl From<Vec<Data>> for ListSlice {
    #[inline]
    fn from(v: Vec<Data>) -> Self {
        ListSlice::new(v)
    }
}

impl core::iter::FromIterator<Data> for ListSlice {
    #[inline]
    fn from_iter<T: IntoIterator<Item = Data>>(iter: T) -> Self {
        ListSlice::new(iter.into_iter().collect())
    }
}

impl PartialEq for ListSlice {
    fn eq(&self, other: &Self) -> bool {
        if self.ptr_eq(other) {
            return true;
        }
        self.as_slice() == other.as_slice()
    }
}

impl Eq for ListSlice {}

impl Ord for ListSlice {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.ptr_eq(other) {
            return Ordering::Equal;
        }
        self.as_slice().cmp(other.as_slice())
    }
}

impl PartialOrd for ListSlice {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for ListSlice {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(self.as_slice(), f)
    }
}

impl Drop for ListSlice {
    fn drop(&mut self) {
        if let Some(elems) = self.take_unique_backing(true) {
            drain_drop_stack(elems);
        }
    }
}

/// Copy-on-write, O(1)-clonable tuple (`8` bytes inline) with iterative `Drop`.
#[derive(Clone)]
pub struct SharedTuple(pub Arc<Vec<Data>>);

impl SharedTuple {
    #[inline]
    pub fn new(elems: Vec<Data>) -> Self {
        SharedTuple(Arc::new(elems))
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    pub fn into_vec(mut self) -> Vec<Data> {
        if Arc::strong_count(&self.0) == 1 {
            core::mem::take(Arc::make_mut(&mut self.0))
        } else {
            (*self.0).clone()
        }
    }
}

impl Deref for SharedTuple {
    type Target = [Data];
    #[inline]
    fn deref(&self) -> &[Data] {
        self.0.as_slice()
    }
}

impl From<Vec<Data>> for SharedTuple {
    #[inline]
    fn from(v: Vec<Data>) -> Self {
        SharedTuple::new(v)
    }
}

impl core::iter::FromIterator<Data> for SharedTuple {
    #[inline]
    fn from_iter<T: IntoIterator<Item = Data>>(iter: T) -> Self {
        SharedTuple::new(iter.into_iter().collect())
    }
}

impl PartialEq for SharedTuple {
    fn eq(&self, other: &Self) -> bool {
        self.ptr_eq(other) || self.0.as_slice() == other.0.as_slice()
    }
}

impl Eq for SharedTuple {}

impl Ord for SharedTuple {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.ptr_eq(other) {
            return Ordering::Equal;
        }
        self.0.as_slice().cmp(other.0.as_slice())
    }
}

impl PartialOrd for SharedTuple {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for SharedTuple {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(self.0.as_slice(), f)
    }
}

impl Drop for SharedTuple {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) == 1
            && !self.0.is_empty()
            && self.0.iter().any(Data::may_nest_containers)
        {
            let elems = core::mem::take(Arc::make_mut(&mut self.0));
            drain_drop_stack(elems);
        }
    }
}

/// Copy-on-write `Map` handle (`8` bytes inline) with iterative `Drop`.
#[derive(Clone)]
pub struct SharedMap(pub Arc<BTreeMap<Data, Data>>);

impl SharedMap {
    #[inline]
    pub fn new(entries: BTreeMap<Data, Data>) -> Self {
        SharedMap(Arc::new(entries))
    }

    /// Returns a canonical shared empty [`SharedMap`] (zero allocation per call
    /// under `std` via `OnceLock`, fresh empty backing under `no_std`).
    #[inline]
    pub fn empty_shared() -> Self {
        #[cfg(feature = "std")]
        {
            static EMPTY_MAP: std::sync::OnceLock<SharedMap> = std::sync::OnceLock::new();
            EMPTY_MAP
                .get_or_init(|| SharedMap(Arc::new(BTreeMap::new())))
                .clone()
        }
        #[cfg(not(feature = "std"))]
        {
            SharedMap(Arc::new(BTreeMap::new()))
        }
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    pub fn get(&self, key: &Data) -> Option<&Data> {
        self.0.get(key)
    }

    #[inline]
    pub fn contains_key(&self, key: &Data) -> bool {
        self.0.contains_key(key)
    }

    #[inline]
    pub fn iter(&self) -> alloc::collections::btree_map::Iter<'_, Data, Data> {
        self.0.iter()
    }

    #[inline]
    pub fn keys(&self) -> alloc::collections::btree_map::Keys<'_, Data, Data> {
        self.0.keys()
    }

    #[inline]
    pub fn values(&self) -> alloc::collections::btree_map::Values<'_, Data, Data> {
        self.0.values()
    }

    #[inline]
    pub fn make_mut(&mut self) -> &mut BTreeMap<Data, Data> {
        Arc::make_mut(&mut self.0)
    }

    pub fn into_btree_map(mut self) -> BTreeMap<Data, Data> {
        if Arc::strong_count(&self.0) == 1 {
            core::mem::take(Arc::make_mut(&mut self.0))
        } else {
            (*self.0).clone()
        }
    }
}

impl Debug for SharedMap {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(&*self.0, f)
    }
}

impl Drop for SharedMap {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) == 1 && !self.0.is_empty() {
            let map = core::mem::take(Arc::make_mut(&mut self.0));
            let mut stack = Vec::with_capacity(map.len() * 2);
            for (k, v) in map {
                stack.push(k);
                stack.push(v);
            }
            drain_drop_stack(stack);
        }
    }
}

/// Copy-on-write `Set` handle (`8` bytes inline) with iterative `Drop`.
#[derive(Clone)]
pub struct SharedSet(pub Arc<BTreeSet<Data>>);

impl SharedSet {
    #[inline]
    pub fn new(items: BTreeSet<Data>) -> Self {
        SharedSet(Arc::new(items))
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    pub fn contains(&self, value: &Data) -> bool {
        self.0.contains(value)
    }

    #[inline]
    pub fn iter(&self) -> alloc::collections::btree_set::Iter<'_, Data> {
        self.0.iter()
    }

    #[inline]
    pub fn make_mut(&mut self) -> &mut BTreeSet<Data> {
        Arc::make_mut(&mut self.0)
    }

    pub fn into_btree_set(mut self) -> BTreeSet<Data> {
        if Arc::strong_count(&self.0) == 1 {
            core::mem::take(Arc::make_mut(&mut self.0))
        } else {
            (*self.0).clone()
        }
    }
}

impl Debug for SharedSet {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(&*self.0, f)
    }
}

impl Drop for SharedSet {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) == 1 && !self.0.is_empty() {
            let set = core::mem::take(Arc::make_mut(&mut self.0));
            drain_drop_stack(set.into_iter().collect());
        }
    }
}

#[derive(Clone)]
struct LabelInner {
    pair: (String, Data),
    opaque: Option<Arc<OpaqueTag>>,
}

/// Shared nominal label `(tag, payload)` (`8` bytes inline on 64-bit targets)
/// with O(1) cloning, optional [`OpaqueTag`] sealing provenance, and iterative
/// non-recursive `Drop`.
#[derive(Clone)]
pub struct LabelBox {
    inner: Arc<LabelInner>,
}

const _: () = assert!(core::mem::size_of::<LabelBox>() <= 8);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<LabelBox>() == 8);

impl LabelBox {
    #[inline]
    pub fn new(name: String, payload: Data) -> Self {
        LabelBox {
            inner: Arc::new(LabelInner {
                pair: (name, payload),
                opaque: None,
            }),
        }
    }

    /// Creates a nominal label carrying [`OpaqueTag`] sealing provenance.
    #[inline]
    pub fn new_opaque(name: String, payload: Data, tag: OpaqueTag) -> Self {
        LabelBox {
            inner: Arc::new(LabelInner {
                pair: (name, payload),
                opaque: Some(Arc::new(tag)),
            }),
        }
    }

    /// Returns the optional opaque sealing provenance of this label.
    #[inline]
    pub fn opaque(&self) -> Option<&OpaqueTag> {
        self.inner.opaque.as_deref()
    }

    /// Returns a copy (or in-place updated value when uniquely owned) of this
    /// label tagged with `tag`.
    #[inline]
    pub fn into_opaque(mut self, tag: OpaqueTag) -> Self {
        Arc::make_mut(&mut self.inner).opaque = Some(Arc::new(tag));
        self
    }

    /// Returns a label with identical `(name, payload)` tagged with `tag`.
    #[inline]
    pub fn with_opaque(&self, tag: OpaqueTag) -> Self {
        LabelBox {
            inner: Arc::new(LabelInner {
                pair: self.inner.pair.clone(),
                opaque: Some(Arc::new(tag)),
            }),
        }
    }

    /// Returns a canonical shared `"None"` label wrapping `Data::Unit`
    /// (zero allocation per call under `std` via `OnceLock`, fresh allocation
    /// under `no_std`).
    #[inline]
    pub fn none_shared() -> Self {
        #[cfg(feature = "std")]
        {
            static NONE_LABEL: std::sync::OnceLock<LabelBox> = std::sync::OnceLock::new();
            NONE_LABEL
                .get_or_init(|| LabelBox::new(String::from("None"), Data::Unit))
                .clone()
        }
        #[cfg(not(feature = "std"))]
        {
            LabelBox::new(String::from("None"), Data::Unit)
        }
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.inner)
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.inner, &other.inner)
    }

    #[inline]
    pub fn payload_mut(&mut self) -> &mut Data {
        &mut Arc::make_mut(&mut self.inner).pair.1
    }

    pub fn into_parts(mut self) -> (String, Data) {
        if let Some(inner) = Arc::get_mut(&mut self.inner) {
            let name = core::mem::take(&mut inner.pair.0);
            let val = core::mem::replace(&mut inner.pair.1, Data::Unit);
            (name, val)
        } else {
            (self.inner.pair.0.clone(), self.inner.pair.1.clone())
        }
    }
}

impl Deref for LabelBox {
    type Target = (String, Data);
    #[inline]
    fn deref(&self) -> &(String, Data) {
        &self.inner.pair
    }
}

impl AsRef<(String, Data)> for LabelBox {
    #[inline]
    fn as_ref(&self) -> &(String, Data) {
        &self.inner.pair
    }
}

impl PartialEq for LabelBox {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.inner, &other.inner)
            || (self.opaque() == other.opaque() && self.inner.pair == other.inner.pair)
    }
}

impl Eq for LabelBox {}

impl Ord for LabelBox {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if Arc::ptr_eq(&self.inner, &other.inner) {
            Ordering::Equal
        } else {
            self.opaque()
                .cmp(&other.opaque())
                .then_with(|| self.inner.pair.0.cmp(&other.inner.pair.0))
                .then_with(|| self.inner.pair.1.cmp(&other.inner.pair.1))
        }
    }
}

impl PartialOrd for LabelBox {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for LabelBox {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        if let Some(tag) = self.opaque() {
            return write!(f, "#<Opaque {}>", tag.type_name);
        }
        Debug::fmt(&self.inner.pair, f)
    }
}

impl Drop for LabelBox {
    fn drop(&mut self) {
        if let Some(inner) = Arc::get_mut(&mut self.inner) {
            if inner.pair.1.may_nest_containers() {
                let payload = core::mem::replace(&mut inner.pair.1, Data::Unit);
                drain_drop_stack(vec![payload]);
            }
        }
    }
}

/// Iteratively detaches and drops arbitrarily deep nested [`Data`] trees on a
/// heap worklist so destroying deeply nested structures never overflows the
/// native Rust stack.
pub fn drain_drop_stack(mut stack: Vec<Data>) {
    while let Some(mut node) = stack.pop() {
        match &mut node {
            Data::Label(lbl) => {
                if let Some(inner) = Arc::get_mut(&mut lbl.inner) {
                    if inner.pair.1.may_nest_containers() {
                        stack.push(core::mem::replace(&mut inner.pair.1, Data::Unit));
                    }
                }
            }
            Data::Tuple(t) => {
                if Arc::strong_count(&t.0) == 1 && !t.0.is_empty() {
                    stack.extend(core::mem::take(Arc::make_mut(&mut t.0)));
                }
            }
            Data::List(ls) => {
                if let Some(elems) = ls.take_unique_backing(false) {
                    stack.extend(elems);
                }
            }
            Data::Record(rec) => {
                if Arc::strong_count(rec) == 1 && !rec.is_empty() {
                    match &mut Arc::make_mut(rec).entries {
                        RecordEntries::Small(v) => {
                            for (_, d) in core::mem::take(v) {
                                stack.push(d);
                            }
                        }
                        RecordEntries::Large(m) => {
                            for (_, d) in core::mem::take(m) {
                                stack.push(d);
                            }
                        }
                    }
                }
            }
            Data::Map(m) => {
                if Arc::strong_count(&m.0) == 1 && !m.0.is_empty() {
                    for (k, v) in core::mem::take(Arc::make_mut(&mut m.0)) {
                        stack.push(k);
                        stack.push(v);
                    }
                }
            }
            Data::Set(s) => {
                if Arc::strong_count(&s.0) == 1 && !s.0.is_empty() {
                    stack.extend(core::mem::take(Arc::make_mut(&mut s.0)));
                }
            }
            Data::PartialBuiltin(pb) => {
                if Arc::strong_count(&pb.0) == 1 && !pb.0.args.is_empty() {
                    stack.extend(core::mem::take(&mut Arc::make_mut(&mut pb.0).args));
                }
            }
            Data::HostFn(hf) => {
                if let Some(inner) = Arc::get_mut(&mut hf.0) {
                    if let HostFnCallback::Curried { applied, .. } = &mut inner.callback {
                        if !applied.is_empty() {
                            stack.extend(core::mem::take(applied).into_vec());
                        }
                    }
                }
            }
            Data::Closure(c) => {
                stack.extend(core::mem::take(&mut c.partial_args));
                for up in core::mem::take(&mut c.captures) {
                    if let crate::closure::Upvalue::Strong(cell) = up {
                        if Arc::strong_count(&cell) == 1 {
                            if let Some(inner) = crate::sync::lock_unpoisoned(&cell.slot).take() {
                                stack.push(inner);
                            }
                        }
                    }
                }
                for group in core::mem::take(&mut c.rec_groups) {
                    if Arc::strong_count(&group) == 1 {
                        let mut guard = crate::sync::lock_unpoisoned(&group.slots);
                        for slot in guard.iter_mut() {
                            if let Some(inner) = slot.take() {
                                stack.push(inner);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Built-in KikkoScript datatypes.
///
/// All heap/wide variants are thin `Arc`/`Box` handles (`<= 16` bytes), keeping
/// every `Data` value compact (`<= 24` bytes in 100% `#![forbid(unsafe_code)]`
/// Rust) with O(1) cloning and iterative stack-safe `Eq`, `Ord`, `Display`, and
/// `Drop`.
#[non_exhaustive]
#[derive(Clone)]
pub enum Data {
    // KikkoScript Data (Atomic)
    /// Float Numbers, represented as double-precision floating points.
    Float(f64),
    /// Signed 64-bit integer.
    Integer(i64),
    /// Exact normalized rational number (`i128 / u128`, boxed to stay compact).
    Rat(Box<Rat>),

    /// A boolean (`true` or `false`).
    Boolean(bool),
    /// Copy-on-write UTF-8 encoded string (O(1) clone).
    String(SharedString),
    /// First-class immutable interned keyword atom (`:host`, `:prod`).
    Keyword(SharedString),
    /// Copy-on-write O(1)-sliceable immutable byte buffer `Bytes`.
    Bytes(KkBytes),
    /// Zeroize-on-drop immutable secret byte buffer `Secret-Bytes`.
    SecretBytes(SecretBytes),
    /// Copy-on-write dense contiguous `f64` array `F64Array`.
    FloatArray(Arc<Vec<f64>>),
    /// Pre-compiled Raku-style regular expression (`rx{...}`).
    Regex(Arc<RegexProgram>),

    /// Represents a function, i.e. some bytecode without a context.
    Lambda(Arc<Lambda>),

    /// Some bytecode with a context that can be run.
    Closure(Box<Closure>),

    /// First-class built-in pure VM primitive (e.g. `map-assoc`, `set-union`).
    Builtin(Builtin),

    /// Partially applied curried built-in VM primitive (e.g. `map-assoc 'k'`).
    PartialBuiltin(PartialBuiltin),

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
    RestartChecker(Arc<[String]>),

    /// Callable bound to `decline` inside a `handle` arm; forwards the active
    /// effect/condition (preserving its live restarts) to enclosing handlers.
    Decliner(ContinuationHandle),

    /// `Kind` is a bare nominal tag name used by `Label` / `UnLabel` / `TryUnLabel`.
    Kind(SharedString),
    /// A Label is a nominal tag wrapping an inner value (or `Data::Unit` for
    /// zero-argument variants such as `None`).
    Label(LabelBox),

    // Compound Datatypes
    /// The empty tuple `()`.
    Unit,
    /// Copy-on-write non-empty tuple `(a, b)` (O(1) clone).
    Tuple(SharedTuple),
    /// Copy-on-write O(1)-sliceable list `[a, b, c]`.
    List(ListSlice),
    /// A copy-on-write record (nominal `Rec { x = 1, y = 2 }` or module export map).
    Record(Arc<RecordData>),
    /// Copy-on-write immutable associative map `Map k v`.
    Map(SharedMap),
    /// Copy-on-write immutable ordered set `Set a`.
    Set(SharedSet),
    /// Opaque, safe `Send + Sync` Rust host object (`DBPool`, `Regex`, etc.).
    UserData(UserDataHandle),
    /// First-class inline native Rust callback registered by [`Host::with_fn`].
    HostFn(HostFnHandle),
}

const _: () = assert!(core::mem::size_of::<Data>() <= 24);

impl Data {
    /// Returns `true` when dropping this `Data` could recursively drop nested
    /// `Data` containers (requiring iterative `drain_drop_stack` to prevent
    /// native call-stack overflow on deeply nested values). Flat leaf values
    /// (ints, floats, strings, bytes, etc.) drop inline in O(1).
    #[inline]
    pub fn may_nest_containers(&self) -> bool {
        matches!(
            self,
            Data::Tuple(_)
                | Data::List(_)
                | Data::Record(_)
                | Data::Map(_)
                | Data::Set(_)
                | Data::Label(_)
                | Data::Closure(_)
                | Data::Lambda(_)
                | Data::PartialBuiltin(_)
                | Data::HostFn(_)
                | Data::Continuation(_)
                | Data::RestartInvoker(_)
                | Data::Decliner(_)
        )
    }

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

    /// Convenience constructor for a partially applied curried `Builtin`.
    pub fn partial_builtin(builtin: Builtin, args: Vec<Data>) -> Data {
        Data::PartialBuiltin(PartialBuiltin::new(builtin, args))
    }

    /// Returns a static diagnostic type tag for this value in O(1) without cloning.
    pub fn kind_name(&self) -> &'static str {
        match self {
            Data::Float(_) => "Float",
            Data::Integer(_) => "Int",
            Data::Rat(_) => "Rat",
            Data::Boolean(_) => "Bool",
            Data::String(_) => "String",
            Data::Keyword(_) => "Keyword",
            Data::Bytes(_) => "Bytes",
            Data::SecretBytes(_) => "Secret-Bytes",
            Data::FloatArray(_) => "F64Array",
            Data::Regex(_) => "Regex",
            Data::Lambda(_) => "Lambda",
            Data::Closure(_) => "Closure",
            Data::Builtin(_) => "Builtin",
            Data::PartialBuiltin(_) => "PartialBuiltin",
            Data::Effect(_) => "Effect",
            Data::Continuation(_) => "Continuation",
            Data::RestartInvoker(_) => "RestartInvoker",
            Data::RestartChecker(_) => "RestartChecker",
            Data::Decliner(_) => "Decliner",
            Data::Kind(_) => "Kind",
            Data::Label(_) => "Label",
            Data::Unit => "Unit",
            Data::Tuple(_) => "Tuple",
            Data::List(_) => "List",
            Data::Record(_) => "Record",
            Data::Map(_) => "Map",
            Data::Set(_) => "Set",
            Data::UserData(_) => "UserData",
            Data::HostFn(_) => "HostFn",
        }
    }

    /// Convenience constructor for a first-class native Rust [`Data::HostFn`].
    pub fn host_fn<F>(name: impl Into<String>, func: F) -> Data
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        Data::HostFn(HostFnHandle::new(name, func))
    }

    /// Convenience constructor for a stateful/impure native Rust [`Data::HostFn`]
    /// rejected by `std.par` / `Host::par_call`.
    pub fn impure_host_fn<F>(name: impl Into<String>, func: F) -> Data
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        Data::HostFn(HostFnHandle::new_impure(name, func))
    }

    /// Convenience constructor for a nominal `Data::Label`.
    pub fn label(name: impl Into<String>, value: Data) -> Data {
        Data::Label(LabelBox::new(name.into(), value))
    }

    /// Returns a canonical shared `Data::Label("None", Data::Unit)` singleton
    /// (zero allocation per call under `std` via `OnceLock`, fresh allocation
    /// under `no_std`).
    #[inline]
    pub fn none_shared() -> Data {
        Data::Label(LabelBox::none_shared())
    }

    /// Convenience constructor for a first-class `Data::Effect`.
    pub fn effect(id: EffectId, name: impl Into<String>) -> Data {
        Data::Effect(Box::new((id, name.into())))
    }

    /// Convenience constructor for a copy-on-write `Data::String`.
    #[inline]
    pub fn string(s: impl Into<SharedString>) -> Data {
        Data::String(s.into())
    }

    /// Convenience constructor for a copy-on-write `Data::Keyword`.
    #[inline]
    pub fn keyword(k: impl Into<SharedString>) -> Data {
        Data::Keyword(k.into())
    }

    /// Convenience constructor for a copy-on-write `Data::Kind`.
    #[inline]
    pub fn kind(s: impl Into<SharedString>) -> Data {
        Data::Kind(s.into())
    }

    /// Convenience constructor for a copy-on-write `Data::Tuple`.
    pub fn tuple(items: Vec<Data>) -> Data {
        Data::Tuple(SharedTuple::new(items))
    }

    /// Convenience constructor for a copy-on-write O(1)-sliceable `Data::List`.
    pub fn list(items: Vec<Data>) -> Data {
        Data::List(ListSlice::new(items))
    }

    /// Returns a canonical shared empty `Data::List` singleton.
    #[inline]
    pub fn empty_list_shared() -> Data {
        Data::List(ListSlice::empty_shared())
    }

    /// Convenience constructor for a copy-on-write `Data::Record`.
    pub fn record(fields: BTreeMap<String, Data>) -> Data {
        Data::Record(Arc::new(RecordData::from_btree_map(fields)))
    }

    /// Returns a canonical shared empty `Data::Record` singleton backed by
    /// `RecordData::Small(Vec::new())` (zero allocation per call under `std`
    /// via `OnceLock`, direct `Arc::new` under `no_std`).
    #[inline]
    pub fn empty_record_shared() -> Data {
        #[cfg(feature = "std")]
        {
            static EMPTY_RECORD: std::sync::OnceLock<Arc<RecordData>> = std::sync::OnceLock::new();
            Data::Record(Arc::clone(
                EMPTY_RECORD.get_or_init(|| Arc::new(RecordData::empty())),
            ))
        }
        #[cfg(not(feature = "std"))]
        {
            Data::Record(Arc::new(RecordData::empty()))
        }
    }

    /// Convenience constructor for a copy-on-write `Data::Record` directly from
    /// strictly ascending, unique `(key, value)` pairs without an intermediate
    /// `BTreeMap` or re-sorting when `entries.len() <= SMALL_RECORD_LIMIT`.
    ///
    /// # Preconditions
    ///
    /// Callers must pass `entries` sorted in strictly ascending lexicographical
    /// order by key with no duplicate keys (`entries[i].0 < entries[i + 1].0`
    /// for every adjacent pair). Violating this precondition triggers a
    /// `debug_assert` in debug builds and breaks binary-search operations on
    /// [`RecordData::Small`] in release builds. Use [`Data::record_from_pairs`]
    /// when key ordering or uniqueness is not guaranteed. When
    /// `entries.len() > SMALL_RECORD_LIMIT`, safely falls back through
    /// [`RecordData::from_btree_map`].
    #[inline]
    pub fn record_from_sorted_small(entries: Vec<(String, Data)>) -> Data {
        Data::Record(Arc::new(RecordData::from_sorted_small(entries)))
    }

    /// Convenience constructor for a copy-on-write `Data::Record` directly from
    /// key/value pairs (avoids `BTreeMap` allocation for `<= 8` fields).
    pub fn record_from_pairs(pairs: Vec<(String, Data)>) -> Data {
        Data::Record(Arc::new(RecordData::from_pairs(pairs)))
    }

    /// Convenience constructor for a copy-on-write `Data::Map`.
    pub fn map(entries: BTreeMap<Data, Data>) -> Data {
        Data::Map(SharedMap::new(entries))
    }

    /// Returns a canonical shared empty `Data::Map` singleton.
    #[inline]
    pub fn empty_map_shared() -> Data {
        Data::Map(SharedMap::empty_shared())
    }

    /// Convenience constructor for a copy-on-write `Data::Set`.
    pub fn set(items: BTreeSet<Data>) -> Data {
        Data::Set(SharedSet::new(items))
    }

    /// Convenience constructor for an exact `Data::Rat`.
    pub fn rat(r: Rat) -> Data {
        Data::Rat(Box::new(r))
    }

    /// Convenience constructor for a copy-on-write `Data::Bytes`.
    pub fn bytes(buf: Vec<u8>) -> Data {
        Data::Bytes(KkBytes::new(buf))
    }

    /// Convenience constructor for a zeroize-on-drop `Data::SecretBytes`.
    pub fn secret_bytes(buf: Vec<u8>) -> Data {
        Data::SecretBytes(SecretBytes::new(buf))
    }

    /// Convenience constructor for a nominal label carrying [`OpaqueTag`] sealing provenance.
    pub fn label_opaque(name: impl Into<String>, payload: Data, tag: OpaqueTag) -> Data {
        Data::Label(LabelBox::new_opaque(name.into(), payload, tag))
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
            Data::Keyword(_) => 29,
            Data::Bytes(_) => 6,
            Data::SecretBytes(_) => 30,
            Data::FloatArray(_) => 7,
            Data::Regex(_) => 27,
            Data::Kind(_) => 8,
            Data::Label(_) => 9,
            Data::Tuple(_) => 10,
            Data::List(_) => 11,
            Data::Record(_) => 12,
            Data::Map(_) => 13,
            Data::Set(_) => 14,
            Data::Effect(_) => 15,
            Data::Builtin(_) => 16,
            Data::PartialBuiltin(_) => 28,
            Data::Lambda(_) => 17,
            Data::Closure(_) => 18,
            Data::Continuation(_) => 19,
            Data::RestartInvoker(_) => 20,
            Data::RestartChecker(_) => 21,
            Data::Decliner(_) => 22,
            Data::UserData(_) => 23,
            Data::HostFn(_) => 24,
        }
    }

    /// Iterative, streaming, memory-bounded formatter used by `Display` and
    /// internal primitive stringification so deeply nested trees or shared
    /// `Arc` DAGs never overflow the Rust stack or allocate gigabytes before
    /// hitting a sandbox `memory_budget`.
    #[allow(clippy::result_unit_err)]
    pub fn format_bounded(&self, max_bytes: usize) -> core::result::Result<String, ()> {
        let mut out = String::new();
        self.write_iterative(&mut out, Some(max_bytes), false, &[])?;
        Ok(out)
    }

    /// Iterative, streaming, memory-bounded diagnostic formatter used by
    /// `inspect` and REPL output: quotes strings (`"hi"`), displays record
    /// fields (`{ host = "a" }`), maps (`{ :k "v" }`), sets (`#{1, 2}`), and
    /// opaque callables (`<fn>`). Renders opaque values from foreign scopes as
    /// `#<Opaque TypeName>`.
    #[allow(clippy::result_unit_err)]
    pub fn format_inspect_bounded(&self, max_bytes: usize) -> core::result::Result<String, ()> {
        self.format_inspect_bounded_in_scopes(max_bytes, &[])
    }

    /// Like [`Data::format_inspect_bounded`], revealing internal fields/payloads
    /// of opaque values whose `scope_id` is listed in `active_scopes` while
    /// sealing every foreign opaque value as `#<Opaque TypeName>`.
    #[allow(clippy::result_unit_err)]
    pub fn format_inspect_bounded_in_scopes(
        &self,
        max_bytes: usize,
        active_scopes: &[u64],
    ) -> core::result::Result<String, ()> {
        let mut out = String::new();
        self.write_iterative(&mut out, Some(max_bytes), true, active_scopes)?;
        Ok(out)
    }

    /// Formats a bounded diagnostic inspect preview (at most `max_bytes` bytes
    /// plus `"..."`) for REPL output and debugging.
    pub fn format_inspect_preview(&self, max_bytes: usize) -> String {
        let mut out = String::new();
        match self.write_iterative(&mut out, Some(max_bytes), true, &[]) {
            Ok(()) => out,
            Err(()) => {
                while out.len() > max_bytes || !out.is_char_boundary(out.len()) {
                    out.pop();
                }
                out.push_str("...");
                out
            }
        }
    }

    /// Formats a bounded human-readable preview (at most `max_bytes` bytes plus
    /// `"..."`) for VM, builtin, and host error diagnostics so hostile DAGs or
    /// huge collections can never DoS error formatting.
    pub fn format_preview(&self, max_bytes: usize) -> String {
        let mut out = String::new();
        match self.write_iterative(&mut out, Some(max_bytes), false, &[]) {
            Ok(()) => out,
            Err(()) => {
                while out.len() > max_bytes || !out.is_char_boundary(out.len()) {
                    out.pop();
                }
                out.push_str("...");
                out
            }
        }
    }

    fn write_iterative<W: FmtWrite>(
        &self,
        out: &mut W,
        max_bytes: Option<usize>,
        inspect_mode: bool,
        active_scopes: &[u64],
    ) -> core::result::Result<(), ()> {
        enum Task<'a> {
            Lit(&'a str),
            Val(&'a Data),
        }

        let cap_opt = max_bytes.map(|l| l.saturating_add(2));
        let max_stack = max_bytes.map(|l| l.saturating_mul(4).saturating_add(64));
        let mut written = 0usize;
        let mut push_str = |s: &str, out: &mut W| -> core::result::Result<(), ()> {
            written = written.saturating_add(s.len());
            if let Some(limit) = max_bytes {
                if written > limit {
                    return Err(());
                }
            }
            out.write_str(s).map_err(|_| ())
        };

        let mut stack = vec![Task::Val(self)];
        while let Some(task) = stack.pop() {
            if let Some(limit) = max_stack {
                if stack.len() > limit {
                    return Err(());
                }
            }
            match task {
                Task::Lit(s) => push_str(s, out)?,
                Task::Val(val) => match val {
                    Data::Float(n) => push_str(&format!("{}", n), out)?,
                    Data::Integer(n) => push_str(&format!("{}", n), out)?,
                    Data::Rat(r) => push_str(&format!("{}", r), out)?,
                    Data::Boolean(b) => push_str(if *b { "true" } else { "false" }, out)?,
                    Data::String(s) => {
                        if inspect_mode {
                            push_str("\"", out)?;
                            for ch in s.as_str().chars() {
                                match ch {
                                    '\\' => push_str("\\\\", out)?,
                                    '"' => push_str("\\\"", out)?,
                                    '\n' => push_str("\\n", out)?,
                                    '\r' => push_str("\\r", out)?,
                                    '\t' => push_str("\\t", out)?,
                                    '\0' => push_str("\\0", out)?,
                                    c if c.is_control() => {
                                        push_str(&format!("\\u{{{:x}}}", c as u32), out)?;
                                    }
                                    c => {
                                        let mut buf = [0u8; 4];
                                        push_str(c.encode_utf8(&mut buf), out)?;
                                    }
                                }
                            }
                            push_str("\"", out)?;
                        } else {
                            push_str(s.as_str(), out)?;
                        }
                    }
                    Data::Keyword(k) => {
                        push_str(":", out)?;
                        if inspect_mode {
                            if let Some(limit) = max_bytes {
                                if k.len() > limit {
                                    return Err(());
                                }
                            }
                            if k.as_str().chars().any(char::is_control) {
                                for ch in k.as_str().chars() {
                                    match ch {
                                        '\n' => push_str("\\n", out)?,
                                        '\r' => push_str("\\r", out)?,
                                        '\t' => push_str("\\t", out)?,
                                        '\0' => push_str("\\0", out)?,
                                        c if c.is_control() => {
                                            push_str(&format!("\\u{{{:x}}}", c as u32), out)?;
                                        }
                                        c => {
                                            let mut buf = [0u8; 4];
                                            push_str(c.encode_utf8(&mut buf), out)?;
                                        }
                                    }
                                }
                            } else {
                                push_str(k.as_str(), out)?;
                            }
                        } else {
                            push_str(k.as_str(), out)?;
                        }
                    }
                    Data::Bytes(buf) => {
                        let mut tmp = format!("#<bytes {}:", buf.len());
                        for b in buf.iter().take(16) {
                            let _ = write!(tmp, " {:02x}", b);
                        }
                        if buf.len() > 16 {
                            tmp.push_str(" ...");
                        }
                        tmp.push('>');
                        push_str(&tmp, out)?;
                    }
                    Data::SecretBytes(_) => {
                        push_str("#<secret-bytes>", out)?;
                    }
                    Data::FloatArray(vals) => {
                        push_str("f64[", out)?;
                        for (idx, v) in vals.iter().enumerate() {
                            if idx > 0 {
                                push_str(", ", out)?;
                            }
                            push_str(&format!("{}", v), out)?;
                        }
                        push_str("]", out)?;
                    }
                    Data::Regex(rx) => {
                        if let Some(limit) = max_bytes {
                            if rx.source().len().saturating_add(2) > limit {
                                return Err(());
                            }
                        }
                        let formatted = format!("{}", rx);
                        if inspect_mode && formatted.chars().any(char::is_control) {
                            for ch in formatted.chars() {
                                match ch {
                                    '\n' => push_str("\\n", out)?,
                                    '\r' => push_str("\\r", out)?,
                                    '\t' => push_str("\\t", out)?,
                                    '\0' => push_str("\\0", out)?,
                                    c if c.is_control() => {
                                        push_str(&format!("\\u{{{:x}}}", c as u32), out)?;
                                    }
                                    c => {
                                        let mut buf = [0u8; 4];
                                        push_str(c.encode_utf8(&mut buf), out)?;
                                    }
                                }
                            }
                        } else {
                            push_str(&formatted, out)?;
                        }
                    }
                    Data::Lambda(_) | Data::Closure(_) => {
                        push_str(if inspect_mode { "<fn>" } else { "Function" }, out)?
                    }
                    Data::Builtin(b) => {
                        if inspect_mode {
                            push_str(&format!("<fn {}>", b.name()), out)?
                        } else {
                            push_str(&format!("Builtin({})", b.name()), out)?
                        }
                    }
                    Data::PartialBuiltin(pb) => {
                        if inspect_mode {
                            push_str(&format!("<fn {}>", pb.0.builtin.name()), out)?
                        } else {
                            push_str(&format!("Builtin({})", pb.0.builtin.name()), out)?
                        }
                    }
                    Data::Effect(eff) => {
                        if inspect_mode {
                            push_str(&format!("<effect {}>", eff.1), out)?
                        } else {
                            push_str(&format!("Effect({})", eff.1), out)?
                        }
                    }
                    Data::Continuation(_) => {
                        push_str(if inspect_mode { "<continuation>" } else { "Continuation" }, out)?
                    }
                    Data::RestartInvoker(_) => push_str(
                        if inspect_mode {
                            "<restart-invoker>"
                        } else {
                            "RestartInvoker"
                        },
                        out,
                    )?,
                    Data::RestartChecker(_) => push_str(
                        if inspect_mode {
                            "<restart-checker>"
                        } else {
                            "RestartChecker"
                        },
                        out,
                    )?,
                    Data::Decliner(_) => {
                        push_str(if inspect_mode { "<decliner>" } else { "Decliner" }, out)?
                    }
                    Data::Kind(n) => push_str(n.as_str(), out)?,
                    Data::Label(lbl) => {
                        if let Some(tag) = lbl.opaque() {
                            if !active_scopes.contains(&tag.scope_id) {
                                push_str("#<Opaque ", out)?;
                                push_str(&tag.type_name, out)?;
                                push_str(">", out)?;
                                continue;
                            }
                        }
                        if matches!(lbl.1, Data::Unit) {
                            push_str(&lbl.0, out)?;
                        } else {
                            stack.push(Task::Val(&lbl.1));
                            stack.push(Task::Lit(" "));
                            stack.push(Task::Lit(&lbl.0));
                        }
                    }
                    Data::Unit => push_str("()", out)?,
                    Data::Tuple(t) => {
                        let cap = cap_opt;
                        let truncated = cap.is_some_and(|c| t.len() > c);
                        let len = cap.map_or(t.len(), |c| t.len().min(c));
                        if truncated {
                            stack.push(Task::Lit("..."));
                        }
                        if t.len() == 1 && !truncated {
                            stack.push(Task::Lit(",)"));
                        } else {
                            stack.push(Task::Lit(")"));
                        }
                        for (idx, item) in t.iter().take(len).enumerate().rev() {
                            stack.push(Task::Val(item));
                            if idx > 0 {
                                stack.push(Task::Lit(", "));
                            }
                        }
                        stack.push(Task::Lit("("));
                    }
                    Data::List(items) => {
                        let cap = cap_opt;
                        let len = cap.map_or(items.len(), |c| items.len().min(c));
                        if cap.is_some_and(|c| items.len() > c) {
                            stack.push(Task::Lit("..."));
                        }
                        stack.push(Task::Lit("]"));
                        for (idx, item) in items.iter().take(len).enumerate().rev() {
                            stack.push(Task::Val(item));
                            if idx > 0 {
                                stack.push(Task::Lit(", "));
                            }
                        }
                        stack.push(Task::Lit("["));
                    }
                    Data::Record(fields) => {
                        if let Some(tag) = fields.opaque() {
                            if !active_scopes.contains(&tag.scope_id) {
                                push_str("#<Opaque ", out)?;
                                push_str(&tag.type_name, out)?;
                                push_str(">", out)?;
                                continue;
                            }
                        }
                        if fields.is_empty() {
                            push_str("{}", out)?;
                        } else {
                            let cap = cap_opt;
                            let entries: Vec<(&String, &Data)> = match cap {
                                Some(c) => fields.iter().take(c).collect(),
                                None => fields.iter().collect(),
                            };
                            stack.push(Task::Lit(" }"));
                            for (idx, (k, v)) in entries.into_iter().enumerate().rev() {
                                stack.push(Task::Val(v));
                                stack.push(Task::Lit(if inspect_mode { " = " } else { ": " }));
                                stack.push(Task::Lit(k.as_str()));
                                if idx > 0 {
                                    stack.push(Task::Lit(", "));
                                }
                            }
                            stack.push(Task::Lit("{ "));
                        }
                    }
                    Data::Map(entries) => {
                        if entries.is_empty() {
                            push_str("{}", out)?;
                        } else {
                            let cap = cap_opt;
                            let items: Vec<(&Data, &Data)> = match cap {
                                Some(c) => entries.iter().take(c).collect(),
                                None => entries.iter().collect(),
                            };
                            stack.push(Task::Lit(" }"));
                            for (idx, (k, v)) in items.into_iter().enumerate().rev() {
                                stack.push(Task::Val(v));
                                stack.push(Task::Lit(if inspect_mode { " " } else { ": " }));
                                stack.push(Task::Val(k));
                                if idx > 0 {
                                    stack.push(Task::Lit(", "));
                                }
                            }
                            stack.push(Task::Lit("{ "));
                        }
                    }
                    Data::Set(items) => {
                        if items.is_empty() {
                            push_str("#{}", out)?;
                        } else {
                            let cap = cap_opt;
                            let elems: Vec<&Data> = match cap {
                                Some(c) => items.iter().take(c).collect(),
                                None => items.iter().collect(),
                            };
                            stack.push(Task::Lit(if inspect_mode { "}" } else { " }" }));
                            for (idx, item) in elems.into_iter().enumerate().rev() {
                                stack.push(Task::Val(item));
                                if idx > 0 {
                                    stack.push(Task::Lit(", "));
                                }
                            }
                            stack.push(Task::Lit(if inspect_mode { "#{" } else { "#{ " }));
                        }
                    }
                    Data::UserData(u) => {
                        if inspect_mode {
                            push_str(&format!("<userdata {}>", u.type_name()), out)?
                        } else {
                            push_str(&format!("UserData({})", u.type_name()), out)?
                        }
                    }
                    Data::HostFn(hf) => {
                        if inspect_mode {
                            push_str(&format!("<host-fn {}>", hf.name()), out)?
                        } else {
                            push_str(&format!("HostFn({})", hf.name()), out)?
                        }
                    }
                },
            }
        }
        Ok(())
    }

    /// Compares two [`Data`] values iteratively with `Arc::ptr_eq`
    /// short-circuiting and an optional node-visit budget (returns `Err(())`
    /// when a hostile unshared or DAG comparison exceeds `max_nodes`).
    #[allow(clippy::result_unit_err)]
    pub fn cmp_bounded(&self, other: &Self, max_nodes: Option<usize>) -> core::result::Result<Ordering, ()> {
        self.cmp_bounded_with_work(other, max_nodes).map(|(ord, _)| ord)
    }

    /// Like [`Data::cmp_bounded`], also returning the total structural work
    /// units consumed (counting node visits plus proportional leaf length for
    /// long strings, byte buffers, and `FloatArray`s) so VM comparison opcodes
    /// can charge proportional step budget.
    #[allow(clippy::result_unit_err)]
    pub fn cmp_bounded_with_work(
        &self,
        other: &Self,
        max_work: Option<usize>,
    ) -> core::result::Result<(Ordering, usize), ()> {
        const MAX_SEEN_PAIRS: usize = 65_536;

        enum CmpTask<'a> {
            Data(&'a Data, &'a Data),
            DataSlices(&'a [Data], &'a [Data]),
            RecordIters(RecordIter<'a>, RecordIter<'a>),
            MapIters(
                alloc::collections::btree_map::Iter<'a, Data, Data>,
                alloc::collections::btree_map::Iter<'a, Data, Data>,
            ),
            SetIters(
                alloc::collections::btree_set::Iter<'a, Data>,
                alloc::collections::btree_set::Iter<'a, Data>,
            ),
            Str(&'a str, &'a str),
            Usize(usize, usize),
            UpvalueSlices(&'a [crate::closure::Upvalue], &'a [crate::closure::Upvalue]),
        }

        let mut work = 0usize;
        let mut seen_pairs: Option<BTreeSet<(u8, usize, usize, usize)>> = None;
        let mut stack = vec![CmpTask::Data(self, other)];

        let mut check_seen =
            |work: usize,
             rank: u8,
             pa: usize,
             pb: usize,
             extra: usize|
             -> core::result::Result<bool, ()> {
                if work <= 64 {
                    return Ok(false);
                }
                let set = seen_pairs.get_or_insert_with(BTreeSet::new);
                let key = (rank, pa, pb, extra);
                if set.contains(&key) {
                    return Ok(true);
                }
                if set.len() >= MAX_SEEN_PAIRS {
                    if max_work.is_some() {
                        return Err(());
                    }
                    // Unbounded Ord::cmp fallback: stop growing memo set so
                    // untracked heap memory stays strictly capped.
                    return Ok(false);
                }
                set.insert(key);
                Ok(false)
            };

        while let Some(task) = stack.pop() {
            work = work.saturating_add(1);
            if let Some(limit) = max_work {
                if work > limit {
                    return Err(());
                }
            }
            match task {
                CmpTask::DataSlices(mut sa, mut sb) => {
                    if let (Some((xa, rest_a)), Some((xb, rest_b))) =
                        (sa.split_first(), sb.split_first())
                    {
                        sa = rest_a;
                        sb = rest_b;
                        if !sa.is_empty() && !sb.is_empty() {
                            stack.push(CmpTask::DataSlices(sa, sb));
                        }
                        stack.push(CmpTask::Data(xa, xb));
                    }
                }
                CmpTask::RecordIters(mut ia, mut ib) => {
                    if let (Some((ka, va)), Some((kb, vb))) = (ia.next(), ib.next()) {
                        stack.push(CmpTask::RecordIters(ia, ib));
                        stack.push(CmpTask::Data(va, vb));
                        stack.push(CmpTask::Str(ka.as_str(), kb.as_str()));
                    }
                }
                CmpTask::MapIters(mut ia, mut ib) => {
                    if let (Some((ka, va)), Some((kb, vb))) = (ia.next(), ib.next()) {
                        stack.push(CmpTask::MapIters(ia, ib));
                        stack.push(CmpTask::Data(va, vb));
                        stack.push(CmpTask::Data(ka, kb));
                    }
                }
                CmpTask::SetIters(mut ia, mut ib) => {
                    if let (Some(xa), Some(xb)) = (ia.next(), ib.next()) {
                        stack.push(CmpTask::SetIters(ia, ib));
                        stack.push(CmpTask::Data(xa, xb));
                    }
                }
                CmpTask::Str(a, b) => {
                    work = work.saturating_add(a.len().min(b.len()) / 32);
                    if let Some(limit) = max_work {
                        if work > limit {
                            return Err(());
                        }
                    }
                    let ord = a.cmp(b);
                    if ord != Ordering::Equal {
                        return Ok((ord, work));
                    }
                }
                CmpTask::Usize(a, b) => {
                    let ord = a.cmp(&b);
                    if ord != Ordering::Equal {
                        return Ok((ord, work));
                    }
                }
                CmpTask::UpvalueSlices(ua, ub) => {
                    work = work.saturating_add(ua.len().min(ub.len()));
                    if let Some(limit) = max_work {
                        if work > limit {
                            return Err(());
                        }
                    }
                    let ord = ua.cmp(ub);
                    if ord != Ordering::Equal {
                        return Ok((ord, work));
                    }
                }
                CmpTask::Data(lhs, rhs) => {
                    if core::ptr::eq(lhs, rhs) {
                        continue;
                    }
                    let rank_cmp = lhs.discriminant_rank().cmp(&rhs.discriminant_rank());
                    if rank_cmp != Ordering::Equal {
                        return Ok((rank_cmp, work));
                    }
                    let leaf_ord = match (lhs, rhs) {
                        (Data::Unit, Data::Unit) => Ordering::Equal,
                        (Data::Boolean(a), Data::Boolean(b)) => a.cmp(b),
                        (Data::Integer(a), Data::Integer(b)) => a.cmp(b),
                        (Data::Float(a), Data::Float(b)) => cmp_f64_canonical(*a, *b),
                        (Data::Rat(a), Data::Rat(b)) => a.cmp(b),
                        (Data::String(a), Data::String(b)) => {
                            if a.ptr_eq(b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 32);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.as_bytes().cmp(b.as_bytes())
                            }
                        }
                        (Data::Keyword(a), Data::Keyword(b)) => {
                            if a.ptr_eq(b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 32);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.as_bytes().cmp(b.as_bytes())
                            }
                        }
                        (Data::Bytes(a), Data::Bytes(b)) => {
                            if a.ptr_eq(b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 32);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.as_slice().cmp(b.as_slice())
                            }
                        }
                        (Data::SecretBytes(a), Data::SecretBytes(b)) => {
                            work = work.saturating_add(a.len().min(b.len()) / 32);
                            if let Some(limit) = max_work {
                                if work > limit {
                                    return Err(());
                                }
                            }
                            a.ct_cmp(b)
                        }
                        (Data::FloatArray(a), Data::FloatArray(b)) => {
                            if Arc::ptr_eq(a, b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 8);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                let mut ord = Ordering::Equal;
                                for (x, y) in a.iter().zip(b.iter()) {
                                    ord = cmp_f64_canonical(*x, *y);
                                    if ord != Ordering::Equal {
                                        break;
                                    }
                                }
                                if ord == Ordering::Equal {
                                    a.len().cmp(&b.len())
                                } else {
                                    ord
                                }
                            }
                        }
                        (Data::Regex(a), Data::Regex(b)) => {
                            if Arc::ptr_eq(a, b) {
                                Ordering::Equal
                            } else {
                                let sym_work = a
                                    .sym_literal()
                                    .map_or(0, str::len)
                                    .min(b.sym_literal().map_or(0, str::len))
                                    / 32;
                                let param_work = a.params().len().min(b.params().len());
                                work = work.saturating_add(
                                    a.source().len().min(b.source().len()) / 32
                                        + sym_work
                                        + param_work,
                                );
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.source()
                                    .cmp(b.source())
                                    .then_with(|| {
                                        a.flags().format_adverbs().cmp(&b.flags().format_adverbs())
                                    })
                                    .then_with(|| a.sym_literal().cmp(&b.sym_literal()))
                                    .then_with(|| a.params().cmp(b.params()))
                            }
                        }
                        (Data::Kind(a), Data::Kind(b)) => {
                            if a.ptr_eq(b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 32);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.as_str().cmp(b.as_str())
                            }
                        }
                        (Data::Label(a), Data::Label(b)) => {
                            let pa = core::ptr::from_ref(a.as_ref()) as usize;
                            let pb = core::ptr::from_ref(b.as_ref()) as usize;
                            if pa == pb || check_seen(work, 1, pa, pb, 0)? {
                                Ordering::Equal
                            } else {
                                if let (Some(ta), Some(tb)) = (a.opaque(), b.opaque()) {
                                    work = work.saturating_add(
                                        ta.type_name.len().min(tb.type_name.len()) / 32,
                                    );
                                    if let Some(limit) = max_work {
                                        if work > limit {
                                            return Err(());
                                        }
                                    }
                                }
                                let opaque_ord = a.opaque().cmp(&b.opaque());
                                if opaque_ord != Ordering::Equal {
                                    opaque_ord
                                } else {
                                    work = work.saturating_add(a.0.len().min(b.0.len()) / 32);
                                    if let Some(limit) = max_work {
                                        if work > limit {
                                            return Err(());
                                        }
                                    }
                                    let name_ord = a.0.cmp(&b.0);
                                    if name_ord != Ordering::Equal {
                                        name_ord
                                    } else {
                                        stack.push(CmpTask::Data(&a.1, &b.1));
                                        Ordering::Equal
                                    }
                                }
                            }
                        }
                        (Data::Tuple(a), Data::Tuple(b)) => {
                            let pa = Arc::as_ptr(&a.0) as usize;
                            let pb = Arc::as_ptr(&b.0) as usize;
                            if !a.ptr_eq(b) && !check_seen(work, 2, pa, pb, 0)? {
                                stack.push(CmpTask::Usize(a.len(), b.len()));
                                if !a.is_empty() && !b.is_empty() {
                                    stack.push(CmpTask::DataSlices(&a.0, &b.0));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::List(a), Data::List(b)) => {
                            let same_slice_seen = a.len() == b.len()
                                && !a.is_empty()
                                && check_seen(
                                    work,
                                    3,
                                    a.as_slice().as_ptr() as usize,
                                    b.as_slice().as_ptr() as usize,
                                    a.len(),
                                )?;
                            if !a.ptr_eq(b) && !same_slice_seen {
                                stack.push(CmpTask::Usize(a.len(), b.len()));
                                if !a.is_empty() && !b.is_empty() {
                                    stack.push(CmpTask::DataSlices(a.as_slice(), b.as_slice()));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::Record(a), Data::Record(b)) => {
                            let pa = Arc::as_ptr(a) as usize;
                            let pb = Arc::as_ptr(b) as usize;
                            if Arc::ptr_eq(a, b) || check_seen(work, 4, pa, pb, 0)? {
                                Ordering::Equal
                            } else {
                                if let (Some(ta), Some(tb)) = (a.opaque(), b.opaque()) {
                                    work = work.saturating_add(
                                        ta.type_name.len().min(tb.type_name.len()) / 32,
                                    );
                                    if let Some(limit) = max_work {
                                        if work > limit {
                                            return Err(());
                                        }
                                    }
                                }
                                let opaque_ord = a.opaque().cmp(&b.opaque());
                                if opaque_ord != Ordering::Equal {
                                    opaque_ord
                                } else {
                                    stack.push(CmpTask::Usize(a.len(), b.len()));
                                    if !a.is_empty() && !b.is_empty() {
                                        stack.push(CmpTask::RecordIters(a.iter(), b.iter()));
                                    }
                                    Ordering::Equal
                                }
                            }
                        }
                        (Data::Map(a), Data::Map(b)) => {
                            let pa = Arc::as_ptr(&a.0) as usize;
                            let pb = Arc::as_ptr(&b.0) as usize;
                            if !a.ptr_eq(b) && !check_seen(work, 5, pa, pb, 0)? {
                                stack.push(CmpTask::Usize(a.len(), b.len()));
                                if !a.is_empty() && !b.is_empty() {
                                    stack.push(CmpTask::MapIters(a.iter(), b.iter()));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::Set(a), Data::Set(b)) => {
                            let pa = Arc::as_ptr(&a.0) as usize;
                            let pb = Arc::as_ptr(&b.0) as usize;
                            if !a.ptr_eq(b) && !check_seen(work, 6, pa, pb, 0)? {
                                stack.push(CmpTask::Usize(a.len(), b.len()));
                                if !a.is_empty() && !b.is_empty() {
                                    stack.push(CmpTask::SetIters(a.iter(), b.iter()));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::Effect(a), Data::Effect(b)) => {
                            a.0.raw().cmp(&b.0.raw()).then_with(|| a.1.cmp(&b.1))
                        }
                        (Data::Builtin(a), Data::Builtin(b)) => a.cmp(b),
                        (Data::PartialBuiltin(a), Data::PartialBuiltin(b)) => {
                            let pa = Arc::as_ptr(&a.0) as usize;
                            let pb = Arc::as_ptr(&b.0) as usize;
                            if a.ptr_eq(b) || check_seen(work, 7, pa, pb, 0)? {
                                Ordering::Equal
                            } else {
                                let ord = a.0.builtin.cmp(&b.0.builtin);
                                if ord != Ordering::Equal {
                                    ord
                                } else {
                                    stack.push(CmpTask::Usize(a.0.args.len(), b.0.args.len()));
                                    if !a.0.args.is_empty() && !b.0.args.is_empty() {
                                        stack.push(CmpTask::DataSlices(&a.0.args, &b.0.args));
                                    }
                                    Ordering::Equal
                                }
                            }
                        }
                        (Data::Lambda(a), Data::Lambda(b)) => {
                            let pa = Arc::as_ptr(a) as usize;
                            let pb = Arc::as_ptr(b) as usize;
                            if Arc::ptr_eq(a, b) || check_seen(work, 9, pa, pb, 0)? {
                                Ordering::Equal
                            } else {
                                work = work
                                    .saturating_add(a.code.len().min(b.code.len()) / 32)
                                    .saturating_add(a.captures.len().min(b.captures.len()));
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                let head_ord = a
                                    .decls
                                    .cmp(&b.decls)
                                    .then_with(|| a.arity.cmp(&b.arity))
                                    .then_with(|| a.code.cmp(&b.code))
                                    .then_with(|| a.captures.cmp(&b.captures));
                                if head_ord != Ordering::Equal {
                                    head_ord
                                } else {
                                    stack.push(CmpTask::Usize(
                                        a.constants.len(),
                                        b.constants.len(),
                                    ));
                                    if !a.constants.is_empty() && !b.constants.is_empty() {
                                        stack.push(CmpTask::DataSlices(
                                            &a.constants,
                                            &b.constants,
                                        ));
                                    }
                                    Ordering::Equal
                                }
                            }
                        }
                        (Data::Closure(a), Data::Closure(b)) => {
                            let pa = core::ptr::from_ref(a.as_ref()) as usize;
                            let pb = core::ptr::from_ref(b.as_ref()) as usize;
                            if pa == pb || check_seen(work, 8, pa, pb, 0)? {
                                Ordering::Equal
                            } else {
                                // LIFO order: push later fields first (`partial_args`, then
                                // `captures`), then inspect `lambda` head + `lambda.constants`
                                // iteratively under `max_work` and `seen_pairs`.
                                stack.push(CmpTask::Usize(
                                    a.partial_args.len(),
                                    b.partial_args.len(),
                                ));
                                if !a.partial_args.is_empty() && !b.partial_args.is_empty() {
                                    stack.push(CmpTask::DataSlices(
                                        &a.partial_args,
                                        &b.partial_args,
                                    ));
                                }
                                stack.push(CmpTask::UpvalueSlices(&a.captures, &b.captures));

                                let la = Arc::as_ptr(&a.lambda) as usize;
                                let lb = Arc::as_ptr(&b.lambda) as usize;
                                if Arc::ptr_eq(&a.lambda, &b.lambda)
                                    || check_seen(work, 9, la, lb, 0)?
                                {
                                    Ordering::Equal
                                } else {
                                    work = work
                                        .saturating_add(
                                            a.lambda.code.len().min(b.lambda.code.len()) / 32,
                                        )
                                        .saturating_add(
                                            a.lambda.captures.len().min(b.lambda.captures.len()),
                                        );
                                    if let Some(limit) = max_work {
                                        if work > limit {
                                            return Err(());
                                        }
                                    }
                                    let head_ord = a
                                        .lambda
                                        .decls
                                        .cmp(&b.lambda.decls)
                                        .then_with(|| a.lambda.arity.cmp(&b.lambda.arity))
                                        .then_with(|| a.lambda.code.cmp(&b.lambda.code))
                                        .then_with(|| a.lambda.captures.cmp(&b.lambda.captures));
                                    if head_ord != Ordering::Equal {
                                        head_ord
                                    } else {
                                        stack.push(CmpTask::Usize(
                                            a.lambda.constants.len(),
                                            b.lambda.constants.len(),
                                        ));
                                        if !a.lambda.constants.is_empty()
                                            && !b.lambda.constants.is_empty()
                                        {
                                            stack.push(CmpTask::DataSlices(
                                                &a.lambda.constants,
                                                &b.lambda.constants,
                                            ));
                                        }
                                        Ordering::Equal
                                    }
                                }
                            }
                        }
                        (Data::Continuation(a), Data::Continuation(b))
                        | (Data::RestartInvoker(a), Data::RestartInvoker(b))
                        | (Data::Decliner(a), Data::Decliner(b)) => a.cmp(b),
                        (Data::RestartChecker(a), Data::RestartChecker(b)) => {
                            if Arc::ptr_eq(a, b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()));
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.as_ref().cmp(b.as_ref())
                            }
                        }
                        (Data::UserData(a), Data::UserData(b)) => a.cmp(b),
                        (Data::HostFn(a), Data::HostFn(b)) => a.cmp(b),
                        _ => unreachable!("discriminant_rank matched identically"),
                    };
                    if leaf_ord != Ordering::Equal {
                        return Ok((leaf_ord, work));
                    }
                }
            }
        }
        Ok((Ordering::Equal, work))
    }

    /// Returns `true` when `self` compares in guaranteed O(1) time without
    /// scanning variable-length leaf buffers or nested containers.
    #[inline]
    fn is_o1_comparable_scalar(&self) -> bool {
        matches!(
            self,
            Data::Unit
                | Data::Boolean(_)
                | Data::Integer(_)
                | Data::Float(_)
                | Data::Rat(_)
                | Data::Builtin(_)
                | Data::Effect(_)
                | Data::Continuation(_)
                | Data::RestartInvoker(_)
                | Data::Decliner(_)
                | Data::UserData(_)
                | Data::HostFn(_)
        )
    }

    /// Computes a bounded worst-case comparison work estimate (in 32-byte /
    /// structural-node units) for using `self` as a `BTreeMap` / `BTreeSet` key,
    /// guarding against unbudgeted large-leaf scans and quadratic shift-DAG
    /// comparisons inside `Ord for Data`.
    ///
    /// Returns `Ok(0)` in O(1) for small scalars (`Integer`, `Boolean`, inline
    /// `KkStr`, etc.) and `Err(())` immediately if the key's structural cost
    /// exceeds `max_work`.
    #[allow(clippy::result_unit_err)]
    pub fn key_structural_cost_bounded(&self, max_work: usize) -> core::result::Result<usize, ()> {
        if self.is_o1_comparable_scalar() {
            return Ok(0);
        }
        match self {
            Data::String(s) | Data::Keyword(s) | Data::Kind(s) => {
                let w = s.len() / 32;
                return if w > max_work { Err(()) } else { Ok(w) };
            }
            Data::Bytes(b) => {
                let w = b.len() / 32;
                return if w > max_work { Err(()) } else { Ok(w) };
            }
            Data::SecretBytes(b) => {
                let w = b.len() / 32;
                return if w > max_work { Err(()) } else { Ok(w) };
            }
            Data::FloatArray(v) => {
                let w = v.len() / 8;
                return if w > max_work { Err(()) } else { Ok(w) };
            }
            Data::Regex(r) => {
                let w = r.source().len() / 32
                    + r.sym_literal().map_or(0, str::len) / 32
                    + r.params().len();
                return if w > max_work { Err(()) } else { Ok(w) };
            }
            Data::RestartChecker(v) => {
                let w = v.len();
                return if w > max_work { Err(()) } else { Ok(w) };
            }
            _ => {}
        }

        // Walk the DAG structure of `self`. Pure trees (`has_dag_sharing ==
        // false`) pay strictly linear cost `O(nodes + leaves)`. Keys with
        // shared `Arc` DAG back-edges pay `O(compound_nodes * (compound_nodes +
        // leaf_and_edge_work))` (matching worst-case Cartesian `seen_pairs`
        // work in `cmp_bounded_with_work`) and are capped at 256 unique
        // compound nodes so `seen_pairs` (`256^2 = 65_536`) can never overflow
        // into exponential shift-DAG comparisons inside `BTreeMap`/`BTreeSet`.
        const MAX_SHARED_DAG_KEY_NODES: usize = 256;
        let mut seen: BTreeSet<(u8, usize, usize)> = BTreeSet::new();
        let mut stack: Vec<&Data> = vec![self];
        let mut compound_nodes = 0usize;
        let mut leaf_and_edge_work = 0usize;
        let mut has_dag_sharing = false;

        while let Some(node) = stack.pop() {
            // Only deduplicate container variants that `cmp_bounded_with_work`
            // memoizes in `seen_pairs`. Non-memoized leaf types (`String`,
            // `Bytes`, `FloatArray`, `Keyword`, `Kind`, `Regex`,
            // `RestartChecker`) must always accrue `leaf_and_edge_work` on
            // every occurrence because distinct-address equal leaves are never
            // memoized during `Ord::cmp`.
            let compound_id = match node {
                Data::Label(lbl) => Some((1u8, Arc::as_ptr(&lbl.inner) as usize, lbl.0.len())),
                Data::Tuple(t) => Some((2, Arc::as_ptr(&t.0) as usize, t.len())),
                Data::List(ls) => Some((3, ls.as_slice().as_ptr() as usize, ls.len())),
                Data::Record(rec) => Some((4, Arc::as_ptr(rec) as usize, rec.len())),
                Data::Map(m) => Some((5, Arc::as_ptr(&m.0) as usize, m.len())),
                Data::Set(s) => Some((6, Arc::as_ptr(&s.0) as usize, s.len())),
                Data::PartialBuiltin(pb) => Some((7, Arc::as_ptr(&pb.0) as usize, pb.0.args.len())),
                _ => None,
            };
            if let Some(id) = compound_id {
                if !seen.insert(id) {
                    let is_o1_exempt = match node {
                        Data::Label(lbl) => lbl.0.len() < 32 && lbl.1.is_o1_comparable_scalar(),
                        Data::Tuple(t) => t.is_empty(),
                        Data::List(l) => l.is_empty(),
                        Data::Record(r) => r.is_empty(),
                        Data::Map(m) => m.is_empty(),
                        Data::Set(s) => s.is_empty(),
                        Data::PartialBuiltin(pb) => pb.0.args.is_empty(),
                        _ => false,
                    };
                    if !is_o1_exempt {
                        has_dag_sharing = true;
                        if compound_nodes > MAX_SHARED_DAG_KEY_NODES
                            || compound_nodes
                                .saturating_mul(compound_nodes.saturating_add(leaf_and_edge_work))
                                > max_work
                        {
                            return Err(());
                        }
                    }
                    continue;
                }
            }
            match node {
                Data::String(s) | Data::Keyword(s) | Data::Kind(s) => {
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(s.len() / 32);
                }
                Data::Bytes(b) => {
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(b.len() / 32);
                }
                Data::SecretBytes(b) => {
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(b.len() / 32);
                }
                Data::FloatArray(v) => {
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(v.len() / 8);
                }
                Data::Regex(r) => {
                    leaf_and_edge_work = leaf_and_edge_work
                        .saturating_add(r.source().len() / 32)
                        .saturating_add(r.sym_literal().map_or(0, str::len) / 32)
                        .saturating_add(r.params().len());
                }
                Data::Lambda(l) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work = leaf_and_edge_work
                        .saturating_add(l.code.len() / 32)
                        .saturating_add(l.captures.len())
                        .saturating_add(l.constants.len());
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    for c in &l.constants {
                        stack.push(c);
                    }
                }
                Data::RestartChecker(v) => {
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(v.len());
                }
                Data::Label(lbl) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(1 + lbl.0.len() / 32);
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    stack.push(&lbl.1);
                }
                Data::Tuple(t) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(t.len());
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    for x in t.iter() {
                        stack.push(x);
                    }
                }
                Data::List(ls) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(ls.len());
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    for x in ls.iter() {
                        stack.push(x);
                    }
                }
                Data::Record(rec) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(rec.len());
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    for (k, v) in rec.iter() {
                        leaf_and_edge_work = leaf_and_edge_work.saturating_add(k.len() / 32);
                        if leaf_and_edge_work > max_work {
                            return Err(());
                        }
                        stack.push(v);
                    }
                }
                Data::Map(m) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work =
                        leaf_and_edge_work.saturating_add(m.len().saturating_mul(2));
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    for (k, v) in m.iter() {
                        stack.push(k);
                        stack.push(v);
                    }
                }
                Data::Set(s) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(s.len());
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    for x in s.iter() {
                        stack.push(x);
                    }
                }
                Data::PartialBuiltin(pb) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work = leaf_and_edge_work.saturating_add(pb.0.args.len());
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    for x in &pb.0.args {
                        stack.push(x);
                    }
                }
                Data::Closure(c) => {
                    compound_nodes = compound_nodes.saturating_add(1);
                    leaf_and_edge_work = leaf_and_edge_work
                        .saturating_add(c.lambda.code.len() / 32)
                        .saturating_add(c.lambda.captures.len())
                        .saturating_add(c.lambda.constants.len())
                        .saturating_add(c.partial_args.len());
                    if leaf_and_edge_work > max_work {
                        return Err(());
                    }
                    for k in &c.lambda.constants {
                        stack.push(k);
                    }
                    for x in &c.partial_args {
                        stack.push(x);
                    }
                }
                _ => {}
            }
            if has_dag_sharing && compound_nodes > MAX_SHARED_DAG_KEY_NODES {
                return Err(());
            }
            let total = if has_dag_sharing {
                compound_nodes
                    .saturating_mul(compound_nodes.saturating_add(leaf_and_edge_work))
            } else {
                compound_nodes.saturating_add(leaf_and_edge_work)
            };
            if total > max_work {
                return Err(());
            }
        }

        if has_dag_sharing && compound_nodes > MAX_SHARED_DAG_KEY_NODES {
            return Err(());
        }
        let total = if has_dag_sharing {
            compound_nodes
                .saturating_mul(compound_nodes.saturating_add(leaf_and_edge_work))
        } else {
            compound_nodes.saturating_add(leaf_and_edge_work)
        };
        if total > max_work {
            Err(())
        } else {
            Ok(total)
        }
    }

    /// Returns a stable `(kind_tag, ptr_addr, len)` identity strictly for
    /// `Arc`-shared heap container variants so traversals (such as host memory
    /// accounting, `EffectTrace` snapshotting, and structural replay equality)
    /// can deduplicate shared DAG subgraphs without ABA pointer reuse on
    /// uniquely-owned `Box` variants (`Data::Closure`).
    pub fn heap_identity(&self) -> Option<(u8, usize, usize)> {
        match self {
            Data::Label(lbl) => Some((1, Arc::as_ptr(&lbl.inner) as usize, lbl.0.len())),
            Data::Tuple(t) => Some((2, Arc::as_ptr(&t.0) as usize, t.len())),
            Data::List(ls) => Some((3, ls.as_slice().as_ptr() as usize, ls.len())),
            Data::Record(rec) => Some((4, Arc::as_ptr(rec) as usize, rec.len())),
            Data::Map(m) => Some((5, Arc::as_ptr(&m.0) as usize, m.len())),
            Data::Set(s) => Some((6, Arc::as_ptr(&s.0) as usize, s.len())),
            Data::PartialBuiltin(pb) => Some((7, Arc::as_ptr(&pb.0) as usize, pb.0.args.len())),
            Data::String(s) => s.heap_identity().map(|(ptr, len)| (8, ptr, len)),
            Data::Keyword(k) => k.heap_identity().map(|(ptr, len)| (11, ptr, len)),
            Data::Kind(k) => k.heap_identity().map(|(ptr, len)| (12, ptr, len)),
            Data::Bytes(b) => b.heap_identity().map(|(ptr, len)| (9, ptr, len)),
            Data::SecretBytes(s) => {
                let (ptr, len) = s.heap_identity();
                Some((13, ptr, len))
            }
            Data::FloatArray(v) => Some((10, Arc::as_ptr(v) as usize, v.len())),
            Data::HostFn(hf) => Some((14, Arc::as_ptr(&hf.0) as usize, hf.captured_args().len())),
            _ => None,
        }
    }

    /// Like [`Data::heap_identity`], but identifies `KkStr` and `KkBytes` values
    /// by their exact slice `(as_ptr, slice_len)` rather than the parent backing
    /// `Arc` so distinct sub-slices of the same buffer never collide in
    /// structural-equality short-circuits (such as replay divergence checks).
    pub fn value_identity(&self) -> Option<(u8, usize, usize)> {
        match self {
            Data::String(s) => s.slice_identity().map(|(ptr, len)| (8, ptr, len)),
            Data::Bytes(b) => b.slice_identity().map(|(ptr, len)| (9, ptr, len)),
            Data::Keyword(k) => k.slice_identity().map(|(ptr, len)| (11, ptr, len)),
            Data::Kind(k) => k.slice_identity().map(|(ptr, len)| (12, ptr, len)),
            other => other.heap_identity(),
        }
    }
}

/// Canonical total ordering over `f64` where `-0.0 == +0.0`, `NaN == NaN`,
/// and `NaN > +Inf`, matching structural `Data::Ord` / `==` / `std.ord`.
#[inline]
pub fn cmp_f64_canonical(a: f64, b: f64) -> Ordering {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => Ordering::Equal,
        (true, false) => Ordering::Greater,
        (false, true) => Ordering::Less,
        (false, false) => {
            if a == 0.0 && b == 0.0 {
                Ordering::Equal
            } else {
                a.total_cmp(&b)
            }
        }
    }
}

impl PartialEq for Data {
    /// Mathematically consistent structural equality agreeing identically with
    /// [`Ord`] (`a == b` iff `a.cmp(b) == Ordering::Equal`), using iterative
    /// traversal with `Arc::ptr_eq` short-circuiting.
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Data {}

impl Ord for Data {
    /// Deterministic, iterative, `Arc::ptr_eq`-short-circuiting total ordering
    /// across all KikkoScript [`Data`] values.
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_bounded(other, None)
            .expect("unbounded cmp cannot exceed limit")
    }
}

impl PartialOrd for Data {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Display for Data {
    /// Iteratively formats KikkoScript [`Data`] without native stack recursion.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        self.write_iterative(f, None, false, &[])
            .map_err(|_| core::fmt::Error)
    }
}

impl Debug for Data {
    /// Displays KikkoScript Data following Rust conventions with both a depth
    /// cap and a cumulative node budget so shared DAGs cannot trigger OOM.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        fn fmt_depth(
            val: &Data,
            f: &mut Formatter<'_>,
            depth: usize,
            budget: &mut usize,
        ) -> Result {
            if depth > 64 || *budget == 0 {
                return write!(f, "...");
            }
            *budget -= 1;
            match val {
                Data::Float(n) => write!(f, "Float({:?})", n),
                Data::Integer(n) => write!(f, "Integer({:?})", n),
                Data::Rat(r) => write!(f, "Rat({})", r),
                Data::Boolean(b) => write!(f, "Boolean({:?})", b),
                Data::String(s) => write!(f, "String({:?})", s.as_str()),
                Data::Keyword(k) => write!(f, "Keyword(:{})", k.as_str()),
                Data::Bytes(b) => write!(f, "Bytes({:?})", b),
                Data::SecretBytes(_) => write!(f, "SecretBytes(#<secret-bytes>)"),
                Data::FloatArray(vals) => write!(f, "FloatArray({:?})", vals),
                Data::Regex(rx) => write!(f, "Regex({})", rx),
                Data::Lambda(_) => write!(f, "Function(...)"),
                Data::Closure(_c) => write!(f, "Closure(...)"),
                Data::Builtin(b) => write!(f, "Builtin({:?})", b),
                Data::PartialBuiltin(pb) => {
                    write!(f, "PartialBuiltin({:?}, [", pb.0.builtin)?;
                    for (i, item) in pb.0.args.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(item, f, depth + 1, budget)?;
                    }
                    write!(f, "])")
                }
                Data::Effect(eff) => write!(f, "Effect({}, {:?})", eff.0.raw(), eff.1),
                Data::Continuation(_) => write!(f, "Continuation(...)"),
                Data::RestartInvoker(_) => write!(f, "RestartInvoker(...)"),
                Data::RestartChecker(r) => write!(f, "RestartChecker({:?})", r),
                Data::Decliner(_) => write!(f, "Decliner(...)"),
                Data::Kind(n) => write!(f, "Kind({:?})", n.as_str()),
                Data::Label(lbl) => {
                    if let Some(tag) = lbl.opaque() {
                        write!(f, "#<Opaque {}>", tag.type_name)
                    } else {
                        write!(f, "Label({:?}, ", lbl.0)?;
                        fmt_depth(&lbl.1, f, depth + 1, budget)?;
                        write!(f, ")")
                    }
                }
                Data::Unit => write!(f, "Unit"),
                Data::Tuple(t) => {
                    write!(f, "Tuple([")?;
                    for (i, item) in t.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(item, f, depth + 1, budget)?;
                    }
                    write!(f, "])")
                }
                Data::List(items) => {
                    write!(f, "List([")?;
                    for (i, item) in items.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(item, f, depth + 1, budget)?;
                    }
                    write!(f, "])")
                }
                Data::Record(fields) => {
                    if let Some(tag) = fields.opaque() {
                        write!(f, "#<Opaque {}>", tag.type_name)
                    } else {
                        write!(f, "Record({{")?;
                        for (i, (k, v)) in fields.iter().enumerate() {
                            if i > 0 {
                                write!(f, ", ")?;
                            }
                            if *budget == 0 {
                                write!(f, "...")?;
                                break;
                            }
                            write!(f, "{:?}: ", k)?;
                            fmt_depth(v, f, depth + 1, budget)?;
                        }
                        write!(f, "}})")
                    }
                }
                Data::Map(entries) => {
                    write!(f, "Map({{")?;
                    for (i, (k, v)) in entries.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(k, f, depth + 1, budget)?;
                        write!(f, ": ")?;
                        fmt_depth(v, f, depth + 1, budget)?;
                    }
                    write!(f, "}})")
                }
                Data::Set(items) => {
                    write!(f, "Set({{")?;
                    for (i, item) in items.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(item, f, depth + 1, budget)?;
                    }
                    write!(f, "}})")
                }
                Data::UserData(u) => write!(f, "{:?}", u),
                Data::HostFn(hf) => write!(f, "{:?}", hf),
            }
        }
        let mut budget = 4096usize;
        fmt_depth(self, f, 0, &mut budget)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_data_and_small_record_promotion() {
        assert!(core::mem::size_of::<Data>() <= 24);

        let mut rec = RecordData::from_pairs(vec![
            ("b".into(), Data::Integer(2)),
            ("a".into(), Data::Integer(1)),
        ]);
        assert!(rec.is_small());
        assert_eq!(rec.get("a"), Some(&Data::Integer(1)));
        assert_eq!(rec.get("b"), Some(&Data::Integer(2)));

        // Growing past SMALL_RECORD_LIMIT promotes cleanly to Large while
        // preserving exact structural equality and sorted iteration order.
        let mut expected = BTreeMap::new();
        expected.insert("a".into(), Data::Integer(1));
        expected.insert("b".into(), Data::Integer(2));
        for i in 0..16 {
            let k = format!("k{:02}", i);
            rec.insert(k.clone(), Data::Integer(i));
            expected.insert(k, Data::Integer(i));
        }
        assert!(rec.is_large());
        assert_eq!(rec.len(), 18);
        let keys: Vec<String> = rec.keys().map(String::from).collect();
        let expected_keys: Vec<String> = expected.keys().cloned().collect();
        assert_eq!(keys, expected_keys);
        assert_eq!(rec, RecordData::from_btree_map(expected));
    }

    #[test]
    fn iterative_drop_eq_ord_and_dag_short_circuit() {
        // 1. 40-level shared DAG compares in O(1) via Arc::ptr_eq (no 2^40 hang)
        let mut dag = Data::Integer(1);
        for _ in 0..45 {
            dag = Data::tuple(vec![dag.clone(), dag]);
        }
        assert_eq!(dag, dag.clone());
        assert_eq!(dag.cmp(&dag.clone()), Ordering::Equal);
        // Bounded formatter halts cleanly well before 2^45 expansion.
        assert!(dag.format_bounded(1024).is_err());
        let preview = dag.format_preview(128);
        assert!(preview.len() <= 131 && preview.ends_with("..."));

        // 2. 40,000-deep nested Label + List drops & compares without stack overflow.
        let mut deep_a = Data::Integer(7);
        let mut deep_b = Data::Integer(7);
        for _ in 0..20_000 {
            deep_a = Data::label("Wrap", Data::list(vec![deep_a]));
            deep_b = Data::label("Wrap", Data::list(vec![deep_b]));
        }
        assert_eq!(deep_a, deep_b);
        drop(deep_a);
        drop(deep_b);

        // 3. NaN & Closure Eq/Ord mathematical consistency
        let nan_a = Data::Float(f64::NAN);
        let nan_b = Data::Float(f64::NAN);
        assert_eq!(nan_a, nan_b);
        assert_eq!(nan_a.cmp(&nan_b), Ordering::Equal);
    }

    #[test]
    fn kkstr_sso_cow_zero_alloc_slicing_and_retention_guard() {
        assert_eq!(core::mem::size_of::<KkStr>(), 16);
        assert!(core::mem::size_of::<Data>() <= 24);

        // 0..=14 bytes stay inline with zero heap allocation and no heap_identity.
        let mut s = KkStr::from("hello");
        assert!(s.is_inline());
        assert_eq!(s.heap_identity(), None);
        assert_eq!(s.heap_backing_bytes(), 0);
        assert_eq!(s.push_str_heap_delta(9), 0);
        s.push_str("123456789");
        assert_eq!(s.as_str(), "hello123456789");
        assert_eq!(s.len(), KKSTR_INLINE_CAP);
        assert!(s.is_inline());

        // Pushing 1 more byte promotes cleanly to heap Owned and supports Vaporized CoW.
        assert_eq!(s.push_str_heap_delta(1), 15);
        s.push_str("X");
        assert!(!s.is_inline());
        assert_eq!(s.as_str(), "hello123456789X");
        assert_eq!(s.strong_count(), 1);
        assert_eq!(s.push_str_heap_delta(5), 5);
        s.push_str("YYYYY");
        assert_eq!(s.as_str(), "hello123456789XYYYYY");

        // Zero-alloc O(1) slicing and nested slice rebasing.
        let big = KkStr::from("abcdefghijklmnopqrstuvwxyz0123456789");
        let (sl1, alloc1) = big.slice_bytes_with_alloc(2, 30).unwrap();
        assert_eq!(alloc1, 0);
        assert_eq!(sl1.as_str(), "cdefghijklmnopqrstuvwxyz0123");
        assert_eq!(sl1.heap_identity(), big.heap_identity());
        let (sl2, alloc2) = sl1.slice_bytes_with_alloc(3, 25).unwrap();
        assert_eq!(alloc2, 0);
        assert_eq!(sl2.as_str(), "fghijklmnopqrstuvwxyz0");
        assert_eq!(sl2.heap_identity(), big.heap_identity());

        // Distinct slices into the same backing are NOT ptr_eq or equal.
        let sl_a = big.slice_bytes(0, 16).unwrap();
        let sl_b = big.slice_bytes(1, 17).unwrap();
        assert!(!sl_a.ptr_eq(&sl_b));
        assert_ne!(sl_a, sl_b);
        assert_eq!(sl_a.cmp(&sl_b), Ordering::Less);
        assert!(sl_a.ptr_eq(&big.slice_bytes(0, 16).unwrap()));

        // Short slice (<= 14B) from a large string drops the parent Arc via Inline SSO.
        let huge = KkStr::new("a".repeat(128 * 1024));
        assert_eq!(huge.slice_bytes_alloc_cost(100, 110), Some(0));
        let (tiny, tiny_alloc) = huge.slice_bytes_with_alloc(100, 110).unwrap();
        assert_eq!(tiny_alloc, 0);
        assert!(tiny.is_inline());
        assert_eq!(tiny.heap_identity(), None);
        assert_eq!(huge.strong_count(), 1);

        // Medium small slice (<= 256B, <= 1/16 of >= 64 KiB backing) materializes to prevent retention bombs.
        assert_eq!(huge.slice_bytes_alloc_cost(100, 164), Some(64));
        let (small_win, win_alloc) = huge.slice_bytes_with_alloc(100, 164).unwrap();
        assert_eq!(win_alloc, 64);
        assert_eq!(small_win.len(), 64);
        assert_ne!(small_win.heap_identity(), huge.heap_identity());
        assert_eq!(huge.strong_count(), 1);

        // Large slice into >= 64 KiB backing stays zero-copy O(1).
        assert_eq!(huge.slice_bytes_alloc_cost(0, 64 * 1024), Some(0));
        let (half, half_alloc) = huge.slice_bytes_with_alloc(0, 64 * 1024).unwrap();
        assert_eq!(half_alloc, 0);
        assert_eq!(half.heap_identity(), huge.heap_identity());
        assert_eq!(huge.strong_count(), 2);

        // Invalid UTF-8 char boundary returns None.
        let utf8 = KkStr::from("🦀hello_world_0123456789");
        assert!(utf8.slice_bytes_alloc_cost(1, 10).is_none());
        assert!(utf8.slice_bytes(1, 10).is_none());
        assert_eq!(utf8.slice_bytes(0, 4).unwrap().as_str(), "🦀");
        assert!(!utf8.is_flat_ascii());

        // Cached `is_flat_ascii` metadata across Inline, Owned, SliceSmall, `\r\n`, and `push_str`.
        assert!(KkStr::from("hello").is_flat_ascii());
        assert!(KkStr::from("hello_world_0123456789").is_flat_ascii());
        assert!(KkStr::from("line1\nline2\nline3\n").is_flat_ascii());
        assert!(!KkStr::from("a\r\nb").is_flat_ascii());
        assert!(!KkStr::from("0123456789012345\r\n").is_flat_ascii());
        let mut cr = KkStr::from("0123456789012345\r");
        assert!(cr.is_flat_ascii());
        cr.push_str("\n");
        assert!(!cr.is_flat_ascii());
        let mut ascii_grow = KkStr::from("hello");
        ascii_grow.push_str("_world_0123456789");
        assert!(ascii_grow.is_flat_ascii());
        assert!(ascii_grow.slice_bytes(2, 20).unwrap().is_flat_ascii());
        ascii_grow.push_str("🦀");
        assert!(!ascii_grow.is_flat_ascii());
    }

    #[test]
    fn kkbytes_zero_copy_slicing_cow_and_retention_guard() {
        assert_eq!(core::mem::size_of::<KkBytes>(), 16);

        let buf = KkBytes::new((0u8..=63).collect());
        let (sl1, alloc1) = buf.slice_with_alloc(4, 40);
        assert_eq!(alloc1, 0);
        assert_eq!(sl1.as_slice(), &(4u8..40).collect::<Vec<u8>>()[..]);
        assert_eq!(sl1.heap_identity(), buf.heap_identity());
        assert_eq!(buf.strong_count(), 2);

        // Chained slice stays zero-copy and distinguishes value_identity.
        let (sl2, alloc2) = sl1.slice_with_alloc(2, 20);
        assert_eq!(alloc2, 0);
        assert_eq!(sl2.as_slice(), &(6u8..24).collect::<Vec<u8>>()[..]);
        assert_ne!(sl1.slice_identity(), sl2.slice_identity());
        assert!(!sl1.ptr_eq(&sl2));

        // CoW mutation on a slice detaches without mutating parent.
        let mut mutated = sl2.clone();
        mutated.make_mut()[0] = 255;
        assert_eq!(mutated.as_slice()[0], 255);
        assert_eq!(sl2.as_slice()[0], 6);
        assert_eq!(buf.as_slice()[6], 6);

        // Retention guard: <= 1/4 of a >= 4 KiB backing compacts into a fresh owned copy.
        let huge = KkBytes::new(vec![42u8; 16 * 1024]);
        let (tiny, tiny_alloc) = huge.slice_with_alloc(100, 200);
        assert_eq!(tiny_alloc, 100);
        assert_eq!(tiny.len(), 100);
        assert_ne!(tiny.heap_identity(), huge.heap_identity());
        assert_eq!(huge.strong_count(), 1);

        // Large slice (> 1/4 of backing) remains zero-copy.
        let (half, half_alloc) = huge.slice_with_alloc(0, 8 * 1024);
        assert_eq!(half_alloc, 0);
        assert_eq!(half.heap_identity(), huge.heap_identity());
        assert_eq!(huge.strong_count(), 2);
    }

    #[test]
    fn regex_data_cmp_distinguishes_sym_literal_for_constant_pool_dedup() {
        use crate::{
            lambda::Lambda,
            regex::{RegexFlags, RegexProgram},
        };

        let flags = RegexFlags {
            ratchet: true,
            ascii: true,
            ..RegexFlags::default()
        };
        let rx_fn = Data::Regex(Arc::new(
            RegexProgram::compile_with_sym("<sym> >>", flags, Some("fn")).unwrap(),
        ));
        let rx_let = Data::Regex(Arc::new(
            RegexProgram::compile_with_sym("<sym> >>", flags, Some("let")).unwrap(),
        ));
        let rx_fn_dup = Data::Regex(Arc::new(
            RegexProgram::compile_with_sym("<sym> >>", flags, Some("fn")).unwrap(),
        ));
        let rx_none = Data::Regex(Arc::new(
            RegexProgram::compile_with_sym("<sym> >>", flags, None).unwrap(),
        ));

        assert_ne!(rx_fn, rx_let);
        assert_eq!(rx_fn.cmp(&rx_let), Ordering::Less);
        assert_eq!(rx_let.cmp(&rx_fn), Ordering::Greater);
        assert_eq!(rx_fn, rx_fn_dup);
        assert_ne!(rx_none, rx_fn);
        assert_eq!(rx_none.cmp(&rx_fn), Ordering::Less);

        // Lambda::index_data must not collapse distinct :sym<...> variants into the same slot.
        let mut lam = Lambda::empty();
        let i_fn = lam.index_data(rx_fn);
        let i_let = lam.index_data(rx_let);
        let i_fn_dup = lam.index_data(rx_fn_dup);
        assert_ne!(i_fn, i_let);
        assert_eq!(i_fn, i_fn_dup);
    }

    #[test]
    fn key_structural_cost_bounded_charges_lambda_and_closure_constants() {
        use crate::{closure::Closure, lambda::Lambda};

        let mut lam = Lambda::empty();
        lam.code = alloc::vec![0, 0, 0]; // 3-byte code body (code.len()/32 == 0)
        lam.constants.push(Data::string("a".repeat(64 * 1024))); // 64 KiB constant
        let lam_arc = Arc::new(lam);

        let lam_data = Data::Lambda(Arc::clone(&lam_arc));
        let cost = lam_data
            .key_structural_cost_bounded(100_000)
            .expect("within generous budget");
        assert!(
            cost >= 2_000,
            "Lambda key cost must include 64 KiB constant pool, got {}",
            cost
        );
        assert!(
            lam_data.key_structural_cost_bounded(100).is_err(),
            "tiny budget must reject 64 KiB Lambda constant key"
        );

        let clo_data = Data::Closure(Box::new(Closure::wrap(lam_arc)));
        assert!(
            clo_data.key_structural_cost_bounded(100).is_err(),
            "tiny budget must reject 64 KiB Closure constant key"
        );
    }

    #[test]
    fn h3_cmp_bounded_enforces_max_work_and_iterative_traversal_on_lambda_and_closure_constants() {
        use crate::{closure::Closure, lambda::Lambda};

        let mut lam_a = Lambda::empty();
        lam_a.code = alloc::vec![0, 0, 0];
        lam_a.constants.push(Data::string("a".repeat(64 * 1024)));

        let mut lam_b = Lambda::empty();
        lam_b.code = alloc::vec![0, 0, 0];
        lam_b.constants.push(Data::string(alloc::format!("{}b", "a".repeat(64 * 1024 - 1))));

        let da = Data::Lambda(Arc::new(lam_a.clone()));
        let db = Data::Lambda(Arc::new(lam_b.clone()));
        assert!(
            Data::cmp_bounded_with_work(&da, &db, Some(64)).is_err(),
            "Data::Lambda comparison must respect max_work on large constant pools"
        );
        let (ord, work) = Data::cmp_bounded_with_work(&da, &db, Some(10_000))
            .expect("sufficient budget must complete Lambda comparison");
        assert_eq!(ord, Ordering::Less);
        assert!(work >= 2_000, "expected >= 2000 work units, got {}", work);

        let ca = Data::Closure(Box::new(Closure::wrap(Arc::new(lam_a))));
        let cb = Data::Closure(Box::new(Closure::wrap(Arc::new(lam_b))));
        assert!(
            Data::cmp_bounded_with_work(&ca, &cb, Some(64)).is_err(),
            "Data::Closure comparison must respect max_work on lambda constant pools"
        );
        let (c_ord, c_work) = Data::cmp_bounded_with_work(&ca, &cb, Some(10_000))
            .expect("sufficient budget must complete Closure comparison");
        assert_eq!(c_ord, Ordering::Less);
        assert!(c_work >= 2_000, "expected >= 2000 work units, got {}", c_work);

        // Deeply nested Lambda constants (500 levels) must compare iteratively without stack overflow.
        let mut nest_a = Data::Integer(1);
        let mut nest_b = Data::Integer(2);
        for _ in 0..500 {
            let mut la = Lambda::empty();
            la.constants.push(nest_a);
            nest_a = Data::Lambda(Arc::new(la));
            let mut lb = Lambda::empty();
            lb.constants.push(nest_b);
            nest_b = Data::Lambda(Arc::new(lb));
        }
        assert!(
            Data::cmp_bounded_with_work(&nest_a, &nest_b, Some(100)).is_err(),
            "deeply nested Lambda constants must hit max_work"
        );
        let (nest_ord, _) = Data::cmp_bounded_with_work(&nest_a, &nest_b, Some(50_000))
            .expect("deeply nested Lambda constants must compare iteratively");
        assert_eq!(nest_ord, Ordering::Less);
    }

    #[test]
    fn list_slice_dual_ended_layout_compaction_and_cow_invariants() {
        assert_eq!(core::mem::size_of::<ListSlice>(), 16);
        assert!(core::mem::size_of::<Data>() <= 24);

        let orig = ListSlice::new((0..20i64).map(Data::Integer).collect());
        assert_eq!(orig.len(), 20);
        assert!(!orig.is_empty());
        assert!(orig.is_unique_owned());
        assert_eq!(orig.strong_count(), 1);

        // Dual-ended O(1) slice_with_alloc and chained slicing with slice_from.
        let (sl1, copied1, bytes1) = orig.slice_with_alloc(3, 15);
        assert_eq!(copied1, 0);
        assert_eq!(bytes1, 0);
        assert_eq!(sl1.len(), 12);
        assert_eq!(sl1.backing_ptr(), orig.backing_ptr());
        assert_eq!(orig.strong_count(), 2);
        assert!(!orig.is_unique_owned());
        assert!(!sl1.is_unique_owned());
        assert_eq!(
            sl1.iter().cloned().collect::<Vec<_>>(),
            (3..15i64).map(Data::Integer).collect::<Vec<_>>()
        );

        let sl2 = sl1.slice_from(2);
        assert_eq!(sl2.len(), 10);
        assert_eq!(sl2.backing_ptr(), orig.backing_ptr());
        assert_eq!(
            sl2.as_slice(),
            &(5..15i64).map(Data::Integer).collect::<Vec<_>>()[..]
        );

        let (sl3, copied3, bytes3) = sl2.slice_with_alloc(1, 7);
        assert_eq!(copied3, 0);
        assert_eq!(bytes3, 0);
        assert_eq!(sl3.backing_ptr(), orig.backing_ptr());
        assert_eq!(
            sl3.as_slice(),
            &(6..12i64).map(Data::Integer).collect::<Vec<_>>()[..]
        );
        assert!(sl3.ptr_eq(&orig.slice_with_alloc(6, 12).0));
        assert!(!sl3.ptr_eq(&sl2));

        // Clamping: start > end, start > len, end > len.
        let (empty_inv, c_inv, b_inv) = sl3.slice_with_alloc(5, 2);
        assert!(empty_inv.is_empty());
        assert_eq!((c_inv, b_inv), (0, 0));
        let (empty_oob, c_oob, b_oob) = sl3.slice_with_alloc(100, 200);
        assert!(empty_oob.is_empty());
        assert_eq!((c_oob, b_oob), (0, 0));
        let (clamped_end, c_end, b_end) = sl3.slice_with_alloc(2, 999);
        assert_eq!((c_end, b_end), (0, 0));
        assert_eq!(
            clamped_end.as_slice(),
            &(8..12i64).map(Data::Integer).collect::<Vec<_>>()[..]
        );

        // `slice_from(len)` returns empty and releases the parent backing.
        let empty_tail = sl3.slice_from(sl3.len());
        assert!(empty_tail.is_empty());
        assert_ne!(empty_tail.backing_ptr(), orig.backing_ptr());

        // Sliced view MUST report `is_unique_owned() == false` even when `strong_count() == 1`.
        let mut sole_slice = {
            let temp = ListSlice::new((0..10i64).map(Data::Integer).collect());
            temp.slice_with_alloc(2, 7).0
        };
        assert_eq!(sole_slice.strong_count(), 1);
        assert!(!sole_slice.is_unique_owned());
        assert!(sole_slice.as_mut_slice_if_unique().is_none());
        assert!(sole_slice.set_at_if_unique(0, Data::Integer(99)).is_err());

        // `reverse_in_place` and `extend_owned` on a sliced view must NOT corrupt shared backing
        // or expose hidden prefix/suffix elements.
        let parent = ListSlice::new((0..8i64).map(Data::Integer).collect());
        let mut rev_view = parent.slice_with_alloc(1, 5).0;
        rev_view.reverse_in_place();
        assert_eq!(
            rev_view.as_slice(),
            &[
                Data::Integer(4),
                Data::Integer(3),
                Data::Integer(2),
                Data::Integer(1),
            ]
        );
        assert_eq!(
            parent.as_slice(),
            &(0..8i64).map(Data::Integer).collect::<Vec<_>>()[..]
        );

        let mut ext_view = parent.slice_with_alloc(2, 5).0;
        ext_view.extend_owned(ListSlice::new(vec![Data::Integer(99)]));
        assert_eq!(
            ext_view.as_slice(),
            &[
                Data::Integer(2),
                Data::Integer(3),
                Data::Integer(4),
                Data::Integer(99),
            ]
        );
        assert_eq!(
            parent.as_slice(),
            &(0..8i64).map(Data::Integer).collect::<Vec<_>>()[..]
        );

        // Sole-owner `into_vec` on a dual-ended slice trims both prefix and suffix.
        assert_eq!(
            sole_slice.into_vec(),
            (2..7i64).map(Data::Integer).collect::<Vec<_>>()
        );
    }

    #[test]
    fn list_slice_retention_compaction_small_packing_large_fallback_and_iterative_drop() {
        // 1. Retention-bomb compaction boundary: backing >= 128 and new_len * 4 <= backing.len().
        let big = ListSlice::new((0..128i64).map(Data::Integer).collect());
        let (compacted, c_elems, c_bytes) = big.slice_with_alloc(10, 42);
        assert_eq!(compacted.len(), 32);
        assert_eq!(c_elems, 32);
        assert_eq!(c_bytes, 32 * core::mem::size_of::<Data>());
        assert_ne!(compacted.backing_ptr(), big.backing_ptr());
        assert!(compacted.is_unique_owned());
        assert_eq!(big.strong_count(), 1);
        assert_eq!(
            compacted.as_slice(),
            &(10..42i64).map(Data::Integer).collect::<Vec<_>>()[..]
        );

        // Just above 1/4 threshold (33 * 4 = 132 > 128) stays zero-copy O(1).
        let (shared, s_elems, s_bytes) = big.slice_with_alloc(10, 43);
        assert_eq!(shared.len(), 33);
        assert_eq!((s_elems, s_bytes), (0, 0));
        assert_eq!(shared.backing_ptr(), big.backing_ptr());
        assert_eq!(big.strong_count(), 2);

        // Backing below 128 (127 elements) stays zero-copy even for 1-element slice.
        let below = ListSlice::new((0..127i64).map(Data::Integer).collect());
        let (tiny_ok, t_elems, t_bytes) = below.slice_with_alloc(5, 6);
        assert_eq!((t_elems, t_bytes), (0, 0));
        assert_eq!(tiny_ok.backing_ptr(), below.backing_ptr());
        assert_eq!(tiny_ok.as_slice(), &[Data::Integer(5)]);

        // `slice_from` MUST NOT compact even when remaining length <= 1/4 of >= 128 backing.
        let tail_no_compact = big.slice_from(120);
        assert_eq!(tail_no_compact.len(), 8);
        assert_eq!(tail_no_compact.backing_ptr(), big.backing_ptr());
        assert_eq!(tail_no_compact.backing_slice().len(), 128);

        // 2. `SliceSmall` 24-bit `(len_hi, len_lo)` packing/unpacking across 16-bit boundary.
        let wide = ListSlice::new((0..70_000i64).map(Data::Integer).collect());
        let (hi_slice, hi_elems, hi_bytes) = wide.slice_with_alloc(100, 66_000);
        assert_eq!((hi_elems, hi_bytes), (0, 0));
        assert_eq!(hi_slice.len(), 65_900);
        assert_eq!(hi_slice.as_slice()[0], Data::Integer(100));
        assert_eq!(hi_slice.as_slice()[65_899], Data::Integer(65_999));
        assert!(matches!(
            hi_slice.0,
            ListSliceRepr::SliceSmall {
                len_hi: 1,
                len_lo: 364,
                start: 100,
                ..
            }
        ));

        // 3. Direct `SliceLarge` variant semantics (operations, descriptor ref, ptr_eq, CoW).
        let backing = Arc::new((0..16i64).map(Data::Integer).collect::<Vec<_>>());
        let large_a = ListSlice(ListSliceRepr::SliceLarge(Arc::new(LargeListSlice {
            backing: Arc::clone(&backing),
            start: 4,
            len: 8,
        })));
        let large_b = ListSlice(ListSliceRepr::SliceLarge(Arc::new(LargeListSlice {
            backing: Arc::clone(&backing),
            start: 4,
            len: 8,
        })));
        assert_eq!(large_a.len(), 8);
        assert!(!large_a.is_unique_owned());
        assert_eq!(large_a.backing_ptr(), Arc::as_ptr(&backing) as usize);
        assert_eq!(large_a.backing_slice().len(), 16);
        assert_eq!(large_a.strong_count(), 3);
        assert!(large_a.large_descriptor_ref().is_some());
        assert_eq!(
            large_a.large_descriptor_bytes(),
            core::mem::size_of::<LargeListSlice>()
        );
        assert!(large_a.ptr_eq(&large_b));
        assert_eq!(
            large_a.as_slice(),
            &(4..12i64).map(Data::Integer).collect::<Vec<_>>()[..]
        );
        // Full-window slice_with_alloc on SliceLarge reuses descriptor with 0 alloc bytes.
        let (same_large, sl_elems, sl_bytes) = large_a.slice_with_alloc(0, 8);
        assert_eq!((sl_elems, sl_bytes), (0, 0));
        assert_eq!(same_large.large_descriptor_ref().unwrap().1, 2);
        drop(same_large);
        drop(large_b);
        drop(backing);
        assert_eq!(large_a.strong_count(), 1);
        assert!(!large_a.is_unique_owned());
        assert_eq!(
            large_a.into_vec(),
            (4..12i64).map(Data::Integer).collect::<Vec<_>>()
        );

        // 4. Deeply nested `SliceSmall` and `SliceLarge` iterative Drop must not overflow stack.
        let mut deep_small = Data::Integer(1);
        for _ in 0..25_000 {
            let parent = ListSlice::new(vec![Data::Integer(0), deep_small, Data::Integer(2)]);
            deep_small = Data::List(parent.slice_with_alloc(1, 2).0);
        }
        drop(deep_small);

        let mut deep_large = Data::Integer(2);
        for _ in 0..25_000 {
            let backing = Arc::new(vec![Data::Integer(0), deep_large, Data::Integer(2)]);
            deep_large = Data::List(ListSlice(ListSliceRepr::SliceLarge(Arc::new(
                LargeListSlice {
                    backing,
                    start: 1,
                    len: 1,
                },
            ))));
        }
        drop(deep_large);
    }

    #[test]
    fn list_slice_alloc_cost_matches_slice_with_alloc_across_all_branches() {
        let assert_matches = |ls: &ListSlice, start: usize, end: usize| -> ListSlice {
            let pred = ls.slice_alloc_cost(start, end);
            let (sliced, copied, bytes) = ls.slice_with_alloc(start, end);
            assert_eq!(
                pred,
                (copied, bytes),
                "slice_alloc_cost({}, {}) must match slice_with_alloc",
                start,
                end
            );
            sliced
        };

        // 1. Empty branches (empty Owned, inverted bounds, out-of-range bounds).
        let empty = ListSlice::new(Vec::new());
        assert_eq!(empty.slice_alloc_cost(0, 0), (0, 0));
        assert_matches(&empty, 0, 10);

        let small_owned = ListSlice::new((0..16i64).map(Data::Integer).collect());
        assert_eq!(small_owned.slice_alloc_cost(8, 3), (0, 0));
        assert_matches(&small_owned, 8, 3);
        assert_eq!(small_owned.slice_alloc_cost(20, 30), (0, 0));
        assert_matches(&small_owned, 20, 30);

        // 2. Full-window `Owned` (below and above compaction backing threshold).
        assert_eq!(small_owned.slice_alloc_cost(0, 16), (0, 0));
        assert_matches(&small_owned, 0, 16);
        assert_eq!(small_owned.slice_alloc_cost(0, usize::MAX), (0, 0));
        assert_matches(&small_owned, 0, usize::MAX);

        let big_owned = ListSlice::new((0..128i64).map(Data::Integer).collect());
        assert_eq!(big_owned.slice_alloc_cost(0, 128), (0, 0));
        assert_matches(&big_owned, 0, 128);

        // 3. Retention compaction boundary (`<= 1/4` of `>= 128` backing) vs `SliceSmall`.
        assert_eq!(
            big_owned.slice_alloc_cost(10, 42),
            (32, 32 * core::mem::size_of::<Data>())
        );
        let compacted = assert_matches(&big_owned, 10, 42);
        assert!(compacted.is_unique_owned());

        // Above 1/4 threshold (`33 * 4 > 128`) stays zero-copy `SliceSmall`.
        assert_eq!(big_owned.slice_alloc_cost(10, 43), (0, 0));
        let slice_small = assert_matches(&big_owned, 10, 43);
        assert!(matches!(slice_small.0, ListSliceRepr::SliceSmall { .. }));

        // Empty, full-window, sub-window, and compacting slices taken from a `SliceSmall`.
        assert_eq!(slice_small.slice_alloc_cost(5, 5), (0, 0));
        assert_matches(&slice_small, 5, 5);
        assert_eq!(slice_small.slice_alloc_cost(0, 33), (0, 0));
        assert_matches(&slice_small, 0, 33);
        assert_eq!(
            slice_small.slice_alloc_cost(1, 33),
            (32, 32 * core::mem::size_of::<Data>())
        );
        assert_matches(&slice_small, 1, 33);

        let below_threshold = ListSlice::new((0..127i64).map(Data::Integer).collect());
        let chained_base = assert_matches(&below_threshold, 10, 100);
        assert!(matches!(chained_base.0, ListSliceRepr::SliceSmall { .. }));
        assert_eq!(chained_base.slice_alloc_cost(5, 10), (0, 0));
        let chained_sub = assert_matches(&chained_base, 5, 10);
        assert!(matches!(chained_sub.0, ListSliceRepr::SliceSmall { .. }));

        // 4. `SliceLarge` existing-view branches: empty, full-window, sub-window, and compacting.
        let large_backing_big = Arc::new((0..128i64).map(Data::Integer).collect::<Vec<_>>());
        let large_view = ListSlice(ListSliceRepr::SliceLarge(Arc::new(LargeListSlice {
            backing: Arc::clone(&large_backing_big),
            start: 16,
            len: 64,
        })));
        assert_eq!(large_view.slice_alloc_cost(10, 5), (0, 0));
        assert_matches(&large_view, 10, 5);
        assert_eq!(large_view.slice_alloc_cost(0, 64), (0, 0));
        assert_matches(&large_view, 0, 64);
        assert_eq!(large_view.slice_alloc_cost(0, 40), (0, 0));
        assert_matches(&large_view, 0, 40);
        assert_eq!(
            large_view.slice_alloc_cost(4, 36),
            (32, 32 * core::mem::size_of::<Data>())
        );
        assert_matches(&large_view, 4, 36);

        // 5. Newly allocated `SliceLarge` descriptor branch matches `size_of::<LargeListSlice>()`.
        let pred_large = small_owned.slice_alloc_cost_with_limit(1, 10, 4);
        let (new_large, nl_copied, nl_bytes) = small_owned.slice_with_alloc_with_limit(1, 10, 4);
        assert!(matches!(new_large.0, ListSliceRepr::SliceLarge(_)));
        assert_eq!(pred_large, (0, core::mem::size_of::<LargeListSlice>()));
        assert_eq!(pred_large, (nl_copied, nl_bytes));

        // Direct `slice_alloc_cost` also predicts `SliceLarge` when `new_len > LISTSLICE_SMALL_MAX_LEN`.
        let synth_large_len = ListSlice(ListSliceRepr::SliceLarge(Arc::new(LargeListSlice {
            backing: Arc::new((0..16i64).map(Data::Integer).collect()),
            start: 0,
            len: LISTSLICE_SMALL_MAX_LEN + 2,
        })));
        assert_eq!(
            synth_large_len.slice_alloc_cost(1, LISTSLICE_SMALL_MAX_LEN + 2),
            (0, core::mem::size_of::<LargeListSlice>())
        );
    }

    #[test]
    fn list_slice_from_alloc_cost_matches_slice_from_with_alloc_across_all_branches() {
        let assert_matches = |ls: &ListSlice, start: usize| -> ListSlice {
            let pred = ls.slice_from_alloc_cost(start);
            let (sliced, actual) = ls.slice_from_with_alloc(start);
            assert_eq!(
                pred, actual,
                "slice_from_alloc_cost({}) must match slice_from_with_alloc",
                start
            );
            assert_eq!(ls.slice_from(start).as_slice(), sliced.as_slice());
            sliced
        };

        // 1. Owned (empty, start == 0, mid-slice to SliceSmall, start >= len).
        let empty = ListSlice::new(Vec::new());
        assert_eq!(empty.slice_from_alloc_cost(0), 0);
        assert_matches(&empty, 0);
        assert_eq!(empty.slice_from_alloc_cost(3), 0);
        assert_matches(&empty, 3);

        let owned = ListSlice::new((0..16i64).map(Data::Integer).collect());
        assert_eq!(owned.slice_from_alloc_cost(0), 0);
        assert_matches(&owned, 0);
        assert_eq!(owned.slice_from_alloc_cost(4), 0);
        let small = assert_matches(&owned, 4);
        assert!(matches!(small.0, ListSliceRepr::SliceSmall { .. }));
        assert_eq!(owned.slice_from_alloc_cost(16), 0);
        assert_matches(&owned, 16);
        assert_eq!(owned.slice_from_alloc_cost(99), 0);
        assert_matches(&owned, 99);

        // 2. SliceSmall (start == 0, suffix SliceSmall, start >= len).
        assert_eq!(small.slice_from_alloc_cost(0), 0);
        assert_matches(&small, 0);
        assert_eq!(small.slice_from_alloc_cost(3), 0);
        let small_sub = assert_matches(&small, 3);
        assert!(matches!(small_sub.0, ListSliceRepr::SliceSmall { .. }));
        assert_eq!(small.slice_from_alloc_cost(12), 0);
        assert_matches(&small, 12);

        // 3. Existing SliceLarge (start == 0 reuses descriptor; sub-window fitting in SliceSmall charges 0; start >= len charges 0).
        let large_backing = Arc::new((0..32i64).map(Data::Integer).collect::<Vec<_>>());
        let existing_large = ListSlice(ListSliceRepr::SliceLarge(Arc::new(LargeListSlice {
            backing: Arc::clone(&large_backing),
            start: 4,
            len: 16,
        })));
        assert_eq!(existing_large.slice_from_alloc_cost(0), 0);
        let reused_large = assert_matches(&existing_large, 0);
        assert_eq!(reused_large.large_descriptor_ref().unwrap().1, 2);
        drop(reused_large);
        assert_eq!(existing_large.slice_from_alloc_cost(2), 0);
        let narrowed_small = assert_matches(&existing_large, 2);
        assert!(matches!(narrowed_small.0, ListSliceRepr::SliceSmall { .. }));
        assert_eq!(existing_large.slice_from_alloc_cost(16), 0);
        assert_matches(&existing_large, 16);

        // 4. Newly allocated SliceLarge via *_with_limit helper (Owned, SliceSmall, and existing SliceLarge).
        for base in [&owned, &small, &existing_large] {
            let pred = base.slice_from_alloc_cost_with_limit(1, 4);
            let (new_large, actual) = base.slice_from_with_alloc_with_limit(1, 4);
            assert!(matches!(new_large.0, ListSliceRepr::SliceLarge(_)));
            assert_eq!(pred, core::mem::size_of::<LargeListSlice>());
            assert_eq!(pred, actual);
        }

        // Direct `slice_from_alloc_cost` also predicts `SliceLarge` when `new_len > LISTSLICE_SMALL_MAX_LEN`.
        let synth_large_len = ListSlice(ListSliceRepr::SliceLarge(Arc::new(LargeListSlice {
            backing: Arc::new((0..16i64).map(Data::Integer).collect()),
            start: 0,
            len: LISTSLICE_SMALL_MAX_LEN + 2,
        })));
        assert_eq!(
            synth_large_len.slice_from_alloc_cost(1),
            core::mem::size_of::<LargeListSlice>()
        );
    }

    #[test]
    fn wave12c_phase2a_record_from_sorted_small_empty_singletons_and_arc_label_box() {
        // 1. Layout invariants.
        assert!(core::mem::size_of::<LabelBox>() <= core::mem::size_of::<usize>());
        assert!(core::mem::size_of::<Data>() <= 24);

        // 2. `RecordData::from_sorted_small` and `Data::record_from_sorted_small`.
        let small_entries = vec![
            ("a".to_string(), Data::Integer(1)),
            ("b".to_string(), Data::Integer(2)),
            ("c".to_string(), Data::Integer(3)),
            ("d".to_string(), Data::Integer(4)),
            ("e".to_string(), Data::Integer(5)),
        ];
        let small_rec = RecordData::from_sorted_small(small_entries.clone());
        assert!(small_rec.is_small());
        let small_data = Data::record_from_sorted_small(small_entries.clone());
        let expected_small = Data::record(small_entries.into_iter().collect());
        assert_eq!(small_data, expected_small);

        let large_entries: Vec<(String, Data)> = (0..(SMALL_RECORD_LIMIT + 4))
            .map(|i| (format!("f{i:02}"), Data::Integer(i as i64)))
            .collect();
        let large_rec = RecordData::from_sorted_small(large_entries.clone());
        assert!(large_rec.is_large());
        let large_data = Data::record_from_sorted_small(large_entries.clone());
        let expected_large = Data::record(large_entries.into_iter().collect());
        assert_eq!(large_data, expected_large);

        // 3. Canonical empty singletons and CoW safety.
        let mut el1 = Data::empty_list_shared();
        let el2 = Data::empty_list_shared();
        assert_eq!(el1, Data::list(Vec::new()));
        assert_eq!(el1, el2);
        #[cfg(feature = "std")]
        {
            assert_eq!(el1.heap_identity(), el2.heap_identity());
            assert!(el1.heap_identity().is_some());
        }
        if let Data::List(ref mut ls) = el1 {
            ls.extend_owned(ListSlice::new(vec![Data::Integer(7)]));
        }
        assert_eq!(el1, Data::list(vec![Data::Integer(7)]));
        assert_eq!(Data::empty_list_shared(), Data::list(Vec::new()));

        let mut em1 = Data::empty_map_shared();
        let em2 = Data::empty_map_shared();
        assert_eq!(em1, Data::map(BTreeMap::new()));
        assert_eq!(em1, em2);
        #[cfg(feature = "std")]
        {
            assert_eq!(em1.heap_identity(), em2.heap_identity());
            assert!(em1.heap_identity().is_some());
        }
        if let Data::Map(ref mut m) = em1 {
            m.make_mut().insert(Data::Integer(1), Data::Boolean(true));
        }
        assert_eq!(Data::empty_map_shared(), Data::map(BTreeMap::new()));

        let n1 = LabelBox::none_shared();
        let n2 = LabelBox::none_shared();
        assert_eq!(n1, n2);
        assert_eq!(n1, LabelBox::new("None".to_string(), Data::Unit));
        assert_eq!(Data::none_shared(), Data::label("None", Data::Unit));
        #[cfg(feature = "std")]
        assert!(LabelBox::ptr_eq(&n1, &n2));
        let mut n3 = n1.clone();
        *n3.payload_mut() = Data::Integer(99);
        assert_eq!(n3.1, Data::Integer(99));
        assert_eq!(LabelBox::none_shared().1, Data::Unit);
        #[cfg(feature = "std")]
        assert!(!LabelBox::ptr_eq(&n1, &n3));

        // 4. `LabelBox` Arc O(1) sharing, ordering, `into_parts`, and `heap_identity`.
        let lb_a = LabelBox::new("Some".to_string(), Data::Integer(10));
        assert_eq!(lb_a.strong_count(), 1);
        let lb_b = lb_a.clone();
        assert!(LabelBox::ptr_eq(&lb_a, &lb_b));
        assert_eq!(lb_a.strong_count(), 2);
        assert_eq!(lb_a, lb_b);
        assert_eq!(lb_a.cmp(&lb_b), core::cmp::Ordering::Equal);

        let lb_c = LabelBox::new("Some".to_string(), Data::Integer(20));
        let lb_d = LabelBox::new("Zebra".to_string(), Data::Integer(1));
        assert!(lb_a < lb_c);
        assert!(lb_c < lb_d);

        let d_a = Data::Label(lb_a.clone());
        let d_b = Data::Label(lb_b.clone());
        assert_eq!(d_a.heap_identity(), d_b.heap_identity());
        assert!(d_a.heap_identity().is_some());

        let (tag_shared, payload_shared) = lb_b.into_parts();
        assert_eq!(tag_shared, "Some");
        assert_eq!(payload_shared, Data::Integer(10));
        drop(d_a);
        drop(d_b);
        assert_eq!(lb_a.strong_count(), 1);
        let (tag_uniq, payload_uniq) = lb_a.into_parts();
        assert_eq!(tag_uniq, "Some");
        assert_eq!(payload_uniq, Data::Integer(10));

        // 5. Repeated childless singletons do not trip `key_structural_cost_bounded`'s
        //    shared-DAG limit, while a genuine compound `Label` diamond DAG does.
        let mut flat_singletons = Vec::with_capacity(900);
        for _ in 0..300 {
            flat_singletons.push(Data::none_shared());
            flat_singletons.push(Data::empty_list_shared());
            flat_singletons.push(Data::empty_map_shared());
        }
        let flat_key = Data::list(flat_singletons);
        assert!(flat_key.key_structural_cost_bounded(100_000).is_ok());

        let mut diamond = Data::label("Leaf", Data::Integer(1));
        for _ in 0..150 {
            diamond = Data::label(
                "Node",
                Data::Tuple(SharedTuple(Arc::new(vec![diamond.clone(), diamond]))),
            );
        }
        assert!(diamond.key_structural_cost_bounded(100_000).is_err());

        // 6. Deep nested `Data::Label` drops iteratively without overflowing the Rust stack.
        let mut deep = Data::Unit;
        for _ in 0..30_000 {
            deep = Data::label("L", deep);
        }
        drop(deep);
    }

    #[test]
    fn wave12c_stage2a_key_structural_cost_and_empty_record_shared() {
        // 1. Canonical `Data::empty_record_shared()` singleton and CoW safety.
        let mut er1 = Data::empty_record_shared();
        let er2 = Data::empty_record_shared();
        assert_eq!(er1, Data::record(BTreeMap::new()));
        assert_eq!(er1, er2);
        assert!(matches!(er1, Data::Record(ref r) if r.is_small() && r.is_empty()));
        #[cfg(feature = "std")]
        {
            assert_eq!(er1.heap_identity(), er2.heap_identity());
            assert!(er1.heap_identity().is_some());
        }
        if let Data::Record(ref mut rec) = er1 {
            Arc::make_mut(rec).insert(String::from("k"), Data::Integer(42));
        }
        assert_eq!(
            er1,
            Data::record_from_sorted_small(vec![(String::from("k"), Data::Integer(42))])
        );
        assert_eq!(Data::empty_record_shared(), Data::record(BTreeMap::new()));

        // 2. Canonical `Data::none_shared()` and `Data::empty_record_shared()`
        //    repeated 1,000 times pass `key_structural_cost_bounded` cleanly.
        let none_1000 = Data::list((0..1_000).map(|_| Data::none_shared()).collect());
        let none_cost = none_1000
            .key_structural_cost_bounded(100_000)
            .expect("1,000 repeated canonical None singletons must pass");
        assert!(none_cost < 5_000);

        let rec_1000 = Data::list((0..1_000).map(|_| Data::empty_record_shared()).collect());
        let rec_cost = rec_1000
            .key_structural_cost_bounded(100_000)
            .expect("1,000 repeated canonical empty record singletons must pass");
        assert!(rec_cost < 5_000);

        // 3. Cartesian shift-DAG of `Label("X", 10KB_str)` trips the structural
        //    cost bound both below and above MAX_SHARED_DAG_KEY_NODES.
        let ten_kb = "a".repeat(10 * 1024);
        let shift_labels_small: Vec<Data> = (0..64)
            .map(|_| Data::label("X", Data::string(ten_kb.clone())))
            .collect();
        let mut shift_dag_small = Vec::with_capacity(shift_labels_small.len() * 2);
        shift_dag_small.extend(shift_labels_small.iter().cloned());
        shift_dag_small.extend(shift_labels_small.iter().cloned());
        assert!(
            Data::list(shift_dag_small)
                .key_structural_cost_bounded(100_000)
                .is_err(),
            "Cartesian shift-DAG of Label(\"X\", 10KB_str) must trip structural cost bound"
        );

        let shift_labels_large: Vec<Data> = (0..260)
            .map(|_| Data::label("X", Data::string(ten_kb.clone())))
            .collect();
        let mut shift_dag_large = Vec::with_capacity(shift_labels_large.len() * 2);
        shift_dag_large.extend(shift_labels_large.iter().cloned());
        shift_dag_large.extend(shift_labels_large.iter().cloned());
        assert!(
            Data::list(shift_dag_large)
                .key_structural_cost_bounded(10_000_000)
                .is_err(),
            "Shared DAG of >256 Label(\"X\", 10KB_str) must trip MAX_SHARED_DAG_KEY_NODES"
        );

        // Large label tag (`len >= 32`) with scalar `Unit` payload is also never exempt.
        let large_tag = "T".repeat(64);
        let tag_labels: Vec<Data> = (0..260)
            .map(|_| Data::label(large_tag.clone(), Data::Unit))
            .collect();
        let mut tag_dag = Vec::with_capacity(tag_labels.len() * 2);
        tag_dag.extend(tag_labels.iter().cloned());
        tag_dag.extend(tag_labels.iter().cloned());
        assert!(
            Data::list(tag_dag)
                .key_structural_cost_bounded(10_000_000)
                .is_err(),
            "Shared DAG of >256 large-tag Labels must not be exempt"
        );

        // Non-O(1) leaf payloads inside `Label` are never exempt from shared-DAG tracking.
        let big_bytes_labels: Vec<Data> = (0..64)
            .map(|_| Data::label("B", Data::bytes(vec![0x42u8; 10 * 1024])))
            .collect();
        let mut bytes_dag = Vec::with_capacity(big_bytes_labels.len() * 2);
        bytes_dag.extend(big_bytes_labels.iter().cloned());
        bytes_dag.extend(big_bytes_labels.iter().cloned());
        assert!(
            Data::list(bytes_dag)
                .key_structural_cost_bounded(100_000)
                .is_err(),
            "Shared DAG of Label(\"B\", 10KB_bytes) must trip structural cost bound"
        );

        let rx_prog = Arc::new(
            crate::regex::RegexProgram::compile("a+", crate::regex::RegexFlags::default())
                .expect("valid regex"),
        );
        let rx_labels: Vec<Data> = (0..260)
            .map(|_| Data::label("R", Data::Regex(Arc::clone(&rx_prog))))
            .collect();
        let mut rx_dag = Vec::with_capacity(rx_labels.len() * 2);
        rx_dag.extend(rx_labels.iter().cloned());
        rx_dag.extend(rx_labels.iter().cloned());
        assert!(
            Data::list(rx_dag)
                .key_structural_cost_bounded(10_000_000)
                .is_err(),
            "Shared DAG of Label(\"R\", Regex) must not be exempt"
        );

        let rc_arc: Arc<[String]> = Arc::from(vec![String::from("r")]);
        let rc_labels: Vec<Data> = (0..260)
            .map(|_| Data::label("C", Data::RestartChecker(Arc::clone(&rc_arc))))
            .collect();
        let mut rc_dag = Vec::with_capacity(rc_labels.len() * 2);
        rc_dag.extend(rc_labels.iter().cloned());
        rc_dag.extend(rc_labels.iter().cloned());
        assert!(
            Data::list(rc_dag)
                .key_structural_cost_bounded(10_000_000)
                .is_err(),
            "Shared DAG of Label(\"C\", RestartChecker) must not be exempt"
        );

        // 4. Repeated non-memoized 1 MiB leaf values cloned inside a list must
        //    accrue full `leaf_and_edge_work` on every occurrence.
        let one_mib_str = Data::string("x".repeat(1024 * 1024));
        let repeated_str_list = Data::list(vec![one_mib_str; 8]);
        assert!(
            repeated_str_list
                .key_structural_cost_bounded(100_000)
                .is_err(),
            "Repeated 1 MiB String clones in a list must trip structural cost bound"
        );

        let one_mib_bytes = Data::bytes(vec![7u8; 1024 * 1024]);
        let repeated_bytes_list = Data::list(vec![one_mib_bytes; 8]);
        assert!(
            repeated_bytes_list
                .key_structural_cost_bounded(100_000)
                .is_err(),
            "Repeated 1 MiB Bytes clones in a list must trip structural cost bound"
        );

        let large_f64 = Data::float_array(vec![1.0f64; 256 * 1024]);
        let repeated_f64_list = Data::list(vec![large_f64; 8]);
        assert!(
            repeated_f64_list
                .key_structural_cost_bounded(100_000)
                .is_err(),
            "Repeated large FloatArray clones in a list must trip structural cost bound"
        );

        let one_mib_kw = Data::keyword("k".repeat(1024 * 1024));
        let repeated_kw_list = Data::list(vec![one_mib_kw; 8]);
        assert!(
            repeated_kw_list
                .key_structural_cost_bounded(100_000)
                .is_err(),
            "Repeated 1 MiB Keyword clones in a list must trip structural cost bound"
        );

        let one_mib_kind = Data::kind("K".repeat(1024 * 1024));
        let repeated_kind_list = Data::list(vec![one_mib_kind; 8]);
        assert!(
            repeated_kind_list
                .key_structural_cost_bounded(100_000)
                .is_err(),
            "Repeated 1 MiB Kind clones in a list must trip structural cost bound"
        );
    }

    #[test]
    fn format_inspect_preview_escapes_control_chars_in_regex_and_keyword() {
        let kw = Data::keyword("alpha\x1b[31m\u{9b}\n\r\t\0beta");
        let kw_inspect = kw.format_inspect_preview(256);
        assert_eq!(kw_inspect, ":alpha\\u{1b}[31m\\u{9b}\\n\\r\\t\\0beta");
        assert!(
            !kw_inspect.chars().any(char::is_control),
            "inspect preview of Keyword must not contain raw control characters"
        );
        // Plain Display preserves raw keyword output unchanged.
        assert_eq!(format!("{}", kw), ":alpha\x1b[31m\u{9b}\n\r\t\0beta");

        let rx_prog = Arc::new(
            crate::regex::RegexProgram::compile(
                "'a\x1b[31m\u{9b}b'",
                crate::regex::RegexFlags::default(),
            )
            .expect("valid regex with quoted control chars"),
        );
        let rx = Data::Regex(rx_prog);
        let rx_inspect = rx.format_inspect_preview(256);
        assert_eq!(rx_inspect, "/'a\\u{1b}[31m\\u{9b}b'/");
        assert!(
            !rx_inspect.chars().any(char::is_control),
            "inspect preview of Regex must not contain raw control characters"
        );
        // Plain Display preserves raw regex output unchanged.
        assert_eq!(format!("{}", rx), "/'a\x1b[31m\u{9b}b'/");

        // Non-control Keyword and Regex values keep exact formatting.
        assert_eq!(Data::keyword("plain").format_inspect_preview(64), ":plain");
        let plain_rx = Data::Regex(Arc::new(
            crate::regex::RegexProgram::compile("a+", crate::regex::RegexFlags::default())
                .expect("valid regex"),
        ));
        assert_eq!(plain_rx.format_inspect_preview(64), "/a+/");
    }

    #[test]
    fn wave13a_secret_bytes_and_opaque_tag_invariants() {
        // Size invariants remain strictly respected.
        assert!(core::mem::size_of::<Data>() <= 24);
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(core::mem::size_of::<LabelBox>(), 8);
            assert_eq!(core::mem::size_of::<SecretBytes>(), 8);
        }

        // SecretBytes formatting never leaks bytes or length.
        let s1 = SecretBytes::new(b"top-secret-token".to_vec());
        let mut with_slack = Vec::with_capacity(128);
        with_slack.extend_from_slice(b"top-secret-token");
        let s2 = SecretBytes::new(with_slack);
        let s3 = SecretBytes::from_slice(b"top-secret-tokeo");
        let s_short = SecretBytes::from_slice(b"top");

        assert_eq!(s1.len(), 16);
        assert_eq!(s1.as_bytes(), b"top-secret-token");
        assert!(s1.ct_eq(&s2));
        assert!(!s1.ct_eq(&s3));
        assert!(!s1.ct_eq(&s_short));
        assert_eq!(s1, s2);
        assert_ne!(s1, s3);
        assert_eq!(s1.cmp(&s2), Ordering::Equal);
        assert_eq!(s1.cmp(&s3), Ordering::Less);
        assert_eq!(s3.cmp(&s1), Ordering::Greater);
        assert_eq!(s_short.cmp(&s1), Ordering::Less);

        // Exhaustive check of ct_cmp against shortlex oracle on small byte vectors.
        let samples: &[&[u8]] = &[
            b"",
            b"\x00",
            b"\x01",
            b"\x7f",
            b"\x80",
            b"\xff",
            b"\x00\x00",
            b"\x00\xff",
            b"\x7f\x80",
            b"\x80\x00",
            b"\xff\x00",
            b"\xff\xff",
            b"abc",
            b"abd",
            b"bbc",
        ];
        for &a in samples {
            for &b in samples {
                let sa = SecretBytes::from_slice(a);
                let sb = SecretBytes::from_slice(b);
                let expected = a.len().cmp(&b.len()).then_with(|| a.cmp(b));
                assert_eq!(sa.ct_cmp(&sb), expected, "ct_cmp mismatch for {:?} vs {:?}", a, b);
                assert_eq!(sa.ct_eq(&sb), a == b);
            }
        }

        // Display, Debug, inspect, preview, and nested formatting always emit "#<secret-bytes>".
        let d_sec = Data::SecretBytes(s1.clone());
        assert_eq!(d_sec.kind_name(), "Secret-Bytes");
        assert_eq!(format!("{}", s1), "#<secret-bytes>");
        assert_eq!(format!("{:?}", s1), "#<secret-bytes>");
        assert_eq!(format!("{}", d_sec), "#<secret-bytes>");
        assert_eq!(format!("{:?}", d_sec), "SecretBytes(#<secret-bytes>)");
        assert_eq!(d_sec.format_inspect_bounded(64).unwrap(), "#<secret-bytes>");
        assert_eq!(d_sec.format_preview(64), "#<secret-bytes>");
        assert_eq!(
            Data::list(vec![d_sec.clone()]).format_inspect_bounded(64).unwrap(),
            "[#<secret-bytes>]"
        );

        // OpaqueTag sealing for Record and Label (including Record Small->Large promotion).
        let tag_rec = OpaqueTag::new("Token", 42);
        let mut op_rec = RecordData::from_pairs(vec![("secret".into(), Data::string("hunter2"))])
            .with_opaque(tag_rec.clone());
        assert_eq!(op_rec.opaque(), Some(&tag_rec));
        for i in 0..20 {
            op_rec.insert(format!("k{:02}", i), Data::Integer(i));
        }
        assert!(op_rec.is_large());
        assert_eq!(op_rec.opaque(), Some(&tag_rec));

        let sealed_rec = Data::Record(Arc::new(
            RecordData::from_pairs(vec![("secret".into(), Data::string("hunter2"))])
                .with_opaque(OpaqueTag::new("Token", 42)),
        ));
        assert_eq!(sealed_rec.format_inspect_bounded(256).unwrap(), "#<Opaque Token>");
        assert_eq!(sealed_rec.format_inspect_preview(256), "#<Opaque Token>");
        assert_eq!(sealed_rec.format_preview(256), "#<Opaque Token>");
        assert_eq!(format!("{}", sealed_rec), "#<Opaque Token>");
        assert_eq!(
            sealed_rec.format_inspect_bounded_in_scopes(256, &[99]).unwrap(),
            "#<Opaque Token>"
        );
        assert_eq!(
            sealed_rec.format_inspect_bounded_in_scopes(256, &[42]).unwrap(),
            "{ secret = \"hunter2\" }"
        );

        let sealed_lbl = Data::label_opaque(
            "Wrap",
            Data::string("hidden"),
            OpaqueTag::new("SecretBox", 77),
        );
        assert_eq!(sealed_lbl.format_inspect_bounded(256).unwrap(), "#<Opaque SecretBox>");
        assert_eq!(sealed_lbl.format_preview(256), "#<Opaque SecretBox>");
        assert_eq!(
            sealed_lbl.format_inspect_bounded_in_scopes(256, &[77]).unwrap(),
            "Wrap \"hidden\""
        );
        // Nested container still seals foreign opaque values and reveals active-scope ones.
        let nested = Data::list(vec![sealed_rec.clone(), sealed_lbl.clone()]);
        assert_eq!(
            nested.format_inspect_bounded_in_scopes(256, &[42]).unwrap(),
            "[{ secret = \"hunter2\" }, #<Opaque SecretBox>]"
        );
        assert_eq!(
            nested.format_inspect_bounded_in_scopes(256, &[42, 77]).unwrap(),
            "[{ secret = \"hunter2\" }, Wrap \"hidden\"]"
        );
    }

    #[test]
    fn opaque_debug_seals_record_label_and_data_without_leaking_internals() {
        let rec = RecordData::from_pairs(vec![("pin".into(), Data::string("super-secret-pin"))])
            .with_opaque(OpaqueTag::new("Vault", 101));
        assert_eq!(format!("{:?}", rec), "#<Opaque Vault>");
        assert!(!format!("{:?}", rec).contains("super-secret-pin"));

        let lbl = LabelBox::new_opaque(
            "Wrap".into(),
            Data::string("hidden-payload"),
            OpaqueTag::new("SecretBox", 202),
        );
        assert_eq!(format!("{:?}", lbl), "#<Opaque SecretBox>");
        assert!(!format!("{:?}", lbl).contains("hidden-payload"));

        let d_rec = Data::Record(Arc::new(rec));
        let d_lbl = Data::Label(lbl);
        assert_eq!(format!("{:?}", d_rec), "#<Opaque Vault>");
        assert_eq!(format!("{:?}", d_lbl), "#<Opaque SecretBox>");

        let nested = Data::tuple(vec![d_rec, d_lbl]);
        let dbg = format!("{:?}", nested);
        assert_eq!(dbg, "Tuple([#<Opaque Vault>, #<Opaque SecretBox>])");
        assert!(!dbg.contains("super-secret-pin"));
        assert!(!dbg.contains("hidden-payload"));

        // SecretBytes::new with excess spare capacity retains exact bytes cleanly.
        let mut with_slack = Vec::with_capacity(128);
        with_slack.extend_from_slice(b"exact-secret");
        let sec = SecretBytes::new(with_slack);
        assert_eq!(sec.as_bytes(), b"exact-secret");
    }

    #[test]
    fn host_fn_handle_backing_ptr_strong_count_and_with_captured_args_invariants() {
        let unary = HostFnHandle::new("id", Ok);
        let unary_ptr = unary.backing_ptr();
        assert_eq!(unary.strong_count(), 1);
        let unary_clone = unary.clone();
        assert_eq!(unary_clone.backing_ptr(), unary_ptr);
        assert_eq!(unary.strong_count(), 2);
        drop(unary_clone);
        assert_eq!(unary.strong_count(), 1);

        assert!(unary.with_captured_args(Vec::new()).is_some());
        assert!(unary.with_captured_args(vec![Data::Integer(1)]).is_none());

        let curried = HostFnHandle::new_curried("sum3", 3, true, |args| {
            let mut acc = 0i64;
            for d in args {
                if let Data::Integer(n) = d {
                    acc += n;
                }
            }
            Ok(Data::Integer(acc))
        });
        assert!(curried.with_captured_args(Vec::new()).is_some());
        assert!(curried.with_captured_args(vec![Data::Integer(1)]).is_none());
        assert!(curried
            .with_captured_args(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)])
            .is_none());

        let Data::HostFn(partial1) = curried.invoke(Data::Integer(10)).expect("partial apply")
        else {
            panic!("expected partially applied HostFn");
        };
        assert_eq!(partial1.captured_args(), &[Data::Integer(10)]);
        assert_eq!(partial1.remaining_arity(), 2);
        assert_eq!(partial1.strong_count(), 1);
        assert_ne!(partial1.backing_ptr(), curried.backing_ptr());

        assert!(partial1.with_captured_args(Vec::new()).is_none());
        assert!(partial1
            .with_captured_args(vec![Data::Integer(1), Data::Integer(2)])
            .is_none());
        assert!(partial1
            .with_captured_args(vec![Data::Integer(1), Data::Integer(2), Data::Integer(3)])
            .is_none());

        let replaced = partial1
            .with_captured_args(vec![Data::Integer(20)])
            .expect("matching captured arg count must succeed");
        assert_eq!(replaced.captured_args(), &[Data::Integer(20)]);
        assert_eq!(replaced.remaining_arity(), 2);
        assert_eq!(
            replaced
                .invoke_many(vec![Data::Integer(3), Data::Integer(4)])
                .expect("saturated call"),
            Data::Integer(27)
        );
    }
}
