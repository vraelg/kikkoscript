use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    string::String,
    sync::Arc,
    vec,
    vec::Vec,
};

use crate::{
    data::{Bytes, Data, FloatArray, HostFnHandle, SecretBytes, UserDataHandle},
    rat::Rat,
    ty::{EffectRow, RowVarId, Ty, TyVarId},
};

/// Maximum nested recursion depth permitted while deserializing arbitrary
/// KikkoScript [`Data`] across the Rust [`Inject`] boundary. Prevents hostile
/// deeply nested values from exhausting the native Rust call stack.
pub const MAX_INJECT_DEPTH: usize = 128;

/// Indicates that a Rust data structure can be serialized to KikkoScript data,
/// and that KikkoScript data can be deserialized into that datastructure.
/// The conversion should be round-trip such that `T ==
/// deserialize(serialize(T))`.
pub trait Inject
where
    Self: Sized,
{
    /// An infallible conversion from self to `Data`.
    fn serialize(item: Self) -> Data;
    /// A potentially fallible conversion (due to malformed `Data`) that creates
    /// `Self` by deserializing some `Data`.
    fn deserialize(data: Data) -> Option<Self>;
    /// Depth-bounded deserialization hook preventing native stack overflow on
    /// adversarially nested [`Data`] graphs. Container and derived `Inject`
    /// implementations decrement `depth` on every recursive step and return
    /// `None` once `depth == 0`.
    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        Self::deserialize(data)
    }
    /// Static KikkoScript [`Ty`] corresponding to this Rust type.
    ///
    /// Type variables (`Ty::Var(_)`) and row variables (`RowVarId(_)`) inside
    /// the returned `Ty` are treated as fresh polymorphic placeholders when
    /// registered as host globals via `Host::with_fn` / `Host::with_value` /
    /// `HostModule`.
    fn ty() -> Ty {
        Ty::Var(TyVarId(0))
    }
}

macro_rules! impl_inject {
    ($type:ty where $data:ident => $from:expr, $item:ident => $into:expr, ty => $ty:expr,) => {
        impl Inject for $type {
            fn serialize($item: Self) -> Data {
                $into
            }
            fn deserialize($data: Data) -> Option<Self> {
                $from
            }
            fn ty() -> Ty {
                $ty
            }
        }
    };
}

// Data type

impl_inject! {
    Data where
    from => Some(from),
    into => into,
    ty => Ty::Var(TyVarId(0)),
}

impl_inject! {
    UserDataHandle where
    from => match from {
        Data::UserData(u) => Some(u),
        _ => None,
    },
    into => Data::UserData(into),
    ty => Ty::Named(String::from("UserData"), Vec::new()),
}

impl_inject! {
    HostFnHandle where
    from => match from {
        Data::HostFn(h) => Some(h),
        _ => None,
    },
    into => Data::HostFn(into),
    ty => Ty::Function {
        arg: Box::new(Ty::Var(TyVarId(0))),
        ret: Box::new(Ty::Var(TyVarId(0))),
        effect: EffectRow::Var(RowVarId(0)),
    },
}

// Unit type

impl_inject! {
    () where
    from => match from {
        Data::Unit => Some(()),
        _ => None,
    },
    _into => Data::Unit,
    ty => Ty::Unit,
}

// Floats

impl_inject! {
    f64 where
    from => match from {
        Data::Float(f) => Some(f),
        _ => None,
    },
    into => Data::Float(into),
    ty => Ty::Float,
}

// Integers

impl_inject! {
    i64 where
    from => match from {
        Data::Integer(i) => Some(i),
        _ => None,
    },
    into => Data::Integer(into),
    ty => Ty::Int,
}

// Booleans

impl_inject! {
    bool where
    from => match from {
        Data::Boolean(b) => Some(b),
        _ => None,
    },
    into => Data::Boolean(into),
    ty => Ty::Bool,
}

// Strings

impl_inject! {
    String where
    from => match from {
        Data::String(s) => Some(s.into_string()),
        _ => None,
    },
    into => Data::String(into.into()),
    ty => Ty::String,
}

// Lists (`Vec<T>`)

impl<T: Inject> Inject for Vec<T> {
    fn serialize(items: Self) -> Data {
        Data::list(items.into_iter().map(T::serialize).collect())
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::List(items) => items
                .into_vec()
                .into_iter()
                .map(|x| T::deserialize_bounded(x, depth - 1))
                .collect(),
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::List(Box::new(T::ty()))
    }
}

// String-keyed Maps & Open Records (`BTreeMap<String, T>`)

impl<T: Inject> Inject for BTreeMap<String, T> {
    fn serialize(fields: Self) -> Data {
        let map = fields
            .into_iter()
            .map(|(k, v)| (Data::string(k), T::serialize(v)))
            .collect();
        Data::map(map)
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::Record(fields) => {
                let raw = match Arc::try_unwrap(fields) {
                    Ok(rec) => rec.into_btree_map(),
                    Err(shared) => shared.to_btree_map(),
                };
                let mut out = BTreeMap::new();
                for (k, v) in raw {
                    out.insert(k, T::deserialize_bounded(v, depth - 1)?);
                }
                Some(out)
            }
            Data::Map(entries) => {
                let raw = entries.into_btree_map();
                let mut out = BTreeMap::new();
                for (k, v) in raw {
                    let key = String::deserialize_bounded(k, depth - 1)?;
                    out.insert(key, T::deserialize_bounded(v, depth - 1)?);
                }
                Some(out)
            }
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Map(Box::new(Ty::String), Box::new(T::ty()))
    }
}

// Ordered Sets (`BTreeSet<T>`)

impl<T: Inject + Ord> Inject for BTreeSet<T> {
    fn serialize(items: Self) -> Data {
        let set = items.into_iter().map(T::serialize).collect();
        Data::set(set)
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::Set(items) => {
                let raw = items.into_btree_set();
                let mut out = BTreeSet::new();
                for item in raw {
                    out.insert(T::deserialize_bounded(item, depth - 1)?);
                }
                Some(out)
            }
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Set(Box::new(T::ty()))
    }
}

// Option (`Some v` / `None`)

impl<T: Inject> Inject for Option<T> {
    fn serialize(item: Self) -> Data {
        match item {
            Some(v) => Data::label("Some", T::serialize(v)),
            None => Data::label("None", Data::Unit),
        }
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                if tag == "Some" {
                    T::deserialize_bounded(inner, depth - 1).map(Some)
                } else if tag == "None" && inner == Data::Unit {
                    Some(None)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Named(String::from("Option"), alloc::vec![T::ty()])
    }
}

// Result (`Ok v` / `Err e`)

impl<T: Inject, E: Inject> Inject for Result<T, E> {
    fn serialize(item: Self) -> Data {
        match item {
            Ok(v) => Data::label("Ok", T::serialize(v)),
            Err(e) => Data::label("Err", E::serialize(e)),
        }
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                if tag == "Ok" {
                    T::deserialize_bounded(inner, depth - 1).map(Ok)
                } else if tag == "Err" {
                    E::deserialize_bounded(inner, depth - 1).map(Err)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Named(String::from("Result"), alloc::vec![T::ty(), E::ty()])
    }
}

// Exact Rational (`Rat`), Immutable Bytes (`Bytes`), and Dense `FloatArray`

impl Inject for Rat {
    fn serialize(item: Self) -> Data {
        Data::rat(item)
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::Rat(r) => Some(*r),
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Rat
    }
}

impl Inject for Bytes {
    fn serialize(item: Self) -> Data {
        Data::bytes(item.0)
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::Bytes(buf) => Some(Bytes(buf.into_vec())),
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Bytes
    }
}

impl Inject for SecretBytes {
    fn serialize(item: Self) -> Data {
        Data::SecretBytes(item)
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::SecretBytes(secret) => Some(secret),
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Named(String::from("Secret-Bytes"), Vec::new())
    }
}

impl Inject for FloatArray {
    fn serialize(item: Self) -> Data {
        Data::float_array(item.0)
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::FloatArray(vals) => Some(FloatArray(match Arc::try_unwrap(vals) {
                Ok(v) => v,
                Err(shared) => (*shared).clone(),
            })),
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::FloatArray
    }
}

// Tuples `(A,)`, `(A, B)`, `(A, B, C)`, and `(A, B, C, D)`

impl<A: Inject> Inject for (A,) {
    fn serialize((a,): Self) -> Data {
        Data::tuple(vec![A::serialize(a)])
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::Tuple(items) if items.len() == 1 => {
                let mut v = items.into_vec();
                let a = A::deserialize_bounded(v.pop()?, depth - 1)?;
                Some((a,))
            }
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Tuple(vec![A::ty()])
    }
}

impl<A: Inject, B: Inject> Inject for (A, B) {
    fn serialize((a, b): Self) -> Data {
        Data::tuple(vec![A::serialize(a), B::serialize(b)])
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::Tuple(items) if items.len() == 2 => {
                let mut v = items.into_vec();
                let b = B::deserialize_bounded(v.pop()?, depth - 1)?;
                let a = A::deserialize_bounded(v.pop()?, depth - 1)?;
                Some((a, b))
            }
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Tuple(vec![A::ty(), B::ty()])
    }
}

impl<A: Inject, B: Inject, C: Inject> Inject for (A, B, C) {
    fn serialize((a, b, c): Self) -> Data {
        Data::tuple(vec![A::serialize(a), B::serialize(b), C::serialize(c)])
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::Tuple(items) if items.len() == 3 => {
                let mut v = items.into_vec();
                let c = C::deserialize_bounded(v.pop()?, depth - 1)?;
                let b = B::deserialize_bounded(v.pop()?, depth - 1)?;
                let a = A::deserialize_bounded(v.pop()?, depth - 1)?;
                Some((a, b, c))
            }
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Tuple(vec![A::ty(), B::ty(), C::ty()])
    }
}

impl<A: Inject, B: Inject, C: Inject, D: Inject> Inject for (A, B, C, D) {
    fn serialize((a, b, c, d): Self) -> Data {
        Data::tuple(vec![
            A::serialize(a),
            B::serialize(b),
            C::serialize(c),
            D::serialize(d),
        ])
    }

    fn deserialize(data: Data) -> Option<Self> {
        Self::deserialize_bounded(data, MAX_INJECT_DEPTH)
    }

    fn deserialize_bounded(data: Data, depth: usize) -> Option<Self> {
        if depth == 0 {
            return None;
        }
        match data {
            Data::Tuple(items) if items.len() == 4 => {
                let mut v = items.into_vec();
                let d = D::deserialize_bounded(v.pop()?, depth - 1)?;
                let c = C::deserialize_bounded(v.pop()?, depth - 1)?;
                let b = B::deserialize_bounded(v.pop()?, depth - 1)?;
                let a = A::deserialize_bounded(v.pop()?, depth - 1)?;
                Some((a, b, c, d))
            }
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Tuple(vec![A::ty(), B::ty(), C::ty(), D::ty()])
    }
}

impl<T: ?Sized> Inject for core::marker::PhantomData<T> {
    fn serialize(_: Self) -> Data {
        Data::Unit
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::Unit => Some(core::marker::PhantomData),
            _ => None,
        }
    }

    fn ty() -> Ty {
        Ty::Unit
    }
}

/// Return value accepted by native Rust callbacks registered via
/// `Host::with_fn` and `HostModule::with_fn`.
///
/// Implemented for `Result<R, String>` (the sole `Result` implementation,
/// preserving zero-annotation type inference for fallible closures like
/// `|x: i64| Ok(x + 1)`), all built-in [`Inject`] types, and user types
/// deriving `#[derive(Inject)]`.
pub trait HostReturn {
    /// KikkoScript-serializable output type returned on success.
    type Output: Inject;

    /// Converts this return value into `Result<Self::Output, String>`.
    fn into_host_result(self) -> core::result::Result<Self::Output, String>;
}

impl<R: Inject> HostReturn for core::result::Result<R, String> {
    type Output = R;

    #[inline]
    fn into_host_result(self) -> core::result::Result<R, String> {
        self
    }
}

macro_rules! impl_infallible_host_return {
    ($($ty:ty),* $(,)?) => {
        $(
            impl HostReturn for $ty {
                type Output = Self;

                #[inline]
                fn into_host_result(self) -> core::result::Result<Self, String> {
                    Ok(self)
                }
            }
        )*
    };
}

impl_infallible_host_return!(
    (),
    bool,
    i64,
    f64,
    String,
    Rat,
    Bytes,
    SecretBytes,
    FloatArray,
    Data,
    UserDataHandle,
    HostFnHandle,
);

impl<T: Inject> HostReturn for Vec<T> {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

impl<T: Inject> HostReturn for Option<T> {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

impl<T: Inject> HostReturn for BTreeMap<String, T> {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

impl<T: Inject + Ord> HostReturn for BTreeSet<T> {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

impl<A: Inject> HostReturn for (A,) {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

impl<A: Inject, B: Inject> HostReturn for (A, B) {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

impl<A: Inject, B: Inject, C: Inject> HostReturn for (A, B, C) {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

impl<A: Inject, B: Inject, C: Inject, D: Inject> HostReturn for (A, B, C, D) {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

impl<T: ?Sized> HostReturn for core::marker::PhantomData<T> {
    type Output = Self;

    #[inline]
    fn into_host_result(self) -> core::result::Result<Self, String> {
        Ok(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    #[test]
    fn inject_round_trips_collections_options_results_and_tuples() {
        assert_eq!(<()>::deserialize(Data::Integer(1)), None);
        assert_eq!(<()>::deserialize(<()>::serialize(())), Some(()));

        let nums = vec![1_i64, 2, 3];
        assert_eq!(Vec::<i64>::deserialize(Vec::serialize(nums.clone())), Some(nums));

        let mut map = BTreeMap::new();
        map.insert("host-name".to_string(), "kikko".to_string());
        map.insert("env".to_string(), "nixos".to_string());
        assert_eq!(
            BTreeMap::<String, String>::deserialize(BTreeMap::serialize(map.clone())),
            Some(map)
        );

        let some_val: Option<i64> = Some(42);
        let none_val: Option<i64> = None;
        assert_eq!(Option::<i64>::deserialize(Option::serialize(some_val)), Some(Some(42)));
        assert_eq!(Option::<i64>::deserialize(Option::serialize(none_val)), Some(None));

        let ok_val: Result<i64, String> = Ok(7);
        let err_val: Result<i64, String> = Err("oops".into());
        assert_eq!(
            Result::<i64, String>::deserialize(Result::serialize(ok_val)),
            Some(Ok(7))
        );
        assert_eq!(
            Result::<i64, String>::deserialize(Result::serialize(err_val)),
            Some(Err("oops".into()))
        );

        let pair = (String::from("k"), 9_i64);
        assert_eq!(
            <(String, i64)>::deserialize(<(String, i64)>::serialize(pair.clone())),
            Some(pair)
        );

        let single = (42_i64,);
        let single_data = <(i64,)>::serialize(single);
        assert_eq!(single_data.to_string(), "(42,)");
        assert_eq!(<(i64,)>::deserialize(single_data), Some((42,)));
        assert_eq!(<(i64,)>::deserialize(Data::Integer(42)), None);
        assert_eq!(<(i64,)>::deserialize(<(i64, i64)>::serialize((1, 2))), None);
        assert_eq!(<(i64,)>::ty(), Ty::Tuple(vec![Ty::Int]));
        assert_eq!(<(i64,)>::ty().to_string(), "(Int,)");
        assert_eq!(single.into_host_result(), Ok((42,)));
    }
}
