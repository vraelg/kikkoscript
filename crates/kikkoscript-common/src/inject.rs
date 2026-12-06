use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    sync::Arc,
    vec,
    vec::Vec,
};

use crate::{
    data::{Bytes, Data, FloatArray, HostFnHandle, UserDataHandle},
    rat::Rat,
};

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
}

macro_rules! impl_inject {
    ($type:ty where $data:ident => $from:expr, $item:ident => $into:expr,) => {
        // With the above two implemented,
        // we can implement inject automatically.
        impl Inject for $type {
            fn serialize($item: Self) -> Data {
                $into
            }
            fn deserialize($data: Data) -> Option<Self> {
                $from
            }
        }
    };
}

// Data type

impl_inject! {
    Data where
    from => Some(from),
    into => into,
}

impl_inject! {
    UserDataHandle where
    from => match from {
        Data::UserData(u) => Some(u),
        _ => None,
    },
    into => Data::UserData(into),
}

impl_inject! {
    HostFnHandle where
    from => match from {
        Data::HostFn(h) => Some(h),
        _ => None,
    },
    into => Data::HostFn(into),
}

// Unit type

impl_inject! {
    () where
    from => match from {
        Data::Unit => Some(()),
        _ => None,
    },
    _into => Data::Unit,
}

// Floats

impl_inject! {
    f64 where
    from => match from {
        Data::Float(f) => Some(f),
        _ => None,
    },
    into => Data::Float(into),
}

// Integers

impl_inject! {
    i64 where
    from => match from {
        Data::Integer(i) => Some(i),
        _ => None,
    },
    into => Data::Integer(into),
}

// Booleans

impl_inject! {
    bool where
    from => match from {
        Data::Boolean(b) => Some(b),
        _ => None,
    },
    into => Data::Boolean(into),
}

// Strings

impl_inject! {
    String where
    from => match from {
        Data::String(s) => Some(s.into_string()),
        _ => None,
    },
    into => Data::String(into.into()),
}

// Lists (`Vec<T>`)

impl<T: Inject> Inject for Vec<T> {
    fn serialize(items: Self) -> Data {
        Data::list(items.into_iter().map(T::serialize).collect())
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::List(items) => items.into_vec().into_iter().map(T::deserialize).collect(),
            _ => None,
        }
    }
}

// Open Records & String-keyed Maps (`BTreeMap<String, T>`)

impl<T: Inject> Inject for BTreeMap<String, T> {
    fn serialize(fields: Self) -> Data {
        let map = fields
            .into_iter()
            .map(|(k, v)| (k, T::serialize(v)))
            .collect();
        Data::record(map)
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::Record(fields) => {
                let raw = match Arc::try_unwrap(fields) {
                    Ok(rec) => rec.into_btree_map(),
                    Err(shared) => shared.to_btree_map(),
                };
                let mut out = BTreeMap::new();
                for (k, v) in raw {
                    out.insert(k, T::deserialize(v)?);
                }
                Some(out)
            }
            Data::Map(entries) => {
                let raw = entries.into_btree_map();
                let mut out = BTreeMap::new();
                for (k, v) in raw {
                    let key = String::deserialize(k)?;
                    out.insert(key, T::deserialize(v)?);
                }
                Some(out)
            }
            _ => None,
        }
    }
}

// Ordered Sets (`BTreeSet<T>`)

impl<T: Inject + Ord> Inject for BTreeSet<T> {
    fn serialize(items: Self) -> Data {
        let set = items.into_iter().map(T::serialize).collect();
        Data::set(set)
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::Set(items) => {
                let raw = items.into_btree_set();
                let mut out = BTreeSet::new();
                for item in raw {
                    out.insert(T::deserialize(item)?);
                }
                Some(out)
            }
            _ => None,
        }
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
        match data {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                if tag == "Some" {
                    T::deserialize(inner).map(Some)
                } else if tag == "None" && inner == Data::Unit {
                    Some(None)
                } else {
                    None
                }
            }
            _ => None,
        }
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
        match data {
            Data::Label(lbl) => {
                let (tag, inner) = lbl.into_parts();
                if tag == "Ok" {
                    T::deserialize(inner).map(Ok)
                } else if tag == "Err" {
                    E::deserialize(inner).map(Err)
                } else {
                    None
                }
            }
            _ => None,
        }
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
}

impl Inject for Bytes {
    fn serialize(item: Self) -> Data {
        Data::bytes(item.0)
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::Bytes(buf) => Some(Bytes(match Arc::try_unwrap(buf) {
                Ok(v) => v,
                Err(shared) => (*shared).clone(),
            })),
            _ => None,
        }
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
}

// Tuples `(A, B)` and `(A, B, C)`

impl<A: Inject, B: Inject> Inject for (A, B) {
    fn serialize((a, b): Self) -> Data {
        Data::tuple(vec![A::serialize(a), B::serialize(b)])
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::Tuple(items) if items.len() == 2 => {
                let mut v = items.into_vec();
                let b = B::deserialize(v.pop()?)?;
                let a = A::deserialize(v.pop()?)?;
                Some((a, b))
            }
            _ => None,
        }
    }
}

impl<A: Inject, B: Inject, C: Inject> Inject for (A, B, C) {
    fn serialize((a, b, c): Self) -> Data {
        Data::tuple(vec![A::serialize(a), B::serialize(b), C::serialize(c)])
    }

    fn deserialize(data: Data) -> Option<Self> {
        match data {
            Data::Tuple(items) if items.len() == 3 => {
                let mut v = items.into_vec();
                let c = C::deserialize(v.pop()?)?;
                let b = B::deserialize(v.pop()?)?;
                let a = A::deserialize(v.pop()?)?;
                Some((a, b, c))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
    }
}
