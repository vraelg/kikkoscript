#![deny(warnings)]
#![forbid(unsafe_code)]

// Shadow std/core prelude items to prove derived code uses strictly absolute
// `::core::...` paths and `Span::mixed_site()` hygiene.
#[allow(dead_code)]
type Option = ();
#[allow(dead_code)]
struct Some;
#[allow(dead_code)]
enum None {}

use kikkoscript_common::{Data, EffectType, Inject, Ty};
use kikkoscript_derive::{Effect, Inject};

#[derive(Inject, Debug, PartialEq)]
#[inject(crate = ::kikkoscript_common)]
struct CollidingFieldNames {
    param: i64,
    map: String,
    fields: bool,
    inner: i64,
    raw: String,
    r#type: String,
    #[inject(rename = "custom-key")]
    renamed_field: i64,
}

#[derive(Inject, Debug, PartialEq)]
#[inject(crate = "::kikkoscript_common")]
struct EmptyNamed {}

#[derive(Inject, Debug, PartialEq)]
#[inject(crate = ::kikkoscript_common)]
struct EmptyTuple();

#[derive(Inject, Debug, PartialEq)]
#[inject(crate = ::kikkoscript_common)]
struct UnitStruct;

#[derive(Inject, Debug, PartialEq)]
#[inject(crate = ::kikkoscript_common)]
enum NeverEnum {}

/// Marker type that intentionally does NOT implement `Inject`.
#[derive(Debug, PartialEq)]
struct NonInjectMarker;

#[derive(Inject, Debug, PartialEq)]
#[inject(crate = ::kikkoscript_common)]
struct Tagged<T> {
    id: i64,
    _marker: core::marker::PhantomData<T>,
}

#[derive(Inject, Debug, PartialEq)]
#[inject(crate = ::kikkoscript_common)]
struct WithDefault<T = i64>(T);

#[derive(Effect, Debug, PartialEq)]
#[inject(crate = ::kikkoscript_common)]
#[effect(name = "Custom-Op")]
enum RichAction<T>
where
    T: Clone,
{
    UnitVar,
    EmptyTupleVar(),
    #[inject(name = "Not-Found")]
    NotFound(String),
    Pair(i64, T),
    Named {
        r#match: String,
        #[inject(rename = "retry-limit")]
        max_retries: i64,
    },
    EmptyNamed {},
}

#[test]
fn shadowed_prelude_and_colliding_field_names_round_trip() {
    let val = CollidingFieldNames {
        param: 1,
        map: "m".into(),
        fields: true,
        inner: 2,
        raw: "r".into(),
        r#type: "svc".into(),
        renamed_field: 99,
    };
    let data = Inject::serialize(val);
    if let Data::Record(ref rec) = data {
        assert_eq!(rec.get("type"), core::option::Option::Some(&Data::string("svc")));
        assert_eq!(rec.get("custom-key"), core::option::Option::Some(&Data::Integer(99)));
    } else {
        panic!("expected Data::Record");
    }
    let back: CollidingFieldNames = Inject::deserialize(data).expect("deserialize record");
    assert_eq!(back.r#type, "svc");
    assert_eq!(back.renamed_field, 99);
}

#[test]
fn empty_structs_unit_and_never_enum_work_without_warnings() {
    assert_eq!(
        EmptyNamed::deserialize(EmptyNamed::serialize(EmptyNamed {})),
        core::option::Option::Some(EmptyNamed {})
    );
    assert_eq!(
        EmptyTuple::deserialize(EmptyTuple::serialize(EmptyTuple())),
        core::option::Option::Some(EmptyTuple())
    );
    assert_eq!(
        UnitStruct::deserialize(UnitStruct::serialize(UnitStruct)),
        core::option::Option::Some(UnitStruct)
    );
    assert_eq!(
        NeverEnum::deserialize(Data::Unit),
        core::option::Option::None
    );
    assert!(matches!(NeverEnum::ty(), Ty::Variant(_)));
}

#[test]
fn phantom_data_generic_works_for_non_inject_type_param() {
    let tagged: Tagged<NonInjectMarker> = Tagged {
        id: 42,
        _marker: core::marker::PhantomData,
    };
    let data = Inject::serialize(tagged);
    let back: Tagged<NonInjectMarker> = Inject::deserialize(data).expect("roundtrip PhantomData");
    assert_eq!(back.id, 42);

    let def = WithDefault(7i64);
    let back_def: WithDefault = Inject::deserialize(Inject::serialize(def)).expect("defaulted");
    assert_eq!(back_def, WithDefault(7));
}

#[test]
fn effect_derive_enum_tags_renames_and_where_clauses() {
    assert_eq!(<RichAction<i64> as EffectType>::NAME, "Custom-Op");

    let cases = [
        RichAction::UnitVar,
        RichAction::EmptyTupleVar(),
        RichAction::NotFound("missing".into()),
        RichAction::Pair(3, 4i64),
        RichAction::Named {
            r#match: "ok".into(),
            max_retries: 5,
        },
        RichAction::EmptyNamed {},
    ];
    for c in cases {
        let data = Inject::serialize(c);
        let back: RichAction<i64> = Inject::deserialize(data).expect("roundtrip RichAction");
        let re = Inject::serialize(back);
        assert!(<RichAction<i64> as Inject>::deserialize(re).is_some());
    }

    // Verify automatic Title-Kebab deserialization of `Unit-Var` alongside `UnitVar`.
    let from_kebab: RichAction<i64> =
        Inject::deserialize(Data::label("Unit-Var", Data::Unit)).expect("kebab tag");
    assert_eq!(from_kebab, RichAction::UnitVar);
}

#[derive(Debug, PartialEq, Inject)]
#[inject(crate = "::kikkoscript_common")]
struct WithFnBound<F, T>
where
    F: Fn(i64) -> i64,
{
    val: T,
    _fn_marker: core::marker::PhantomData<F>,
}

#[test]
fn generics_and_where_clause_ignore_fn_return_arrows() {
    let item: WithFnBound<fn(i64) -> i64, i64> = WithFnBound {
        val: 99,
        _fn_marker: core::marker::PhantomData,
    };
    let back: WithFnBound<fn(i64) -> i64, i64> =
        Inject::deserialize(Inject::serialize(item)).expect("roundtrip WithFnBound");
    assert_eq!(back.val, 99);
}

#[derive(Debug, Clone, PartialEq, Inject)]
#[inject(crate = ::kikkoscript_common, nominal = "Vault-Error")]
enum NominalVaultError {
    #[inject(name = "Not-Found")]
    NotFound { key: String },
    #[inject(name = "Rate-Limited")]
    RateLimited(i64),
}

#[derive(Debug, PartialEq, Inject)]
#[inject(crate = ::kikkoscript_common, nominal = "Api-Box")]
struct NominalBox<T> {
    items: alloc::vec::Vec<T>,
}

extern crate alloc;

#[test]
fn nominal_attribute_emits_ty_named_for_non_generic_and_generic_types() {
    assert_eq!(
        NominalVaultError::ty(),
        Ty::Named(String::from("Vault-Error"), alloc::vec::Vec::new())
    );
    assert_eq!(
        NominalBox::<i64>::ty(),
        Ty::Named(String::from("Api-Box"), alloc::vec![Ty::Int])
    );

    let err = NominalVaultError::NotFound {
        key: String::from("db-pass"),
    };
    let back: NominalVaultError =
        Inject::deserialize(Inject::serialize(err.clone())).expect("roundtrip NominalVaultError");
    assert_eq!(back, err);
}
