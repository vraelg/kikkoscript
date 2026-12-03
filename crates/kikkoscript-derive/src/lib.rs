#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use quote::{quote, quote_spanned};
use syn::{parse_macro_input, spanned::Spanned, DeriveInput, Ident, Index, Lit, Meta, NestedMeta};

/// A derive macro that generates implementations of `Inject` and `EffectType`,
/// allowing a Rust struct to cross the KikkoScript algebraic-effect FFI
/// boundary cleanly.
///
/// - Use `#[effect(name = "Read-Env")]` to bind a Rust `PascalCase` struct to a
///   KikkoScript `Title-Kebab` effect name (`effect Read-Env`).
/// - Structs with named fields serialize as kebab-cased KikkoScript open
///   records (`{ max-retries: 3 }`) and deserialize from either open records
///   (looking up `field-name` with fallback to `field_name`) or positional
///   tuples.
#[proc_macro_derive(Effect, attributes(effect))]
pub fn derive_effect(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let type_name = input.ident;

    let effect_name = match parse_effect_name(&input.attrs) {
        Ok(Some(custom)) => quote! { #custom },
        Ok(None) => quote! { stringify!(#type_name) },
        Err(err) => return err.to_compile_error().into(),
    };

    let (from, into) = match input.data {
        syn::Data::Struct(ref data) => match data.fields {
            syn::Fields::Named(ref fields) => derive_struct_named(&type_name, fields),
            syn::Fields::Unnamed(ref fields) => derive_struct_unnamed(&type_name, fields),
            syn::Fields::Unit => {
                let from = quote! {
                    if let kikkoscript_common::Data::Unit = param {
                        Some(#type_name)
                    } else {
                        None
                    }
                };
                let into = quote! { kikkoscript_common::Data::Unit };
                (from, into)
            }
        },
        syn::Data::Enum(ref _data) => todo!(),
        syn::Data::Union(ref _data) => {
            unimplemented!("Unions are not supported")
        }
    };

    let expanded = quote! {
        impl kikkoscript_common::Inject for #type_name {
            fn serialize(param: Self) -> kikkoscript_common::Data { #into }
            fn deserialize(param: kikkoscript_common::Data) -> Option<Self> { #from }
        }

        impl kikkoscript_common::EffectType for #type_name {
            const NAME: &'static str = #effect_name;
        }
    };

    TokenStream::from(expanded)
}

fn parse_effect_name(attrs: &[syn::Attribute]) -> syn::Result<Option<String>> {
    for attr in attrs {
        if !attr.path.is_ident("effect") {
            continue;
        }
        let meta = attr.parse_meta()?;
        if let Meta::List(list) = meta {
            for nested in list.nested {
                if let NestedMeta::Meta(Meta::NameValue(nv)) = nested {
                    if nv.path.is_ident("name") {
                        if let Lit::Str(lit) = nv.lit {
                            return Ok(Some(lit.value()));
                        } else {
                            return Err(syn::Error::new(
                                nv.lit.span(),
                                "Expected string literal for `#[effect(name = \"...\")]`",
                            ));
                        }
                    }
                }
            }
        }
        return Err(syn::Error::new(
            attr.span(),
            "Expected `#[effect(name = \"Effect-Name\")]`",
        ));
    }
    Ok(None)
}

fn derive_struct_named(
    type_name: &Ident,
    fields: &syn::FieldsNamed,
) -> (proc_macro2::TokenStream, proc_macro2::TokenStream) {
    let num_fields = fields.named.len();
    let from_tuple = fields.named.iter().rev().map(|f| {
        let name = &f.ident;
        quote_spanned! { f.span() =>
            #name: kikkoscript_common::Inject::deserialize(param.pop()?)?
        }
    });
    let from_record = fields.named.iter().map(|f| {
        let name = f.ident.as_ref().expect("named field");
        let raw_key = name.to_string();
        let kebab_key = raw_key.replace('_', "-");
        quote_spanned! { f.span() =>
            #name: {
                let raw = map
                    .get(#kebab_key)
                    .or_else(|| map.get(#raw_key))?
                    .clone();
                kikkoscript_common::Inject::deserialize(raw)?
            }
        }
    });
    let into_record = fields.named.iter().map(|f| {
        let name = f.ident.as_ref().expect("named field");
        let kebab_key = name.to_string().replace('_', "-");
        quote_spanned! { f.span() =>
            fields.insert(
                ::std::string::String::from(#kebab_key),
                kikkoscript_common::Inject::serialize(param.#name),
            );
        }
    });

    let from = quote! {
        match param {
            kikkoscript_common::Data::Record(map) => {
                Some(#type_name { #(#from_record,)* })
            }
            kikkoscript_common::Data::Tuple(mut param) => {
                if param.len() != #num_fields { return None; }
                Some(#type_name { #(#from_tuple,)* })
            }
            _ => None,
        }
    };
    let into = quote! {
        {
            let mut fields = ::std::collections::BTreeMap::new();
            #(#into_record)*
            kikkoscript_common::Data::record(fields)
        }
    };

    (from, into)
}

fn derive_struct_unnamed(
    type_name: &Ident,
    fields: &syn::FieldsUnnamed,
) -> (proc_macro2::TokenStream, proc_macro2::TokenStream) {
    let num_fields = fields.unnamed.len();
    if num_fields == 1 {
        let from = quote! {
            kikkoscript_common::Inject::deserialize(param).map(#type_name)
        };
        let into = quote! {
            kikkoscript_common::Inject::serialize(param.0)
        };
        return (from, into);
    }

    let from = fields.unnamed.iter().rev().map(|f| {
        quote_spanned! { f.span() =>
            kikkoscript_common::Inject::deserialize(param.pop()?)?
        }
    });
    let into = fields.unnamed.iter().enumerate().map(|(index, f)| {
        let index = Index::from(index);
        quote_spanned! { f.span() =>
            kikkoscript_common::Inject::serialize(param.#index)
        }
    });

    let from = quote! {
        if let kikkoscript_common::Data::Tuple(mut param) = param {
            if param.len() != #num_fields { return None; }
            Some(#type_name (#(#from,)*))
        } else {
            None
        }
    };
    let into = quote! {
        kikkoscript_common::Data::Tuple(vec![#(#into,)*])
    };

    (from, into)
}
