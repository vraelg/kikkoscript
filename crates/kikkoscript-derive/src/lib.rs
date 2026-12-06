#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use quote::{quote, quote_spanned};
use syn::{parse_macro_input, spanned::Spanned, DataEnum, DeriveInput, Ident, Index, Lit, Meta, NestedMeta};

/// Derives [`kikkoscript_common::Inject`] for plain Rust structs and enums so
/// values cross the KikkoScript FFI boundary cleanly without manual boilerplate:
///
/// - Named structs serialize as kebab-cased open records (`{ max-retries: 3 }`)
///   and deserialize from either open records (`kebab-case` or `snake_case`) or
///   positional tuples.
/// - Single-field tuple structs (newtypes) serialize transparently as their
///   inner value; multi-field tuple structs serialize as `Data::Tuple`.
/// - Unit structs serialize as `Data::Unit`.
/// - Enums serialize each variant as a nominal `Data::Label`:
///   - Unit variants (`Red`) -> `Red` (`Data::label("Red", Data::Unit)`)
///   - Newtype variants (`Circle(r)`) -> `Circle r`
///   - Multi-field tuple variants (`Point(x, y)`) -> `Point (x, y)`
///   - Named-field variants (`Rect { width, height }`) -> `Rect { width: w, height: h }`
#[proc_macro_derive(Inject)]
pub fn derive_inject(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let type_name = &input.ident;
    let (from, into) = match derive_inject_bodies(type_name, &input.data) {
        Ok(pair) => pair,
        Err(err) => return err.to_compile_error().into(),
    };

    let expanded = quote! {
        impl kikkoscript_common::Inject for #type_name {
            fn serialize(param: Self) -> kikkoscript_common::Data { #into }
            fn deserialize(param: kikkoscript_common::Data) -> Option<Self> { #from }
        }
    };
    TokenStream::from(expanded)
}

/// A derive macro that generates implementations of `Inject` and `EffectType`,
/// allowing a Rust struct or enum to cross the KikkoScript algebraic-effect FFI
/// boundary cleanly.
///
/// - Use `#[effect(name = "Read-Env")]` to bind a Rust `PascalCase` type to a
///   KikkoScript `Title-Kebab` effect name (`effect Read-Env`).
/// - Structs with named fields serialize as kebab-cased KikkoScript open
///   records (`{ max-retries: 3 }`) and deserialize from either open records
///   (looking up `field-name` with fallback to `field_name`) or positional
///   tuples.
#[proc_macro_derive(Effect, attributes(effect))]
pub fn derive_effect(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let type_name = &input.ident;

    let effect_name = match parse_effect_name(&input.attrs) {
        Ok(Some(custom)) => quote! { #custom },
        Ok(None) => quote! { stringify!(#type_name) },
        Err(err) => return err.to_compile_error().into(),
    };

    let (from, into) = match derive_inject_bodies(type_name, &input.data) {
        Ok(pair) => pair,
        Err(err) => return err.to_compile_error().into(),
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

fn derive_inject_bodies(
    type_name: &Ident,
    data: &syn::Data,
) -> syn::Result<(proc_macro2::TokenStream, proc_macro2::TokenStream)> {
    match data {
        syn::Data::Struct(ref data) => Ok(match data.fields {
            syn::Fields::Named(ref fields) => derive_struct_named(type_name, fields),
            syn::Fields::Unnamed(ref fields) => derive_struct_unnamed(type_name, fields),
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
        }),
        syn::Data::Enum(ref data) => Ok(derive_enum(type_name, data)),
        syn::Data::Union(ref data) => Err(syn::Error::new(
            data.union_token.span(),
            "`#[derive(Inject)]` / `#[derive(Effect)]` do not support Rust `union` types",
        )),
    }
}

fn derive_enum(
    type_name: &Ident,
    data: &DataEnum,
) -> (proc_macro2::TokenStream, proc_macro2::TokenStream) {
    let mut from_arms = Vec::with_capacity(data.variants.len());
    let mut into_arms = Vec::with_capacity(data.variants.len());

    for variant in &data.variants {
        let v_ident = &variant.ident;
        let v_name = v_ident.to_string();

        match &variant.fields {
            syn::Fields::Unit => {
                into_arms.push(quote_spanned! { variant.span() =>
                    #type_name::#v_ident => kikkoscript_common::Data::label(
                        #v_name,
                        kikkoscript_common::Data::Unit,
                    )
                });
                from_arms.push(quote_spanned! { variant.span() =>
                    #v_name => {
                        if inner == kikkoscript_common::Data::Unit {
                            Some(#type_name::#v_ident)
                        } else {
                            None
                        }
                    }
                });
            }
            syn::Fields::Unnamed(fields) => {
                let n = fields.unnamed.len();
                let bindings: Vec<Ident> = (0..n)
                    .map(|i| Ident::new(&format!("__f{}", i), variant.span()))
                    .collect();
                if n == 1 {
                    let b0 = &bindings[0];
                    into_arms.push(quote_spanned! { variant.span() =>
                        #type_name::#v_ident(#b0) => kikkoscript_common::Data::label(
                            #v_name,
                            kikkoscript_common::Inject::serialize(#b0),
                        )
                    });
                    from_arms.push(quote_spanned! { variant.span() =>
                        #v_name => kikkoscript_common::Inject::deserialize(inner)
                            .map(#type_name::#v_ident)
                    });
                } else {
                    let ser_elems = bindings.iter().map(|b| {
                        quote! { kikkoscript_common::Inject::serialize(#b) }
                    });
                    let deser_elems = fields.unnamed.iter().map(|f| {
                        quote_spanned! { f.span() =>
                            kikkoscript_common::Inject::deserialize(__it.next()?)?
                        }
                    });
                    into_arms.push(quote_spanned! { variant.span() =>
                        #type_name::#v_ident(#(#bindings),*) => kikkoscript_common::Data::label(
                            #v_name,
                            kikkoscript_common::Data::tuple(kikkoscript_common::alloc_export::vec![#(#ser_elems),*]),
                        )
                    });
                    from_arms.push(quote_spanned! { variant.span() =>
                        #v_name => match inner {
                            kikkoscript_common::Data::Tuple(__elems) if __elems.len() == #n => {
                                let mut __it = __elems.into_vec().into_iter();
                                Some(#type_name::#v_ident(#(#deser_elems),*))
                            }
                            _ => None,
                        }
                    });
                }
            }
            syn::Fields::Named(fields) => {
                let field_idents: Vec<&Ident> = fields
                    .named
                    .iter()
                    .map(|f| f.ident.as_ref().expect("named field"))
                    .collect();
                let into_inserts = fields.named.iter().map(|f| {
                    let name = f.ident.as_ref().expect("named field");
                    let kebab = name.to_string().replace('_', "-");
                    quote_spanned! { f.span() =>
                        __fields.insert(
                            kikkoscript_common::alloc_export::String::from(#kebab),
                            kikkoscript_common::Inject::serialize(#name),
                        );
                    }
                });
                let from_fields = fields.named.iter().map(|f| {
                    let name = f.ident.as_ref().expect("named field");
                    let raw_key = name.to_string();
                    let kebab_key = raw_key.replace('_', "-");
                    quote_spanned! { f.span() =>
                        #name: {
                            let __raw = __map
                                .get(#kebab_key)
                                .or_else(|| __map.get(#raw_key))?
                                .clone();
                            kikkoscript_common::Inject::deserialize(__raw)?
                        }
                    }
                });
                into_arms.push(quote_spanned! { variant.span() =>
                    #type_name::#v_ident { #(#field_idents),* } => {
                        let mut __fields = kikkoscript_common::alloc_export::BTreeMap::new();
                        #(#into_inserts)*
                        kikkoscript_common::Data::label(
                            #v_name,
                            kikkoscript_common::Data::record(__fields),
                        )
                    }
                });
                from_arms.push(quote_spanned! { variant.span() =>
                    #v_name => match inner {
                        kikkoscript_common::Data::Record(__map) => {
                            Some(#type_name::#v_ident { #(#from_fields,)* })
                        }
                        _ => None,
                    }
                });
            }
        }
    }

    let into = quote! {
        match param {
            #(#into_arms,)*
        }
    };
    let from = quote! {
        match param {
            kikkoscript_common::Data::Label(__lbl) => {
                let (__tag, inner) = __lbl.into_parts();
                match __tag.as_str() {
                    #(#from_arms,)*
                    _ => None,
                }
            }
            _ => None,
        }
    };
    (from, into)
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
    let from_tuple = fields.named.iter().map(|f| {
        let name = &f.ident;
        quote_spanned! { f.span() =>
            #name: kikkoscript_common::Inject::deserialize(__it.next()?)?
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
                kikkoscript_common::alloc_export::String::from(#kebab_key),
                kikkoscript_common::Inject::serialize(param.#name),
            );
        }
    });

    let from = quote! {
        match param {
            kikkoscript_common::Data::Record(map) => {
                Some(#type_name { #(#from_record,)* })
            }
            kikkoscript_common::Data::Tuple(param) => {
                if param.len() != #num_fields { return None; }
                let mut __it = param.into_vec().into_iter();
                Some(#type_name { #(#from_tuple,)* })
            }
            _ => None,
        }
    };
    let into = quote! {
        {
            let mut fields = kikkoscript_common::alloc_export::BTreeMap::new();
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

    let from = fields.unnamed.iter().map(|f| {
        quote_spanned! { f.span() =>
            kikkoscript_common::Inject::deserialize(__it.next()?)?
        }
    });
    let into = fields.unnamed.iter().enumerate().map(|(index, f)| {
        let index = Index::from(index);
        quote_spanned! { f.span() =>
            kikkoscript_common::Inject::serialize(param.#index)
        }
    });

    let from = quote! {
        if let kikkoscript_common::Data::Tuple(param) = param {
            if param.len() != #num_fields { return None; }
            let mut __it = param.into_vec().into_iter();
            Some(#type_name (#(#from,)*))
        } else {
            None
        }
    };
    let into = quote! {
        kikkoscript_common::Data::tuple(kikkoscript_common::alloc_export::vec![#(#into,)*])
    };

    (from, into)
}
