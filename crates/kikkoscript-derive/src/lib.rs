#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use quote::{quote, quote_spanned};
use syn::{
    parse_macro_input, parse_quote, spanned::Spanned, DataEnum, DeriveInput, GenericParam,
    Generics, Ident, Index, Lit, Meta, NestedMeta, Path,
};

/// Derives [`kikkoscript_common::Inject`] for plain and generic Rust structs
/// and enums so values cross the KikkoScript FFI boundary cleanly with static
/// type signatures (`Inject::ty()`):
///
/// - Named structs serialize as kebab-cased open records (`{ max-retries: 3 }`)
///   and deserialize from either open records (`kebab-case` or `snake_case`) or
///   positional tuples.
/// - Single-field tuple structs (newtypes) serialize transparently as their
///   inner value; zero-field tuple structs (`struct Empty();`) and unit structs
///   serialize as `Data::Unit`; multi-field tuple structs serialize as `Data::Tuple`.
/// - Enums serialize each variant as a nominal `Data::Label`:
///   - Unit variants (`Red`) -> `Red` (`Data::label("Red", Data::Unit)`)
///   - Newtype variants (`Circle(r)`) -> `Circle r`
///   - Multi-field tuple variants (`Point(x, y)`) -> `Point (x, y)`
///   - Named-field variants (`Rect { width, height }`) -> `Rect { width: w, height: h }`
///   - Use `#[inject(name = "Not-Found")]` on a variant for explicit Title-Kebab tags
///     (deserialization automatically accepts both `PascalCase` and `Title-Kebab`).
/// - Use `#[inject(crate = path::to::kikkoscript_common)]` if `kikkoscript_common`
///   is re-exported under a custom path.
#[proc_macro_derive(Inject, attributes(inject))]
pub fn derive_inject(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let type_name = &input.ident;
    let krate = match parse_inject_crate(&input.attrs) {
        Ok(p) => p,
        Err(err) => return err.to_compile_error().into(),
    };
    let generics = add_inject_bounds(input.generics, &krate);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let (from, into, ty_body) = match derive_inject_bodies(type_name, &input.data, &krate) {
        Ok(triple) => triple,
        Err(err) => return err.to_compile_error().into(),
    };

    let expanded = quote! {
        impl #impl_generics #krate::Inject for #type_name #ty_generics #where_clause {
            fn serialize(param: Self) -> #krate::Data { #into }
            fn deserialize(param: #krate::Data) -> Option<Self> {
                Self::deserialize_bounded(param, #krate::inject::MAX_INJECT_DEPTH)
            }
            fn deserialize_bounded(param: #krate::Data, __depth: usize) -> Option<Self> {
                if __depth == 0 {
                    return None;
                }
                #from
            }
            fn ty() -> #krate::ty::Ty { #ty_body }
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
/// - Supports generic structs/enums and `#[inject(crate = ...)]` / `#[inject(name = "...")]`.
#[proc_macro_derive(Effect, attributes(effect, inject))]
pub fn derive_effect(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let type_name = &input.ident;
    let krate = match parse_inject_crate(&input.attrs) {
        Ok(p) => p,
        Err(err) => return err.to_compile_error().into(),
    };

    let effect_name = match parse_effect_name(&input.attrs) {
        Ok(Some(custom)) => quote! { #custom },
        Ok(None) => quote! { stringify!(#type_name) },
        Err(err) => return err.to_compile_error().into(),
    };

    let generics = add_inject_bounds(input.generics, &krate);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let (from, into, ty_body) = match derive_inject_bodies(type_name, &input.data, &krate) {
        Ok(triple) => triple,
        Err(err) => return err.to_compile_error().into(),
    };

    let expanded = quote! {
        impl #impl_generics #krate::Inject for #type_name #ty_generics #where_clause {
            fn serialize(param: Self) -> #krate::Data { #into }
            fn deserialize(param: #krate::Data) -> Option<Self> {
                Self::deserialize_bounded(param, #krate::inject::MAX_INJECT_DEPTH)
            }
            fn deserialize_bounded(param: #krate::Data, __depth: usize) -> Option<Self> {
                if __depth == 0 {
                    return None;
                }
                #from
            }
            fn ty() -> #krate::ty::Ty { #ty_body }
        }

        impl #impl_generics #krate::EffectType for #type_name #ty_generics #where_clause {
            const NAME: &'static str = #effect_name;
        }
    };

    TokenStream::from(expanded)
}

fn add_inject_bounds(mut generics: Generics, krate: &Path) -> Generics {
    for param in &mut generics.params {
        if let GenericParam::Type(ref mut type_param) = *param {
            type_param.bounds.push(parse_quote!(#krate::Inject));
        }
    }
    generics
}

fn ident_raw_name(ident: &Ident) -> String {
    let s = ident.to_string();
    s.strip_prefix("r#").unwrap_or(&s).to_string()
}

fn pascal_to_title_kebab(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    let chars: Vec<char> = s.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        if i > 0
            && c.is_uppercase()
            && (chars[i - 1].is_lowercase()
                || chars[i - 1].is_ascii_digit()
                || (chars[i - 1].is_uppercase()
                    && chars.get(i + 1).is_some_and(|n| n.is_lowercase())))
        {
            out.push('-');
        }
        out.push(c);
    }
    out
}

fn derive_inject_bodies(
    type_name: &Ident,
    data: &syn::Data,
    krate: &Path,
) -> syn::Result<(
    proc_macro2::TokenStream,
    proc_macro2::TokenStream,
    proc_macro2::TokenStream,
)> {
    match data {
        syn::Data::Struct(ref data) => Ok(match data.fields {
            syn::Fields::Named(ref fields) => derive_struct_named(type_name, fields, krate),
            syn::Fields::Unnamed(ref fields) => derive_struct_unnamed(type_name, fields, krate),
            syn::Fields::Unit => {
                let from = quote! {
                    if let #krate::Data::Unit = param {
                        Some(#type_name)
                    } else {
                        None
                    }
                };
                let into = quote! { #krate::Data::Unit };
                let ty = quote! { #krate::ty::Ty::Unit };
                (from, into, ty)
            }
        }),
        syn::Data::Enum(ref data) => derive_enum(type_name, data, krate),
        syn::Data::Union(ref data) => Err(syn::Error::new(
            data.union_token.span(),
            "`#[derive(Inject)]` / `#[derive(Effect)]` do not support Rust `union` types",
        )),
    }
}

fn derive_enum(
    type_name: &Ident,
    data: &DataEnum,
    krate: &Path,
) -> syn::Result<(
    proc_macro2::TokenStream,
    proc_macro2::TokenStream,
    proc_macro2::TokenStream,
)> {
    let mut from_arms = Vec::with_capacity(data.variants.len());
    let mut into_arms = Vec::with_capacity(data.variants.len());
    let mut ty_inserts = Vec::with_capacity(data.variants.len());

    for variant in &data.variants {
        let v_ident = &variant.ident;
        let default_name = ident_raw_name(v_ident);
        let kebab_name = pascal_to_title_kebab(&default_name);
        let explicit_name = parse_variant_name(&variant.attrs)?;
        let ser_name = explicit_name.clone().unwrap_or_else(|| default_name.clone());

        let tag_pat = if let Some(ref custom) = explicit_name {
            quote! { #custom }
        } else if kebab_name != default_name {
            quote! { #default_name | #kebab_name }
        } else {
            quote! { #default_name }
        };

        match &variant.fields {
            syn::Fields::Unit => {
                into_arms.push(quote_spanned! { variant.span() =>
                    #type_name::#v_ident => #krate::Data::label(
                        #ser_name,
                        #krate::Data::Unit,
                    )
                });
                from_arms.push(quote_spanned! { variant.span() =>
                    #tag_pat => {
                        if inner == #krate::Data::Unit {
                            Some(#type_name::#v_ident)
                        } else {
                            None
                        }
                    }
                });
                ty_inserts.push(quote_spanned! { variant.span() =>
                    __variants.insert(
                        #krate::alloc_export::String::from(#ser_name),
                        #krate::ty::Ty::Unit,
                    );
                });
            }
            syn::Fields::Unnamed(fields) => {
                let n = fields.unnamed.len();
                let bindings: Vec<Ident> = (0..n)
                    .map(|i| Ident::new(&format!("__f{}", i), variant.span()))
                    .collect();
                if n == 0 {
                    into_arms.push(quote_spanned! { variant.span() =>
                        #type_name::#v_ident() => #krate::Data::label(
                            #ser_name,
                            #krate::Data::Unit,
                        )
                    });
                    from_arms.push(quote_spanned! { variant.span() =>
                        #tag_pat => {
                            if inner == #krate::Data::Unit {
                                Some(#type_name::#v_ident())
                            } else {
                                None
                            }
                        }
                    });
                    ty_inserts.push(quote_spanned! { variant.span() =>
                        __variants.insert(
                            #krate::alloc_export::String::from(#ser_name),
                            #krate::ty::Ty::Unit,
                        );
                    });
                } else if n == 1 {
                    let b0 = &bindings[0];
                    let fty = &fields.unnamed[0].ty;
                    into_arms.push(quote_spanned! { variant.span() =>
                        #type_name::#v_ident(#b0) => #krate::Data::label(
                            #ser_name,
                            #krate::Inject::serialize(#b0),
                        )
                    });
                    from_arms.push(quote_spanned! { variant.span() =>
                        #tag_pat => #krate::Inject::deserialize_bounded(inner, __depth - 1)
                            .map(#type_name::#v_ident)
                    });
                    ty_inserts.push(quote_spanned! { variant.span() =>
                        __variants.insert(
                            #krate::alloc_export::String::from(#ser_name),
                            <#fty as #krate::Inject>::ty(),
                        );
                    });
                } else {
                    let ser_elems = bindings.iter().map(|b| {
                        quote! { #krate::Inject::serialize(#b) }
                    });
                    let deser_elems = fields.unnamed.iter().map(|f| {
                        quote_spanned! { f.span() =>
                            #krate::Inject::deserialize_bounded(__it.next()?, __depth - 1)?
                        }
                    });
                    let ty_elems = fields.unnamed.iter().map(|f| {
                        let fty = &f.ty;
                        quote_spanned! { f.span() => <#fty as #krate::Inject>::ty() }
                    });
                    into_arms.push(quote_spanned! { variant.span() =>
                        #type_name::#v_ident(#(#bindings),*) => #krate::Data::label(
                            #ser_name,
                            #krate::Data::tuple(#krate::alloc_export::vec![#(#ser_elems),*]),
                        )
                    });
                    from_arms.push(quote_spanned! { variant.span() =>
                        #tag_pat => match inner {
                            #krate::Data::Tuple(__elems) if __elems.len() == #n => {
                                let mut __it = __elems.into_vec().into_iter();
                                Some(#type_name::#v_ident(#(#deser_elems),*))
                            }
                            _ => None,
                        }
                    });
                    ty_inserts.push(quote_spanned! { variant.span() =>
                        __variants.insert(
                            #krate::alloc_export::String::from(#ser_name),
                            #krate::ty::Ty::Tuple(#krate::alloc_export::vec![#(#ty_elems),*]),
                        );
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
                    let kebab = ident_raw_name(name).replace('_', "-");
                    quote_spanned! { f.span() =>
                        __fields.insert(
                            #krate::alloc_export::String::from(#kebab),
                            #krate::Inject::serialize(#name),
                        );
                    }
                });
                let from_fields = fields.named.iter().map(|f| {
                    let name = f.ident.as_ref().expect("named field");
                    let raw_key = ident_raw_name(name);
                    let kebab_key = raw_key.replace('_', "-");
                    quote_spanned! { f.span() =>
                        #name: {
                            let __raw = __map
                                .get(#kebab_key)
                                .or_else(|| __map.get(#raw_key))?
                                .clone();
                            #krate::Inject::deserialize_bounded(__raw, __depth - 1)?
                        }
                    }
                });
                let rec_ty_inserts = fields.named.iter().map(|f| {
                    let name = f.ident.as_ref().expect("named field");
                    let kebab = ident_raw_name(name).replace('_', "-");
                    let fty = &f.ty;
                    quote_spanned! { f.span() =>
                        __rec_fields.insert(
                            #krate::alloc_export::String::from(#kebab),
                            <#fty as #krate::Inject>::ty(),
                        );
                    }
                });
                into_arms.push(quote_spanned! { variant.span() =>
                    #type_name::#v_ident { #(#field_idents),* } => {
                        let mut __fields = #krate::alloc_export::BTreeMap::new();
                        #(#into_inserts)*
                        #krate::Data::label(
                            #ser_name,
                            #krate::Data::record(__fields),
                        )
                    }
                });
                from_arms.push(quote_spanned! { variant.span() =>
                    #tag_pat => match inner {
                        #krate::Data::Record(__map) => {
                            Some(#type_name::#v_ident { #(#from_fields,)* })
                        }
                        _ => None,
                    }
                });
                ty_inserts.push(quote_spanned! { variant.span() =>
                    {
                        let mut __rec_fields = #krate::alloc_export::BTreeMap::new();
                        #(#rec_ty_inserts)*
                        __variants.insert(
                            #krate::alloc_export::String::from(#ser_name),
                            #krate::ty::Ty::Record(#krate::ty::FieldRow::from_fields(__rec_fields, None)),
                        );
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
            #krate::Data::Label(__lbl) => {
                let (__tag, inner) = __lbl.into_parts();
                match __tag.as_str() {
                    #(#from_arms,)*
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let ty = quote! {
        {
            let mut __variants = #krate::alloc_export::BTreeMap::new();
            #(#ty_inserts)*
            #krate::ty::Ty::Variant(#krate::ty::FieldRow::from_fields(
                __variants,
                Some(#krate::ty::RowVarId(0)),
            ))
        }
    };
    Ok((from, into, ty))
}

fn parse_inject_crate(attrs: &[syn::Attribute]) -> syn::Result<Path> {
    for attr in attrs {
        if !attr.path.is_ident("inject") {
            continue;
        }
        let meta = attr.parse_meta()?;
        if let Meta::List(list) = meta {
            for nested in list.nested {
                if let NestedMeta::Meta(Meta::NameValue(nv)) = nested {
                    if nv.path.is_ident("crate") {
                        if let Lit::Str(lit) = nv.lit {
                            let path: Path = lit.parse()?;
                            return Ok(path);
                        } else {
                            return Err(syn::Error::new(
                                nv.lit.span(),
                                "Expected string literal path for `#[inject(crate = \"...\")]`",
                            ));
                        }
                    }
                }
            }
        }
    }
    Ok(parse_quote!(kikkoscript_common))
}

fn parse_variant_name(attrs: &[syn::Attribute]) -> syn::Result<Option<String>> {
    for attr in attrs {
        if !attr.path.is_ident("inject") {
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
                                "Expected string literal for `#[inject(name = \"...\")]`",
                            ));
                        }
                    }
                }
            }
        }
        return Err(syn::Error::new(
            attr.span(),
            "Expected `#[inject(name = \"Variant-Name\")]`",
        ));
    }
    Ok(None)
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
    krate: &Path,
) -> (
    proc_macro2::TokenStream,
    proc_macro2::TokenStream,
    proc_macro2::TokenStream,
) {
    let num_fields = fields.named.len();
    let from_tuple = fields.named.iter().map(|f| {
        let name = &f.ident;
        quote_spanned! { f.span() =>
            #name: #krate::Inject::deserialize_bounded(__it.next()?, __depth - 1)?
        }
    });
    let from_record = fields.named.iter().map(|f| {
        let name = f.ident.as_ref().expect("named field");
        let raw_key = ident_raw_name(name);
        let kebab_key = raw_key.replace('_', "-");
        quote_spanned! { f.span() =>
            #name: {
                let raw = map
                    .get(#kebab_key)
                    .or_else(|| map.get(#raw_key))?
                    .clone();
                #krate::Inject::deserialize_bounded(raw, __depth - 1)?
            }
        }
    });
    let into_record = fields.named.iter().map(|f| {
        let name = f.ident.as_ref().expect("named field");
        let kebab_key = ident_raw_name(name).replace('_', "-");
        quote_spanned! { f.span() =>
            fields.insert(
                #krate::alloc_export::String::from(#kebab_key),
                #krate::Inject::serialize(param.#name),
            );
        }
    });
    let ty_record = fields.named.iter().map(|f| {
        let name = f.ident.as_ref().expect("named field");
        let kebab_key = ident_raw_name(name).replace('_', "-");
        let fty = &f.ty;
        quote_spanned! { f.span() =>
            __fields.insert(
                #krate::alloc_export::String::from(#kebab_key),
                <#fty as #krate::Inject>::ty(),
            );
        }
    });

    let from = quote! {
        match param {
            #krate::Data::Record(map) => {
                Some(#type_name { #(#from_record,)* })
            }
            #krate::Data::Tuple(param) => {
                if param.len() != #num_fields { return None; }
                let mut __it = param.into_vec().into_iter();
                Some(#type_name { #(#from_tuple,)* })
            }
            _ => None,
        }
    };
    let into = quote! {
        {
            let mut fields = #krate::alloc_export::BTreeMap::new();
            #(#into_record)*
            #krate::Data::record(fields)
        }
    };
    let ty = quote! {
        {
            let mut __fields = #krate::alloc_export::BTreeMap::new();
            #(#ty_record)*
            #krate::ty::Ty::Record(#krate::ty::FieldRow::from_fields(__fields, None))
        }
    };

    (from, into, ty)
}

fn derive_struct_unnamed(
    type_name: &Ident,
    fields: &syn::FieldsUnnamed,
    krate: &Path,
) -> (
    proc_macro2::TokenStream,
    proc_macro2::TokenStream,
    proc_macro2::TokenStream,
) {
    let num_fields = fields.unnamed.len();
    if num_fields == 0 {
        let from = quote! {
            if let #krate::Data::Unit = param {
                Some(#type_name())
            } else {
                None
            }
        };
        let into = quote! { #krate::Data::Unit };
        let ty = quote! { #krate::ty::Ty::Unit };
        return (from, into, ty);
    }
    if num_fields == 1 {
        let fty = &fields.unnamed[0].ty;
        let from = quote! {
            #krate::Inject::deserialize_bounded(param, __depth - 1).map(#type_name)
        };
        let into = quote! {
            #krate::Inject::serialize(param.0)
        };
        let ty = quote! { <#fty as #krate::Inject>::ty() };
        return (from, into, ty);
    }

    let from = fields.unnamed.iter().map(|f| {
        quote_spanned! { f.span() =>
            #krate::Inject::deserialize_bounded(__it.next()?, __depth - 1)?
        }
    });
    let into = fields.unnamed.iter().enumerate().map(|(index, f)| {
        let index = Index::from(index);
        quote_spanned! { f.span() =>
            #krate::Inject::serialize(param.#index)
        }
    });
    let ty_elems = fields.unnamed.iter().map(|f| {
        let fty = &f.ty;
        quote_spanned! { f.span() => <#fty as #krate::Inject>::ty() }
    });

    let from = quote! {
        if let #krate::Data::Tuple(param) = param {
            if param.len() != #num_fields { return None; }
            let mut __it = param.into_vec().into_iter();
            Some(#type_name (#(#from,)*))
        } else {
            None
        }
    };
    let into = quote! {
        #krate::Data::tuple(#krate::alloc_export::vec![#(#into,)*])
    };
    let ty = quote! {
        #krate::ty::Ty::Tuple(#krate::alloc_export::vec![#(#ty_elems),*])
    };

    (from, into, ty)
}
