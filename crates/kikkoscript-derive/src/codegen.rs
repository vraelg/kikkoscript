use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

use crate::parse::{
    ident_raw_name, pascal_to_title_kebab, ty_mentions_any_param, DeriveInput, NamedField,
    ParsedData, ParsedFields, ParsedVariant, UnnamedField,
};

struct Builder {
    tokens: Vec<TokenTree>,
}

impl Builder {
    fn new() -> Self {
        Self { tokens: Vec::new() }
    }

    fn finish(self) -> TokenStream {
        self.tokens.into_iter().collect()
    }

    fn push(&mut self, tok: TokenTree) {
        self.tokens.push(tok);
    }

    fn extend(&mut self, toks: &[TokenTree]) {
        self.tokens.extend(toks.iter().cloned());
    }

    fn ident(&mut self, name: &str, span: Span) {
        self.push(TokenTree::Ident(Ident::new(name, span)));
    }

    fn punct(&mut self, ch: char, spacing: Spacing, span: Span) {
        let mut p = Punct::new(ch, spacing);
        p.set_span(span);
        self.push(TokenTree::Punct(p));
    }

    fn colon2(&mut self, span: Span) {
        self.punct(':', Spacing::Joint, span);
        self.punct(':', Spacing::Alone, span);
    }

    fn arrow(&mut self, span: Span) {
        self.punct('-', Spacing::Joint, span);
        self.punct('>', Spacing::Alone, span);
    }

    fn fat_arrow(&mut self, span: Span) {
        self.punct('=', Spacing::Joint, span);
        self.punct('>', Spacing::Alone, span);
    }

    fn eq_eq(&mut self, span: Span) {
        self.punct('=', Spacing::Joint, span);
        self.punct('=', Spacing::Alone, span);
    }

    fn neq(&mut self, span: Span) {
        self.punct('!', Spacing::Joint, span);
        self.punct('=', Spacing::Alone, span);
    }

    fn str_lit(&mut self, val: &str, span: Span) {
        let mut l = Literal::string(val);
        l.set_span(span);
        self.push(TokenTree::Literal(l));
    }

    fn usize_lit(&mut self, val: usize, span: Span) {
        let mut l = Literal::usize_unsuffixed(val);
        l.set_span(span);
        self.push(TokenTree::Literal(l));
    }

    fn group(&mut self, delim: Delimiter, span: Span, build: impl FnOnce(&mut Builder)) {
        let mut inner = Builder::new();
        build(&mut inner);
        let mut g = Group::new(delim, inner.finish());
        g.set_span(span);
        self.push(TokenTree::Group(g));
    }

    /// Emits `::core::a::b::...`
    fn core_path(&mut self, segs: &[&str], span: Span) {
        self.colon2(span);
        self.ident("core", span);
        for seg in segs {
            self.colon2(span);
            self.ident(seg, span);
        }
    }

    /// Emits `<crate_path>::__private::seg1::seg2...`
    fn priv_path(&mut self, crate_path: &[TokenTree], segs: &[&str], span: Span) {
        self.extend(crate_path);
        self.colon2(span);
        self.ident("__private", span);
        for seg in segs {
            self.colon2(span);
            self.ident(seg, span);
        }
    }

    /// Emits `#[automatically_derived]`
    fn automatically_derived(&mut self, span: Span) {
        self.punct('#', Spacing::Alone, span);
        self.group(Delimiter::Bracket, span, |b| {
            b.ident("automatically_derived", span);
        });
    }
}

pub(crate) fn emit_inject(input: &DeriveInput) -> TokenStream {
    let mut b = Builder::new();
    emit_inject_impl(&mut b, input);
    b.finish()
}

pub(crate) fn emit_effect(input: &DeriveInput) -> TokenStream {
    let mut b = Builder::new();
    emit_inject_impl(&mut b, input);
    emit_effect_impl(&mut b, input);
    b.finish()
}

fn collect_bounded_field_types(input: &DeriveInput) -> Vec<(Span, Vec<TokenTree>)> {
    let mut out: Vec<(Span, Vec<TokenTree>)> = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    let mut push_ty = |span: Span, ty: &[TokenTree]| {
        if ty_mentions_any_param(ty, &input.generics.type_param_names) {
            let key: String = ty.iter().map(ToString::to_string).collect();
            if !seen.contains(&key) {
                seen.push(key);
                out.push((span, ty.to_vec()));
            }
        }
    };
    match &input.data {
        ParsedData::Struct(fields) => match fields {
            ParsedFields::Unit => {}
            ParsedFields::Unnamed(fs) => {
                for f in fs {
                    push_ty(f.span, &f.ty);
                }
            }
            ParsedFields::Named(fs) => {
                for f in fs {
                    push_ty(f.span, &f.ty);
                }
            }
        },
        ParsedData::Enum(variants) => {
            for v in variants {
                match &v.fields {
                    ParsedFields::Unit => {}
                    ParsedFields::Unnamed(fs) => {
                        for f in fs {
                            push_ty(f.span, &f.ty);
                        }
                    }
                    ParsedFields::Named(fs) => {
                        for f in fs {
                            push_ty(f.span, &f.ty);
                        }
                    }
                }
            }
        }
    }
    if input.nominal_name.is_some() {
        for pname in &input.generics.type_param_names {
            let key = pname.clone();
            if !seen.contains(&key) {
                seen.push(key);
                let sp = input.ident.span();
                out.push((sp, vec![TokenTree::Ident(Ident::new(pname, sp))]));
            }
        }
    }
    out
}

fn emit_impl_header(b: &mut Builder, input: &DeriveInput, trait_name: &str) {
    let m = Span::mixed_site();
    b.automatically_derived(m);
    b.ident("impl", m);
    if !input.generics.impl_params.is_empty() {
        b.punct('<', Spacing::Alone, m);
        b.extend(&input.generics.impl_params);
        b.punct('>', Spacing::Alone, m);
    }
    b.priv_path(&input.crate_path, &[trait_name], m);
    b.ident("for", m);
    b.push(TokenTree::Ident(input.ident.clone()));
    if !input.generics.ty_args.is_empty() {
        b.punct('<', Spacing::Alone, m);
        b.extend(&input.generics.ty_args);
        b.punct('>', Spacing::Alone, m);
    }

    let field_bounds = collect_bounded_field_types(input);
    if !input.generics.where_predicates.is_empty() || !field_bounds.is_empty() {
        b.ident("where", m);
        let mut need_comma = false;
        if !input.generics.where_predicates.is_empty() {
            b.extend(&input.generics.where_predicates);
            need_comma = true;
        }
        for (fspan, fty) in field_bounds {
            if need_comma {
                b.punct(',', Spacing::Alone, m);
            }
            b.extend(&fty);
            b.punct(':', Spacing::Alone, fspan);
            b.priv_path(&input.crate_path, &["Inject"], fspan);
            need_comma = true;
        }
    }
}

fn emit_effect_impl(b: &mut Builder, input: &DeriveInput) {
    let m = Span::mixed_site();
    let effect_name = input
        .effect_name
        .clone()
        .unwrap_or_else(|| ident_raw_name(&input.ident));
    emit_impl_header(b, input, "EffectType");
    b.group(Delimiter::Brace, m, |b| {
        b.ident("const", m);
        b.ident("NAME", m);
        b.punct(':', Spacing::Alone, m);
        b.punct('&', Spacing::Alone, m);
        b.punct('\'', Spacing::Joint, m);
        b.ident("static", m);
        b.core_path(&["primitive", "str"], m);
        b.punct('=', Spacing::Alone, m);
        b.str_lit(&effect_name, input.ident.span());
        b.punct(';', Spacing::Alone, m);
    });
}

fn emit_inject_impl(b: &mut Builder, input: &DeriveInput) {
    let m = Span::mixed_site();
    let cp = &input.crate_path;

    emit_impl_header(b, input, "Inject");
    b.group(Delimiter::Brace, m, |b| {
        // fn serialize(__kikko_param: Self) -> <cp>::__private::Data { ... }
        b.ident("fn", m);
        b.ident("serialize", m);
        b.group(Delimiter::Parenthesis, m, |b| {
            b.ident("__kikko_param", m);
            b.punct(':', Spacing::Alone, m);
            b.ident("Self", m);
        });
        b.arrow(m);
        b.priv_path(cp, &["Data"], m);
        b.group(Delimiter::Brace, m, |b| {
            emit_serialize_body(b, input);
        });

        // fn deserialize(__kikko_param: Data) -> ::core::option::Option<Self> {
        //     <Self as Inject>::deserialize_bounded(__kikko_param, MAX_INJECT_DEPTH)
        // }
        b.ident("fn", m);
        b.ident("deserialize", m);
        b.group(Delimiter::Parenthesis, m, |b| {
            b.ident("__kikko_param", m);
            b.punct(':', Spacing::Alone, m);
            b.priv_path(cp, &["Data"], m);
        });
        b.arrow(m);
        b.core_path(&["option", "Option"], m);
        b.punct('<', Spacing::Alone, m);
        b.ident("Self", m);
        b.punct('>', Spacing::Alone, m);
        b.group(Delimiter::Brace, m, |b| {
            b.punct('<', Spacing::Alone, m);
            b.ident("Self", m);
            b.ident("as", m);
            b.priv_path(cp, &["Inject"], m);
            b.punct('>', Spacing::Alone, m);
            b.colon2(m);
            b.ident("deserialize_bounded", m);
            b.group(Delimiter::Parenthesis, m, |b| {
                b.ident("__kikko_param", m);
                b.punct(',', Spacing::Alone, m);
                b.priv_path(cp, &["MAX_INJECT_DEPTH"], m);
            });
        });

        // fn deserialize_bounded(__kikko_param: Data, __kikko_depth: usize) -> Option<Self> { ... }
        b.ident("fn", m);
        b.ident("deserialize_bounded", m);
        b.group(Delimiter::Parenthesis, m, |b| {
            b.ident("__kikko_param", m);
            b.punct(':', Spacing::Alone, m);
            b.priv_path(cp, &["Data"], m);
            b.punct(',', Spacing::Alone, m);
            b.ident("__kikko_depth", m);
            b.punct(':', Spacing::Alone, m);
            b.core_path(&["primitive", "usize"], m);
        });
        b.arrow(m);
        b.core_path(&["option", "Option"], m);
        b.punct('<', Spacing::Alone, m);
        b.ident("Self", m);
        b.punct('>', Spacing::Alone, m);
        b.group(Delimiter::Brace, m, |b| {
            // if __kikko_depth == 0 { return ::core::option::Option::None; }
            b.ident("if", m);
            b.ident("__kikko_depth", m);
            b.eq_eq(m);
            b.usize_lit(0, m);
            b.group(Delimiter::Brace, m, |b| {
                b.ident("return", m);
                b.core_path(&["option", "Option", "None"], m);
                b.punct(';', Spacing::Alone, m);
            });
            emit_deserialize_body(b, input);
        });

        // fn ty() -> <cp>::__private::Ty { ... }
        b.ident("fn", m);
        b.ident("ty", m);
        b.group(Delimiter::Parenthesis, m, |_| {});
        b.arrow(m);
        b.priv_path(cp, &["Ty"], m);
        b.group(Delimiter::Brace, m, |b| {
            emit_ty_body(b, input);
        });
    });
}

fn field_record_key(f: &NamedField) -> String {
    f.rename
        .clone()
        .unwrap_or_else(|| ident_raw_name(&f.ident).replace('_', "-"))
}

fn emit_serialize_body(b: &mut Builder, input: &DeriveInput) {
    let m = Span::mixed_site();
    let cp = &input.crate_path;
    let ty_ident = &input.ident;

    match &input.data {
        ParsedData::Struct(ParsedFields::Unit) => {
            b.ident("let", m);
            b.ident("_", m);
            b.punct('=', Spacing::Alone, m);
            b.ident("__kikko_param", m);
            b.punct(';', Spacing::Alone, m);
            b.priv_path(cp, &["Data", "Unit"], m);
        }
        ParsedData::Struct(ParsedFields::Unnamed(fields)) => {
            emit_serialize_unnamed_struct(b, cp, fields);
        }
        ParsedData::Struct(ParsedFields::Named(fields)) => {
            emit_serialize_named_struct(b, cp, fields);
        }
        ParsedData::Enum(variants) => {
            b.ident("match", m);
            b.ident("__kikko_param", m);
            b.group(Delimiter::Brace, m, |b| {
                for v in variants {
                    emit_serialize_variant_arm(b, cp, ty_ident, v);
                }
            });
        }
    }
}

fn emit_serialize_unnamed_struct(b: &mut Builder, cp: &[TokenTree], fields: &[UnnamedField]) {
    let m = Span::mixed_site();
    if fields.is_empty() {
        b.ident("let", m);
        b.ident("_", m);
        b.punct('=', Spacing::Alone, m);
        b.ident("__kikko_param", m);
        b.punct(';', Spacing::Alone, m);
        b.priv_path(cp, &["Data", "Unit"], m);
        return;
    }
    if fields.len() == 1 {
        let fspan = fields[0].span;
        b.priv_path(cp, &["Inject", "serialize"], fspan);
        b.group(Delimiter::Parenthesis, fspan, |b| {
            b.ident("__kikko_param", m);
            b.punct('.', Spacing::Alone, fspan);
            b.usize_lit(0, fspan);
        });
        return;
    }
    // let mut __kikko_elems = Vec::with_capacity(N);
    b.ident("let", m);
    b.ident("mut", m);
    b.ident("__kikko_elems", m);
    b.punct('=', Spacing::Alone, m);
    b.priv_path(cp, &["Vec", "with_capacity"], m);
    b.group(Delimiter::Parenthesis, m, |b| {
        b.usize_lit(fields.len(), m);
    });
    b.punct(';', Spacing::Alone, m);
    for (i, f) in fields.iter().enumerate() {
        b.ident("__kikko_elems", m);
        b.punct('.', Spacing::Alone, f.span);
        b.ident("push", f.span);
        b.group(Delimiter::Parenthesis, f.span, |b| {
            b.priv_path(cp, &["Inject", "serialize"], f.span);
            b.group(Delimiter::Parenthesis, f.span, |b| {
                b.ident("__kikko_param", m);
                b.punct('.', Spacing::Alone, f.span);
                b.usize_lit(i, f.span);
            });
        });
        b.punct(';', Spacing::Alone, f.span);
    }
    b.priv_path(cp, &["Data", "tuple"], m);
    b.group(Delimiter::Parenthesis, m, |b| {
        b.ident("__kikko_elems", m);
    });
}

fn emit_serialize_named_struct(b: &mut Builder, cp: &[TokenTree], fields: &[NamedField]) {
    let m = Span::mixed_site();
    if fields.is_empty() {
        b.ident("let", m);
        b.ident("_", m);
        b.punct('=', Spacing::Alone, m);
        b.ident("__kikko_param", m);
        b.punct(';', Spacing::Alone, m);
        b.priv_path(cp, &["Data", "record"], m);
        b.group(Delimiter::Parenthesis, m, |b| {
            b.priv_path(cp, &["BTreeMap", "new"], m);
            b.group(Delimiter::Parenthesis, m, |_| {});
        });
        return;
    }
    b.ident("let", m);
    b.ident("mut", m);
    b.ident("__kikko_fields", m);
    b.punct('=', Spacing::Alone, m);
    b.priv_path(cp, &["BTreeMap", "new"], m);
    b.group(Delimiter::Parenthesis, m, |_| {});
    b.punct(';', Spacing::Alone, m);
    for f in fields {
        let key = field_record_key(f);
        b.ident("__kikko_fields", m);
        b.punct('.', Spacing::Alone, f.span);
        b.ident("insert", f.span);
        b.group(Delimiter::Parenthesis, f.span, |b| {
            b.priv_path(cp, &["String", "from"], f.span);
            b.group(Delimiter::Parenthesis, f.span, |b| {
                b.str_lit(&key, f.span);
            });
            b.punct(',', Spacing::Alone, f.span);
            b.priv_path(cp, &["Inject", "serialize"], f.span);
            b.group(Delimiter::Parenthesis, f.span, |b| {
                b.ident("__kikko_param", m);
                b.punct('.', Spacing::Alone, f.span);
                b.push(TokenTree::Ident(f.ident.clone()));
            });
        });
        b.punct(';', Spacing::Alone, f.span);
    }
    b.priv_path(cp, &["Data", "record"], m);
    b.group(Delimiter::Parenthesis, m, |b| {
        b.ident("__kikko_fields", m);
    });
}

fn variant_ser_name(v: &ParsedVariant) -> String {
    v.explicit_name
        .clone()
        .unwrap_or_else(|| ident_raw_name(&v.ident))
}

fn emit_serialize_variant_arm(
    b: &mut Builder,
    cp: &[TokenTree],
    ty_ident: &Ident,
    v: &ParsedVariant,
) {
    let m = Span::mixed_site();
    let vspan = v.span;
    let ser_name = variant_ser_name(v);

    b.push(TokenTree::Ident(ty_ident.clone()));
    b.colon2(vspan);
    b.push(TokenTree::Ident(v.ident.clone()));

    match &v.fields {
        ParsedFields::Unit => {
            b.fat_arrow(vspan);
            b.priv_path(cp, &["Data", "label"], vspan);
            b.group(Delimiter::Parenthesis, vspan, |b| {
                b.str_lit(&ser_name, vspan);
                b.punct(',', Spacing::Alone, vspan);
                b.priv_path(cp, &["Data", "Unit"], vspan);
            });
        }
        ParsedFields::Unnamed(fields) => {
            b.group(Delimiter::Parenthesis, vspan, |b| {
                for i in 0..fields.len() {
                    if i > 0 {
                        b.punct(',', Spacing::Alone, m);
                    }
                    b.ident(&format!("__kikko_f{}", i), m);
                }
            });
            b.fat_arrow(vspan);
            if fields.is_empty() {
                b.priv_path(cp, &["Data", "label"], vspan);
                b.group(Delimiter::Parenthesis, vspan, |b| {
                    b.str_lit(&ser_name, vspan);
                    b.punct(',', Spacing::Alone, vspan);
                    b.priv_path(cp, &["Data", "Unit"], vspan);
                });
            } else if fields.len() == 1 {
                let fspan = fields[0].span;
                b.priv_path(cp, &["Data", "label"], vspan);
                b.group(Delimiter::Parenthesis, vspan, |b| {
                    b.str_lit(&ser_name, vspan);
                    b.punct(',', Spacing::Alone, vspan);
                    b.priv_path(cp, &["Inject", "serialize"], fspan);
                    b.group(Delimiter::Parenthesis, fspan, |b| {
                        b.ident("__kikko_f0", m);
                    });
                });
            } else {
                b.group(Delimiter::Brace, vspan, |b| {
                    b.ident("let", m);
                    b.ident("mut", m);
                    b.ident("__kikko_elems", m);
                    b.punct('=', Spacing::Alone, m);
                    b.priv_path(cp, &["Vec", "with_capacity"], m);
                    b.group(Delimiter::Parenthesis, m, |b| {
                        b.usize_lit(fields.len(), m);
                    });
                    b.punct(';', Spacing::Alone, m);
                    for (i, f) in fields.iter().enumerate() {
                        b.ident("__kikko_elems", m);
                        b.punct('.', Spacing::Alone, f.span);
                        b.ident("push", f.span);
                        b.group(Delimiter::Parenthesis, f.span, |b| {
                            b.priv_path(cp, &["Inject", "serialize"], f.span);
                            b.group(Delimiter::Parenthesis, f.span, |b| {
                                b.ident(&format!("__kikko_f{}", i), m);
                            });
                        });
                        b.punct(';', Spacing::Alone, f.span);
                    }
                    b.priv_path(cp, &["Data", "label"], vspan);
                    b.group(Delimiter::Parenthesis, vspan, |b| {
                        b.str_lit(&ser_name, vspan);
                        b.punct(',', Spacing::Alone, vspan);
                        b.priv_path(cp, &["Data", "tuple"], vspan);
                        b.group(Delimiter::Parenthesis, vspan, |b| {
                            b.ident("__kikko_elems", m);
                        });
                    });
                });
            }
        }
        ParsedFields::Named(fields) => {
            b.group(Delimiter::Brace, vspan, |b| {
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        b.punct(',', Spacing::Alone, m);
                    }
                    b.push(TokenTree::Ident(f.ident.clone()));
                    b.punct(':', Spacing::Alone, f.span);
                    b.ident(&format!("__kikko_f{}", i), m);
                }
            });
            b.fat_arrow(vspan);
            b.group(Delimiter::Brace, vspan, |b| {
                if fields.is_empty() {
                    b.priv_path(cp, &["Data", "label"], vspan);
                    b.group(Delimiter::Parenthesis, vspan, |b| {
                        b.str_lit(&ser_name, vspan);
                        b.punct(',', Spacing::Alone, vspan);
                        b.priv_path(cp, &["Data", "record"], vspan);
                        b.group(Delimiter::Parenthesis, vspan, |b| {
                            b.priv_path(cp, &["BTreeMap", "new"], vspan);
                            b.group(Delimiter::Parenthesis, vspan, |_| {});
                        });
                    });
                } else {
                    b.ident("let", m);
                    b.ident("mut", m);
                    b.ident("__kikko_fields", m);
                    b.punct('=', Spacing::Alone, m);
                    b.priv_path(cp, &["BTreeMap", "new"], m);
                    b.group(Delimiter::Parenthesis, m, |_| {});
                    b.punct(';', Spacing::Alone, m);
                    for (i, f) in fields.iter().enumerate() {
                        let key = field_record_key(f);
                        b.ident("__kikko_fields", m);
                        b.punct('.', Spacing::Alone, f.span);
                        b.ident("insert", f.span);
                        b.group(Delimiter::Parenthesis, f.span, |b| {
                            b.priv_path(cp, &["String", "from"], f.span);
                            b.group(Delimiter::Parenthesis, f.span, |b| {
                                b.str_lit(&key, f.span);
                            });
                            b.punct(',', Spacing::Alone, f.span);
                            b.priv_path(cp, &["Inject", "serialize"], f.span);
                            b.group(Delimiter::Parenthesis, f.span, |b| {
                                b.ident(&format!("__kikko_f{}", i), m);
                            });
                        });
                        b.punct(';', Spacing::Alone, f.span);
                    }
                    b.priv_path(cp, &["Data", "label"], vspan);
                    b.group(Delimiter::Parenthesis, vspan, |b| {
                        b.str_lit(&ser_name, vspan);
                        b.punct(',', Spacing::Alone, vspan);
                        b.priv_path(cp, &["Data", "record"], vspan);
                        b.group(Delimiter::Parenthesis, vspan, |b| {
                            b.ident("__kikko_fields", m);
                        });
                    });
                }
            });
        }
    }
    b.punct(',', Spacing::Alone, m);
}

fn emit_deserialize_body(b: &mut Builder, input: &DeriveInput) {
    let m = Span::mixed_site();
    let cp = &input.crate_path;
    let ty_ident = &input.ident;

    match &input.data {
        ParsedData::Struct(ParsedFields::Unit) => {
            b.ident("if", m);
            b.ident("let", m);
            b.priv_path(cp, &["Data", "Unit"], m);
            b.punct('=', Spacing::Alone, m);
            b.ident("__kikko_param", m);
            b.group(Delimiter::Brace, m, |b| {
                b.core_path(&["option", "Option", "Some"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.push(TokenTree::Ident(ty_ident.clone()));
                });
            });
            b.ident("else", m);
            b.group(Delimiter::Brace, m, |b| {
                b.core_path(&["option", "Option", "None"], m);
            });
        }
        ParsedData::Struct(ParsedFields::Unnamed(fields)) => {
            emit_deserialize_unnamed_struct(b, cp, ty_ident, fields);
        }
        ParsedData::Struct(ParsedFields::Named(fields)) => {
            emit_deserialize_named_struct(b, cp, ty_ident, fields);
        }
        ParsedData::Enum(variants) => {
            if variants.is_empty() {
                b.ident("let", m);
                b.ident("_", m);
                b.punct('=', Spacing::Alone, m);
                b.ident("__kikko_param", m);
                b.punct(';', Spacing::Alone, m);
                b.core_path(&["option", "Option", "None"], m);
                return;
            }
            b.ident("match", m);
            b.ident("__kikko_param", m);
            b.group(Delimiter::Brace, m, |b| {
                b.priv_path(cp, &["Data", "Label"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.ident("__kikko_lbl", m);
                });
                b.fat_arrow(m);
                b.group(Delimiter::Brace, m, |b| {
                    b.ident("let", m);
                    b.group(Delimiter::Parenthesis, m, |b| {
                        b.ident("__kikko_tag", m);
                        b.punct(',', Spacing::Alone, m);
                        b.ident("__kikko_inner", m);
                    });
                    b.punct('=', Spacing::Alone, m);
                    b.ident("__kikko_lbl", m);
                    b.punct('.', Spacing::Alone, m);
                    b.ident("into_parts", m);
                    b.group(Delimiter::Parenthesis, m, |_| {});
                    b.punct(';', Spacing::Alone, m);

                    b.ident("match", m);
                    b.ident("__kikko_tag", m);
                    b.punct('.', Spacing::Alone, m);
                    b.ident("as_str", m);
                    b.group(Delimiter::Parenthesis, m, |_| {});
                    b.group(Delimiter::Brace, m, |b| {
                        for v in variants {
                            emit_deserialize_variant_arm(b, cp, ty_ident, v);
                        }
                        b.ident("_", m);
                        b.fat_arrow(m);
                        b.core_path(&["option", "Option", "None"], m);
                        b.punct(',', Spacing::Alone, m);
                    });
                });
                b.ident("_", m);
                b.fat_arrow(m);
                b.core_path(&["option", "Option", "None"], m);
                b.punct(',', Spacing::Alone, m);
            });
        }
    }
}

fn emit_deserialize_unnamed_struct(
    b: &mut Builder,
    cp: &[TokenTree],
    ty_ident: &Ident,
    fields: &[UnnamedField],
) {
    let m = Span::mixed_site();
    if fields.is_empty() {
        b.ident("if", m);
        b.ident("let", m);
        b.priv_path(cp, &["Data", "Unit"], m);
        b.punct('=', Spacing::Alone, m);
        b.ident("__kikko_param", m);
        b.group(Delimiter::Brace, m, |b| {
            b.core_path(&["option", "Option", "Some"], m);
            b.group(Delimiter::Parenthesis, m, |b| {
                b.push(TokenTree::Ident(ty_ident.clone()));
                b.group(Delimiter::Parenthesis, m, |_| {});
            });
        });
        b.ident("else", m);
        b.group(Delimiter::Brace, m, |b| {
            b.core_path(&["option", "Option", "None"], m);
        });
        return;
    }
    if fields.len() == 1 {
        let fspan = fields[0].span;
        b.core_path(&["option", "Option", "map"], m);
        b.group(Delimiter::Parenthesis, fspan, |b| {
            b.priv_path(cp, &["Inject", "deserialize_bounded"], fspan);
            b.group(Delimiter::Parenthesis, fspan, |b| {
                b.ident("__kikko_param", m);
                b.punct(',', Spacing::Alone, m);
                b.ident("__kikko_depth", m);
                b.punct('-', Spacing::Alone, m);
                b.usize_lit(1, m);
            });
            b.punct(',', Spacing::Alone, fspan);
            b.push(TokenTree::Ident(ty_ident.clone()));
        });
        return;
    }

    b.ident("if", m);
    b.ident("let", m);
    b.priv_path(cp, &["Data", "Tuple"], m);
    b.group(Delimiter::Parenthesis, m, |b| {
        b.ident("__kikko_elems", m);
    });
    b.punct('=', Spacing::Alone, m);
    b.ident("__kikko_param", m);
    b.group(Delimiter::Brace, m, |b| {
        b.ident("if", m);
        b.ident("__kikko_elems", m);
        b.punct('.', Spacing::Alone, m);
        b.ident("len", m);
        b.group(Delimiter::Parenthesis, m, |_| {});
        b.neq(m);
        b.usize_lit(fields.len(), m);
        b.group(Delimiter::Brace, m, |b| {
            b.ident("return", m);
            b.core_path(&["option", "Option", "None"], m);
            b.punct(';', Spacing::Alone, m);
        });
        b.ident("let", m);
        b.ident("mut", m);
        b.ident("__kikko_it", m);
        b.punct('=', Spacing::Alone, m);
        b.core_path(&["iter", "IntoIterator", "into_iter"], m);
        b.group(Delimiter::Parenthesis, m, |b| {
            b.ident("__kikko_elems", m);
            b.punct('.', Spacing::Alone, m);
            b.ident("into_vec", m);
            b.group(Delimiter::Parenthesis, m, |_| {});
        });
        b.punct(';', Spacing::Alone, m);

        b.core_path(&["option", "Option", "Some"], m);
        b.group(Delimiter::Parenthesis, m, |b| {
            b.push(TokenTree::Ident(ty_ident.clone()));
            b.group(Delimiter::Parenthesis, m, |b| {
                for f in fields {
                    b.priv_path(cp, &["Inject", "deserialize_bounded"], f.span);
                    b.group(Delimiter::Parenthesis, f.span, |b| {
                        b.core_path(&["iter", "Iterator", "next"], m);
                        b.group(Delimiter::Parenthesis, m, |b| {
                            b.punct('&', Spacing::Alone, m);
                            b.ident("mut", m);
                            b.ident("__kikko_it", m);
                        });
                        b.punct('?', Spacing::Alone, m);
                        b.punct(',', Spacing::Alone, m);
                        b.ident("__kikko_depth", m);
                        b.punct('-', Spacing::Alone, m);
                        b.usize_lit(1, m);
                    });
                    b.punct('?', Spacing::Alone, f.span);
                    b.punct(',', Spacing::Alone, f.span);
                }
            });
        });
    });
    b.ident("else", m);
    b.group(Delimiter::Brace, m, |b| {
        b.core_path(&["option", "Option", "None"], m);
    });
}

fn emit_deserialize_named_fields_from_map(
    b: &mut Builder,
    cp: &[TokenTree],
    fields: &[NamedField],
) {
    let m = Span::mixed_site();
    for f in fields {
        let raw_key = ident_raw_name(&f.ident);
        let primary_key = field_record_key(f);
        b.push(TokenTree::Ident(f.ident.clone()));
        b.punct(':', Spacing::Alone, f.span);
        b.group(Delimiter::Brace, f.span, |b| {
            b.ident("let", m);
            b.ident("__kikko_raw", m);
            b.punct('=', Spacing::Alone, m);
            b.core_path(&["clone", "Clone", "clone"], f.span);
            b.group(Delimiter::Parenthesis, f.span, |b| {
                if primary_key != raw_key && f.rename.is_none() {
                    b.core_path(&["option", "Option", "or_else"], f.span);
                    b.group(Delimiter::Parenthesis, f.span, |b| {
                        b.ident("__kikko_map", m);
                        b.punct('.', Spacing::Alone, f.span);
                        b.ident("get", f.span);
                        b.group(Delimiter::Parenthesis, f.span, |b| {
                            b.str_lit(&primary_key, f.span);
                        });
                        b.punct(',', Spacing::Alone, f.span);
                        b.punct('|', Spacing::Joint, m);
                        b.punct('|', Spacing::Alone, m);
                        b.ident("__kikko_map", m);
                        b.punct('.', Spacing::Alone, f.span);
                        b.ident("get", f.span);
                        b.group(Delimiter::Parenthesis, f.span, |b| {
                            b.str_lit(&raw_key, f.span);
                        });
                    });
                } else {
                    b.ident("__kikko_map", m);
                    b.punct('.', Spacing::Alone, f.span);
                    b.ident("get", f.span);
                    b.group(Delimiter::Parenthesis, f.span, |b| {
                        b.str_lit(&primary_key, f.span);
                    });
                }
                b.punct('?', Spacing::Alone, f.span);
            });
            b.punct(';', Spacing::Alone, f.span);
            b.priv_path(cp, &["Inject", "deserialize_bounded"], f.span);
            b.group(Delimiter::Parenthesis, f.span, |b| {
                b.ident("__kikko_raw", m);
                b.punct(',', Spacing::Alone, m);
                b.ident("__kikko_depth", m);
                b.punct('-', Spacing::Alone, m);
                b.usize_lit(1, m);
            });
            b.punct('?', Spacing::Alone, f.span);
        });
        b.punct(',', Spacing::Alone, f.span);
    }
}

fn emit_deserialize_named_struct(
    b: &mut Builder,
    cp: &[TokenTree],
    ty_ident: &Ident,
    fields: &[NamedField],
) {
    let m = Span::mixed_site();
    b.ident("match", m);
    b.ident("__kikko_param", m);
    b.group(Delimiter::Brace, m, |b| {
        // Data::Record(__kikko_map) => Some(Ty { ... })
        b.priv_path(cp, &["Data", "Record"], m);
        b.group(Delimiter::Parenthesis, m, |b| {
            if fields.is_empty() {
                b.ident("_", m);
            } else {
                b.ident("__kikko_map", m);
            }
        });
        b.fat_arrow(m);
        b.group(Delimiter::Brace, m, |b| {
            b.core_path(&["option", "Option", "Some"], m);
            b.group(Delimiter::Parenthesis, m, |b| {
                b.push(TokenTree::Ident(ty_ident.clone()));
                b.group(Delimiter::Brace, m, |b| {
                    emit_deserialize_named_fields_from_map(b, cp, fields);
                });
            });
        });

        // Data::Tuple(__kikko_elems) => ...
        b.priv_path(cp, &["Data", "Tuple"], m);
        b.group(Delimiter::Parenthesis, m, |b| {
            b.ident("__kikko_elems", m);
        });
        b.fat_arrow(m);
        b.group(Delimiter::Brace, m, |b| {
            b.ident("if", m);
            b.ident("__kikko_elems", m);
            b.punct('.', Spacing::Alone, m);
            b.ident("len", m);
            b.group(Delimiter::Parenthesis, m, |_| {});
            b.neq(m);
            b.usize_lit(fields.len(), m);
            b.group(Delimiter::Brace, m, |b| {
                b.ident("return", m);
                b.core_path(&["option", "Option", "None"], m);
                b.punct(';', Spacing::Alone, m);
            });
            if !fields.is_empty() {
                b.ident("let", m);
                b.ident("mut", m);
                b.ident("__kikko_it", m);
                b.punct('=', Spacing::Alone, m);
                b.core_path(&["iter", "IntoIterator", "into_iter"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.ident("__kikko_elems", m);
                    b.punct('.', Spacing::Alone, m);
                    b.ident("into_vec", m);
                    b.group(Delimiter::Parenthesis, m, |_| {});
                });
                b.punct(';', Spacing::Alone, m);
            }
            b.core_path(&["option", "Option", "Some"], m);
            b.group(Delimiter::Parenthesis, m, |b| {
                b.push(TokenTree::Ident(ty_ident.clone()));
                b.group(Delimiter::Brace, m, |b| {
                    for f in fields {
                        b.push(TokenTree::Ident(f.ident.clone()));
                        b.punct(':', Spacing::Alone, f.span);
                        b.priv_path(cp, &["Inject", "deserialize_bounded"], f.span);
                        b.group(Delimiter::Parenthesis, f.span, |b| {
                            b.core_path(&["iter", "Iterator", "next"], m);
                            b.group(Delimiter::Parenthesis, m, |b| {
                                b.punct('&', Spacing::Alone, m);
                                b.ident("mut", m);
                                b.ident("__kikko_it", m);
                            });
                            b.punct('?', Spacing::Alone, m);
                            b.punct(',', Spacing::Alone, m);
                            b.ident("__kikko_depth", m);
                            b.punct('-', Spacing::Alone, m);
                            b.usize_lit(1, m);
                        });
                        b.punct('?', Spacing::Alone, f.span);
                        b.punct(',', Spacing::Alone, f.span);
                    }
                });
            });
        });

        b.ident("_", m);
        b.fat_arrow(m);
        b.core_path(&["option", "Option", "None"], m);
        b.punct(',', Spacing::Alone, m);
    });
}

fn emit_deserialize_variant_arm(
    b: &mut Builder,
    cp: &[TokenTree],
    ty_ident: &Ident,
    v: &ParsedVariant,
) {
    let m = Span::mixed_site();
    let vspan = v.span;
    let default_name = ident_raw_name(&v.ident);
    let kebab_name = pascal_to_title_kebab(&default_name);

    if let Some(ref custom) = v.explicit_name {
        b.str_lit(custom, vspan);
    } else if kebab_name != default_name {
        b.str_lit(&default_name, vspan);
        b.punct('|', Spacing::Alone, vspan);
        b.str_lit(&kebab_name, vspan);
    } else {
        b.str_lit(&default_name, vspan);
    }
    b.fat_arrow(vspan);

    match &v.fields {
        ParsedFields::Unit => {
            b.group(Delimiter::Brace, vspan, |b| {
                b.ident("if", m);
                b.ident("__kikko_inner", m);
                b.eq_eq(m);
                b.priv_path(cp, &["Data", "Unit"], m);
                b.group(Delimiter::Brace, m, |b| {
                    b.core_path(&["option", "Option", "Some"], m);
                    b.group(Delimiter::Parenthesis, vspan, |b| {
                        b.push(TokenTree::Ident(ty_ident.clone()));
                        b.colon2(vspan);
                        b.push(TokenTree::Ident(v.ident.clone()));
                    });
                });
                b.ident("else", m);
                b.group(Delimiter::Brace, m, |b| {
                    b.core_path(&["option", "Option", "None"], m);
                });
            });
        }
        ParsedFields::Unnamed(fields) => {
            if fields.is_empty() {
                b.group(Delimiter::Brace, vspan, |b| {
                    b.ident("if", m);
                    b.ident("__kikko_inner", m);
                    b.eq_eq(m);
                    b.priv_path(cp, &["Data", "Unit"], m);
                    b.group(Delimiter::Brace, m, |b| {
                        b.core_path(&["option", "Option", "Some"], m);
                        b.group(Delimiter::Parenthesis, vspan, |b| {
                            b.push(TokenTree::Ident(ty_ident.clone()));
                            b.colon2(vspan);
                            b.push(TokenTree::Ident(v.ident.clone()));
                            b.group(Delimiter::Parenthesis, vspan, |_| {});
                        });
                    });
                    b.ident("else", m);
                    b.group(Delimiter::Brace, m, |b| {
                        b.core_path(&["option", "Option", "None"], m);
                    });
                });
            } else if fields.len() == 1 {
                let fspan = fields[0].span;
                b.core_path(&["option", "Option", "map"], m);
                b.group(Delimiter::Parenthesis, fspan, |b| {
                    b.priv_path(cp, &["Inject", "deserialize_bounded"], fspan);
                    b.group(Delimiter::Parenthesis, fspan, |b| {
                        b.ident("__kikko_inner", m);
                        b.punct(',', Spacing::Alone, m);
                        b.ident("__kikko_depth", m);
                        b.punct('-', Spacing::Alone, m);
                        b.usize_lit(1, m);
                    });
                    b.punct(',', Spacing::Alone, fspan);
                    b.push(TokenTree::Ident(ty_ident.clone()));
                    b.colon2(vspan);
                    b.push(TokenTree::Ident(v.ident.clone()));
                });
            } else {
                b.ident("match", m);
                b.ident("__kikko_inner", m);
                b.group(Delimiter::Brace, vspan, |b| {
                    b.priv_path(cp, &["Data", "Tuple"], m);
                    b.group(Delimiter::Parenthesis, m, |b| {
                        b.ident("__kikko_elems", m);
                    });
                    b.ident("if", m);
                    b.ident("__kikko_elems", m);
                    b.punct('.', Spacing::Alone, m);
                    b.ident("len", m);
                    b.group(Delimiter::Parenthesis, m, |_| {});
                    b.eq_eq(m);
                    b.usize_lit(fields.len(), m);
                    b.fat_arrow(m);
                    b.group(Delimiter::Brace, vspan, |b| {
                        b.ident("let", m);
                        b.ident("mut", m);
                        b.ident("__kikko_it", m);
                        b.punct('=', Spacing::Alone, m);
                        b.core_path(&["iter", "IntoIterator", "into_iter"], m);
                        b.group(Delimiter::Parenthesis, m, |b| {
                            b.ident("__kikko_elems", m);
                            b.punct('.', Spacing::Alone, m);
                            b.ident("into_vec", m);
                            b.group(Delimiter::Parenthesis, m, |_| {});
                        });
                        b.punct(';', Spacing::Alone, m);

                        b.core_path(&["option", "Option", "Some"], m);
                        b.group(Delimiter::Parenthesis, vspan, |b| {
                            b.push(TokenTree::Ident(ty_ident.clone()));
                            b.colon2(vspan);
                            b.push(TokenTree::Ident(v.ident.clone()));
                            b.group(Delimiter::Parenthesis, vspan, |b| {
                                for f in fields {
                                    b.priv_path(cp, &["Inject", "deserialize_bounded"], f.span);
                                    b.group(Delimiter::Parenthesis, f.span, |b| {
                                        b.core_path(&["iter", "Iterator", "next"], m);
                                        b.group(Delimiter::Parenthesis, m, |b| {
                                            b.punct('&', Spacing::Alone, m);
                                            b.ident("mut", m);
                                            b.ident("__kikko_it", m);
                                        });
                                        b.punct('?', Spacing::Alone, m);
                                        b.punct(',', Spacing::Alone, m);
                                        b.ident("__kikko_depth", m);
                                        b.punct('-', Spacing::Alone, m);
                                        b.usize_lit(1, m);
                                    });
                                    b.punct('?', Spacing::Alone, f.span);
                                    b.punct(',', Spacing::Alone, f.span);
                                }
                            });
                        });
                    });
                    b.ident("_", m);
                    b.fat_arrow(m);
                    b.core_path(&["option", "Option", "None"], m);
                    b.punct(',', Spacing::Alone, m);
                });
            }
        }
        ParsedFields::Named(fields) => {
            b.ident("match", m);
            b.ident("__kikko_inner", m);
            b.group(Delimiter::Brace, vspan, |b| {
                b.priv_path(cp, &["Data", "Record"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    if fields.is_empty() {
                        b.ident("_", m);
                    } else {
                        b.ident("__kikko_map", m);
                    }
                });
                b.fat_arrow(m);
                b.group(Delimiter::Brace, vspan, |b| {
                    b.core_path(&["option", "Option", "Some"], m);
                    b.group(Delimiter::Parenthesis, vspan, |b| {
                        b.push(TokenTree::Ident(ty_ident.clone()));
                        b.colon2(vspan);
                        b.push(TokenTree::Ident(v.ident.clone()));
                        b.group(Delimiter::Brace, vspan, |b| {
                            emit_deserialize_named_fields_from_map(b, cp, fields);
                        });
                    });
                });
                b.ident("_", m);
                b.fat_arrow(m);
                b.core_path(&["option", "Option", "None"], m);
                b.punct(',', Spacing::Alone, m);
            });
        }
    }
    b.punct(',', Spacing::Alone, m);
}

fn emit_ty_for_type(b: &mut Builder, cp: &[TokenTree], fty: &[TokenTree], fspan: Span) {
    b.punct('<', Spacing::Alone, fspan);
    b.extend(fty);
    b.ident("as", fspan);
    b.priv_path(cp, &["Inject"], fspan);
    b.punct('>', Spacing::Alone, fspan);
    b.colon2(fspan);
    b.ident("ty", fspan);
    b.group(Delimiter::Parenthesis, fspan, |_| {});
}

fn emit_ty_body(b: &mut Builder, input: &DeriveInput) {
    let m = Span::mixed_site();
    let cp = &input.crate_path;

    if let Some(ref nominal) = input.nominal_name {
        let nspan = input.ident.span();
        if input.generics.type_param_names.is_empty() {
            b.priv_path(cp, &["Ty", "Named"], m);
            b.group(Delimiter::Parenthesis, m, |b| {
                b.priv_path(cp, &["String", "from"], nspan);
                b.group(Delimiter::Parenthesis, nspan, |b| {
                    b.str_lit(nominal, nspan);
                });
                b.punct(',', Spacing::Alone, m);
                b.priv_path(cp, &["Vec", "new"], m);
                b.group(Delimiter::Parenthesis, m, |_| {});
            });
        } else {
            b.ident("let", m);
            b.ident("mut", m);
            b.ident("__kikko_args", m);
            b.punct('=', Spacing::Alone, m);
            b.priv_path(cp, &["Vec", "with_capacity"], m);
            b.group(Delimiter::Parenthesis, m, |b| {
                b.usize_lit(input.generics.type_param_names.len(), m);
            });
            b.punct(';', Spacing::Alone, m);
            for pname in &input.generics.type_param_names {
                let ptok = [TokenTree::Ident(Ident::new(pname, nspan))];
                b.ident("__kikko_args", m);
                b.punct('.', Spacing::Alone, nspan);
                b.ident("push", nspan);
                b.group(Delimiter::Parenthesis, nspan, |b| {
                    emit_ty_for_type(b, cp, &ptok, nspan);
                });
                b.punct(';', Spacing::Alone, nspan);
            }
            b.priv_path(cp, &["Ty", "Named"], m);
            b.group(Delimiter::Parenthesis, m, |b| {
                b.priv_path(cp, &["String", "from"], nspan);
                b.group(Delimiter::Parenthesis, nspan, |b| {
                    b.str_lit(nominal, nspan);
                });
                b.punct(',', Spacing::Alone, m);
                b.ident("__kikko_args", m);
            });
        }
        return;
    }

    match &input.data {
        ParsedData::Struct(ParsedFields::Unit) => {
            b.priv_path(cp, &["Ty", "Unit"], m);
        }
        ParsedData::Struct(ParsedFields::Unnamed(fields)) => {
            if fields.is_empty() {
                b.priv_path(cp, &["Ty", "Unit"], m);
            } else if fields.len() == 1 {
                emit_ty_for_type(b, cp, &fields[0].ty, fields[0].span);
            } else {
                b.ident("let", m);
                b.ident("mut", m);
                b.ident("__kikko_elems", m);
                b.punct('=', Spacing::Alone, m);
                b.priv_path(cp, &["Vec", "with_capacity"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.usize_lit(fields.len(), m);
                });
                b.punct(';', Spacing::Alone, m);
                for f in fields {
                    b.ident("__kikko_elems", m);
                    b.punct('.', Spacing::Alone, f.span);
                    b.ident("push", f.span);
                    b.group(Delimiter::Parenthesis, f.span, |b| {
                        emit_ty_for_type(b, cp, &f.ty, f.span);
                    });
                    b.punct(';', Spacing::Alone, f.span);
                }
                b.priv_path(cp, &["Ty", "Tuple"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.ident("__kikko_elems", m);
                });
            }
        }
        ParsedData::Struct(ParsedFields::Named(fields)) => {
            if fields.is_empty() {
                b.priv_path(cp, &["Ty", "Record"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.priv_path(cp, &["FieldRow", "from_fields"], m);
                    b.group(Delimiter::Parenthesis, m, |b| {
                        b.priv_path(cp, &["BTreeMap", "new"], m);
                        b.group(Delimiter::Parenthesis, m, |_| {});
                        b.punct(',', Spacing::Alone, m);
                        b.core_path(&["option", "Option", "None"], m);
                    });
                });
            } else {
                b.ident("let", m);
                b.ident("mut", m);
                b.ident("__kikko_fields", m);
                b.punct('=', Spacing::Alone, m);
                b.priv_path(cp, &["BTreeMap", "new"], m);
                b.group(Delimiter::Parenthesis, m, |_| {});
                b.punct(';', Spacing::Alone, m);
                for f in fields {
                    let key = field_record_key(f);
                    b.ident("__kikko_fields", m);
                    b.punct('.', Spacing::Alone, f.span);
                    b.ident("insert", f.span);
                    b.group(Delimiter::Parenthesis, f.span, |b| {
                        b.priv_path(cp, &["String", "from"], f.span);
                        b.group(Delimiter::Parenthesis, f.span, |b| {
                            b.str_lit(&key, f.span);
                        });
                        b.punct(',', Spacing::Alone, f.span);
                        emit_ty_for_type(b, cp, &f.ty, f.span);
                    });
                    b.punct(';', Spacing::Alone, f.span);
                }
                b.priv_path(cp, &["Ty", "Record"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.priv_path(cp, &["FieldRow", "from_fields"], m);
                    b.group(Delimiter::Parenthesis, m, |b| {
                        b.ident("__kikko_fields", m);
                        b.punct(',', Spacing::Alone, m);
                        b.core_path(&["option", "Option", "None"], m);
                    });
                });
            }
        }
        ParsedData::Enum(variants) => {
            if variants.is_empty() {
                b.priv_path(cp, &["Ty", "Variant"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.priv_path(cp, &["FieldRow", "from_fields"], m);
                    b.group(Delimiter::Parenthesis, m, |b| {
                        b.priv_path(cp, &["BTreeMap", "new"], m);
                        b.group(Delimiter::Parenthesis, m, |_| {});
                        b.punct(',', Spacing::Alone, m);
                        b.core_path(&["option", "Option", "Some"], m);
                        b.group(Delimiter::Parenthesis, m, |b| {
                            b.priv_path(cp, &["RowVarId"], m);
                            b.group(Delimiter::Parenthesis, m, |b| {
                                b.usize_lit(0, m);
                            });
                        });
                    });
                });
                return;
            }
            b.ident("let", m);
            b.ident("mut", m);
            b.ident("__kikko_variants", m);
            b.punct('=', Spacing::Alone, m);
            b.priv_path(cp, &["BTreeMap", "new"], m);
            b.group(Delimiter::Parenthesis, m, |_| {});
            b.punct(';', Spacing::Alone, m);
            for v in variants {
                let ser_name = variant_ser_name(v);
                let vspan = v.span;
                match &v.fields {
                    ParsedFields::Unit => {
                        b.ident("__kikko_variants", m);
                        b.punct('.', Spacing::Alone, vspan);
                        b.ident("insert", vspan);
                        b.group(Delimiter::Parenthesis, vspan, |b| {
                            b.priv_path(cp, &["String", "from"], vspan);
                            b.group(Delimiter::Parenthesis, vspan, |b| {
                                b.str_lit(&ser_name, vspan);
                            });
                            b.punct(',', Spacing::Alone, vspan);
                            b.priv_path(cp, &["Ty", "Unit"], vspan);
                        });
                        b.punct(';', Spacing::Alone, vspan);
                    }
                    ParsedFields::Unnamed(fields) => {
                        if fields.is_empty() {
                            b.ident("__kikko_variants", m);
                            b.punct('.', Spacing::Alone, vspan);
                            b.ident("insert", vspan);
                            b.group(Delimiter::Parenthesis, vspan, |b| {
                                b.priv_path(cp, &["String", "from"], vspan);
                                b.group(Delimiter::Parenthesis, vspan, |b| {
                                    b.str_lit(&ser_name, vspan);
                                });
                                b.punct(',', Spacing::Alone, vspan);
                                b.priv_path(cp, &["Ty", "Unit"], vspan);
                            });
                            b.punct(';', Spacing::Alone, vspan);
                        } else if fields.len() == 1 {
                            b.ident("__kikko_variants", m);
                            b.punct('.', Spacing::Alone, vspan);
                            b.ident("insert", vspan);
                            b.group(Delimiter::Parenthesis, vspan, |b| {
                                b.priv_path(cp, &["String", "from"], vspan);
                                b.group(Delimiter::Parenthesis, vspan, |b| {
                                    b.str_lit(&ser_name, vspan);
                                });
                                b.punct(',', Spacing::Alone, vspan);
                                emit_ty_for_type(b, cp, &fields[0].ty, fields[0].span);
                            });
                            b.punct(';', Spacing::Alone, vspan);
                        } else {
                            b.group(Delimiter::Brace, vspan, |b| {
                                b.ident("let", m);
                                b.ident("mut", m);
                                b.ident("__kikko_elems", m);
                                b.punct('=', Spacing::Alone, m);
                                b.priv_path(cp, &["Vec", "with_capacity"], m);
                                b.group(Delimiter::Parenthesis, m, |b| {
                                    b.usize_lit(fields.len(), m);
                                });
                                b.punct(';', Spacing::Alone, m);
                                for f in fields {
                                    b.ident("__kikko_elems", m);
                                    b.punct('.', Spacing::Alone, f.span);
                                    b.ident("push", f.span);
                                    b.group(Delimiter::Parenthesis, f.span, |b| {
                                        emit_ty_for_type(b, cp, &f.ty, f.span);
                                    });
                                    b.punct(';', Spacing::Alone, f.span);
                                }
                                b.ident("__kikko_variants", m);
                                b.punct('.', Spacing::Alone, vspan);
                                b.ident("insert", vspan);
                                b.group(Delimiter::Parenthesis, vspan, |b| {
                                    b.priv_path(cp, &["String", "from"], vspan);
                                    b.group(Delimiter::Parenthesis, vspan, |b| {
                                        b.str_lit(&ser_name, vspan);
                                    });
                                    b.punct(',', Spacing::Alone, vspan);
                                    b.priv_path(cp, &["Ty", "Tuple"], vspan);
                                    b.group(Delimiter::Parenthesis, vspan, |b| {
                                        b.ident("__kikko_elems", m);
                                    });
                                });
                                b.punct(';', Spacing::Alone, vspan);
                            });
                        }
                    }
                    ParsedFields::Named(fields) => {
                        b.group(Delimiter::Brace, vspan, |b| {
                            if fields.is_empty() {
                                b.ident("__kikko_variants", m);
                                b.punct('.', Spacing::Alone, vspan);
                                b.ident("insert", vspan);
                                b.group(Delimiter::Parenthesis, vspan, |b| {
                                    b.priv_path(cp, &["String", "from"], vspan);
                                    b.group(Delimiter::Parenthesis, vspan, |b| {
                                        b.str_lit(&ser_name, vspan);
                                    });
                                    b.punct(',', Spacing::Alone, vspan);
                                    b.priv_path(cp, &["Ty", "Record"], vspan);
                                    b.group(Delimiter::Parenthesis, vspan, |b| {
                                        b.priv_path(cp, &["FieldRow", "from_fields"], vspan);
                                        b.group(Delimiter::Parenthesis, vspan, |b| {
                                            b.priv_path(cp, &["BTreeMap", "new"], vspan);
                                            b.group(Delimiter::Parenthesis, vspan, |_| {});
                                            b.punct(',', Spacing::Alone, m);
                                            b.core_path(&["option", "Option", "None"], m);
                                        });
                                    });
                                });
                                b.punct(';', Spacing::Alone, vspan);
                            } else {
                                b.ident("let", m);
                                b.ident("mut", m);
                                b.ident("__kikko_rec_fields", m);
                                b.punct('=', Spacing::Alone, m);
                                b.priv_path(cp, &["BTreeMap", "new"], m);
                                b.group(Delimiter::Parenthesis, m, |_| {});
                                b.punct(';', Spacing::Alone, m);
                                for f in fields {
                                    let key = field_record_key(f);
                                    b.ident("__kikko_rec_fields", m);
                                    b.punct('.', Spacing::Alone, f.span);
                                    b.ident("insert", f.span);
                                    b.group(Delimiter::Parenthesis, f.span, |b| {
                                        b.priv_path(cp, &["String", "from"], f.span);
                                        b.group(Delimiter::Parenthesis, f.span, |b| {
                                            b.str_lit(&key, f.span);
                                        });
                                        b.punct(',', Spacing::Alone, f.span);
                                        emit_ty_for_type(b, cp, &f.ty, f.span);
                                    });
                                    b.punct(';', Spacing::Alone, f.span);
                                }
                                b.ident("__kikko_variants", m);
                                b.punct('.', Spacing::Alone, vspan);
                                b.ident("insert", vspan);
                                b.group(Delimiter::Parenthesis, vspan, |b| {
                                    b.priv_path(cp, &["String", "from"], vspan);
                                    b.group(Delimiter::Parenthesis, vspan, |b| {
                                        b.str_lit(&ser_name, vspan);
                                    });
                                    b.punct(',', Spacing::Alone, vspan);
                                    b.priv_path(cp, &["Ty", "Record"], vspan);
                                    b.group(Delimiter::Parenthesis, vspan, |b| {
                                        b.priv_path(cp, &["FieldRow", "from_fields"], vspan);
                                        b.group(Delimiter::Parenthesis, vspan, |b| {
                                            b.ident("__kikko_rec_fields", m);
                                            b.punct(',', Spacing::Alone, m);
                                            b.core_path(&["option", "Option", "None"], m);
                                        });
                                    });
                                });
                                b.punct(';', Spacing::Alone, vspan);
                            }
                        });
                    }
                }
            }
            b.priv_path(cp, &["Ty", "Variant"], m);
            b.group(Delimiter::Parenthesis, m, |b| {
                b.priv_path(cp, &["FieldRow", "from_fields"], m);
                b.group(Delimiter::Parenthesis, m, |b| {
                    b.ident("__kikko_variants", m);
                    b.punct(',', Spacing::Alone, m);
                    b.core_path(&["option", "Option", "Some"], m);
                    b.group(Delimiter::Parenthesis, m, |b| {
                        b.priv_path(cp, &["RowVarId"], m);
                        b.group(Delimiter::Parenthesis, m, |b| {
                            b.usize_lit(0, m);
                        });
                    });
                });
            });
        }
    }
}
