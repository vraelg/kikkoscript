use proc_macro::{Delimiter, Ident, Literal, Spacing, Span, TokenStream, TokenTree};

use crate::{spanned_punct, MacroError};

pub(crate) struct DeriveInput {
    pub(crate) ident: Ident,
    pub(crate) crate_path: Vec<TokenTree>,
    pub(crate) nominal_name: Option<String>,
    pub(crate) effect_name: Option<String>,
    pub(crate) generics: ParsedGenerics,
    pub(crate) data: ParsedData,
}

pub(crate) struct ParsedGenerics {
    /// Tokens inside `impl<...>` (defaults stripped, bounds preserved).
    pub(crate) impl_params: Vec<TokenTree>,
    /// Tokens inside `Type<...>` (parameter names / lifetimes only).
    pub(crate) ty_args: Vec<TokenTree>,
    /// Existing user `where` predicates (without the leading `where` keyword).
    pub(crate) where_predicates: Vec<TokenTree>,
    /// Names of generic type parameters declared on the item.
    pub(crate) type_param_names: Vec<String>,
}

pub(crate) enum ParsedData {
    Struct(ParsedFields),
    Enum(Vec<ParsedVariant>),
}

pub(crate) enum ParsedFields {
    Unit,
    Unnamed(Vec<UnnamedField>),
    Named(Vec<NamedField>),
}

pub(crate) struct UnnamedField {
    pub(crate) span: Span,
    pub(crate) ty: Vec<TokenTree>,
}

pub(crate) struct NamedField {
    pub(crate) ident: Ident,
    pub(crate) span: Span,
    pub(crate) ty: Vec<TokenTree>,
    pub(crate) rename: Option<String>,
}

pub(crate) struct ParsedVariant {
    pub(crate) ident: Ident,
    pub(crate) span: Span,
    pub(crate) explicit_name: Option<String>,
    pub(crate) fields: ParsedFields,
}

struct Cursor {
    tokens: Vec<TokenTree>,
    pos: usize,
}

impl Cursor {
    fn new(stream: TokenStream) -> Self {
        Self {
            tokens: stream.into_iter().collect(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<&TokenTree> {
        self.tokens.get(self.pos)
    }

    fn peek_n(&self, offset: usize) -> Option<&TokenTree> {
        self.tokens.get(self.pos + offset)
    }

    fn next(&mut self) -> Option<TokenTree> {
        if self.pos < self.tokens.len() {
            let tok = self.tokens[self.pos].clone();
            self.pos += 1;
            Some(tok)
        } else {
            None
        }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.tokens.len()
    }

    fn is_punct(&self, ch: char) -> bool {
        matches!(self.peek(), Some(TokenTree::Punct(p)) if p.as_char() == ch)
    }

    fn is_ident(&self, name: &str) -> bool {
        matches!(self.peek(), Some(TokenTree::Ident(id)) if id.to_string() == name)
    }

    fn current_span(&self) -> Span {
        self.peek()
            .or_else(|| self.tokens.last())
            .map(TokenTree::span)
            .unwrap_or_else(Span::call_site)
    }
}

struct AttrItem {
    name: String,
    span: Span,
    body: Vec<TokenTree>,
}

fn parse_outer_attrs(cur: &mut Cursor) -> Result<Vec<AttrItem>, MacroError> {
    let mut attrs = Vec::new();
    while cur.is_punct('#') {
        let hash_span = cur.next().unwrap().span();
        // Skip inner attributes (`#![...]`) if ever encountered, though derive inputs only carry outer attrs.
        if cur.is_punct('!') {
            let _ = cur.next();
        }
        let Some(TokenTree::Group(group)) = cur.next() else {
            return Err(MacroError::new(
                hash_span,
                "Expected `[...]` attribute group after `#`",
            ));
        };
        if group.delimiter() != Delimiter::Bracket {
            return Err(MacroError::new(
                group.span(),
                "Expected `[...]` attribute group after `#`",
            ));
        }
        let inner: Vec<TokenTree> = group.stream().into_iter().collect();
        if let Some(TokenTree::Ident(id)) = inner.first() {
            attrs.push(AttrItem {
                name: id.to_string(),
                span: id.span(),
                body: inner[1..].to_vec(),
            });
        }
    }
    Ok(attrs)
}

fn skip_visibility(cur: &mut Cursor) {
    if cur.is_ident("pub") {
        let _ = cur.next();
        if matches!(cur.peek(), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
        {
            let _ = cur.next();
        }
    }
}

pub(crate) fn parse_derive_input(
    input: TokenStream,
    allow_effect_attr: bool,
) -> Result<DeriveInput, MacroError> {
    let mut cur = Cursor::new(input);
    let attrs = parse_outer_attrs(&mut cur)?;
    let container = parse_container_attrs(&attrs, allow_effect_attr)?;

    skip_visibility(&mut cur);

    let Some(TokenTree::Ident(kw)) = cur.next() else {
        return Err(MacroError::new(
            cur.current_span(),
            "Expected `struct` or `enum` item",
        ));
    };
    let kw_str = kw.to_string();
    if kw_str == "union" {
        return Err(MacroError::new(
            kw.span(),
            "`#[derive(Inject)]` / `#[derive(Effect)]` do not support Rust `union` types",
        ));
    }
    if kw_str != "struct" && kw_str != "enum" {
        return Err(MacroError::new(
            kw.span(),
            format!(
                "`#[derive(Inject)]` / `#[derive(Effect)]` only support `struct` and `enum`, found `{}`",
                kw_str
            ),
        ));
    }

    let Some(TokenTree::Ident(ident)) = cur.next() else {
        return Err(MacroError::new(
            cur.current_span(),
            "Expected type identifier after `struct` or `enum`",
        ));
    };

    let mut generics = parse_generics(&mut cur)?;

    let data = if kw_str == "struct" {
        if cur.is_ident("where") {
            generics.where_predicates = parse_where_clause(&mut cur)?;
        }
        match cur.peek() {
            Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => {
                let TokenTree::Group(group) = cur.next().unwrap() else {
                    unreachable!()
                };
                ParsedData::Struct(ParsedFields::Named(parse_named_fields(group.stream())?))
            }
            Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
                let TokenTree::Group(group) = cur.next().unwrap() else {
                    unreachable!()
                };
                let fields = parse_unnamed_fields(group.stream())?;
                if cur.is_ident("where") {
                    generics.where_predicates = parse_where_clause(&mut cur)?;
                }
                if cur.is_punct(';') {
                    let _ = cur.next();
                }
                ParsedData::Struct(ParsedFields::Unnamed(fields))
            }
            Some(TokenTree::Punct(p)) if p.as_char() == ';' => {
                let _ = cur.next();
                ParsedData::Struct(ParsedFields::Unit)
            }
            _ => {
                return Err(MacroError::new(
                    cur.current_span(),
                    "Expected struct body `{ ... }`, `( ... )`, or `;`",
                ));
            }
        }
    } else {
        if cur.is_ident("where") {
            generics.where_predicates = parse_where_clause(&mut cur)?;
        }
        let Some(TokenTree::Group(group)) = cur.next() else {
            return Err(MacroError::new(
                cur.current_span(),
                "Expected enum body `{ ... }`",
            ));
        };
        if group.delimiter() != Delimiter::Brace {
            return Err(MacroError::new(
                group.span(),
                "Expected enum body `{ ... }`",
            ));
        }
        ParsedData::Enum(parse_enum_variants(group.stream())?)
    };

    Ok(DeriveInput {
        ident,
        crate_path: container.crate_path,
        nominal_name: container.nominal_name,
        effect_name: container.effect_name,
        generics,
        data,
    })
}

struct ContainerAttrs {
    crate_path: Vec<TokenTree>,
    nominal_name: Option<String>,
    effect_name: Option<String>,
}

fn default_crate_path() -> Vec<TokenTree> {
    let span = Span::mixed_site();
    vec![
        spanned_punct(':', Spacing::Joint, span),
        spanned_punct(':', Spacing::Alone, span),
        TokenTree::Ident(Ident::new("kikkoscript", span)),
    ]
}

fn is_valid_nominal_type_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_ascii_uppercase() {
        return false;
    }
    let mut prev_hyphen = false;
    for ch in chars {
        if ch == '-' {
            if prev_hyphen {
                return false;
            }
            prev_hyphen = true;
        } else if ch.is_ascii_alphanumeric() || ch == '_' {
            prev_hyphen = false;
        } else {
            return false;
        }
    }
    !prev_hyphen
}

fn parse_container_attrs(
    attrs: &[AttrItem],
    allow_effect_attr: bool,
) -> Result<ContainerAttrs, MacroError> {
    let mut crate_path: Option<Vec<TokenTree>> = None;
    let mut nominal_name: Option<String> = None;
    let mut effect_name: Option<String> = None;

    for attr in attrs {
        if attr.name == "inject" {
            let entries = parse_attr_paren_entries(attr, "inject")?;
            if entries.is_empty() {
                return Err(MacroError::new(
                    attr.span,
                    "Expected `#[inject(crate = path::to::crate)]` or `#[inject(nominal = \"Type-Name\")]`",
                ));
            }
            for (key_ident, val_tokens) in entries {
                let key = key_ident.to_string();
                match key.as_str() {
                    "crate" => {
                        if crate_path.is_some() {
                            return Err(MacroError::new(
                                key_ident.span(),
                                "Duplicate `crate` option in `#[inject(...)]`",
                            ));
                        }
                        crate_path = Some(parse_crate_path_value(&val_tokens, key_ident.span())?);
                    }
                    "nominal" => {
                        if nominal_name.is_some() {
                            return Err(MacroError::new(
                                key_ident.span(),
                                "Duplicate `nominal` option in `#[inject(...)]`",
                            ));
                        }
                        let s = parse_string_value(&val_tokens, key_ident.span(), "inject(nominal)")?;
                        if !is_valid_nominal_type_name(&s) {
                            return Err(MacroError::new(
                                val_tokens[0].span(),
                                format!(
                                    "Invalid KikkoScript nominal type name `{}` in `#[inject(nominal = \"...\")]` (expected Title-Kebab identifier starting with an uppercase ASCII letter)",
                                    s
                                ),
                            ));
                        }
                        nominal_name = Some(s);
                    }
                    other => {
                        return Err(MacroError::new(
                            key_ident.span(),
                            format!(
                                "Unknown `#[inject(...)]` option `{}` on container (supported: `crate`, `nominal`)",
                                other
                            ),
                        ));
                    }
                }
            }
        } else if attr.name == "effect" {
            if !allow_effect_attr {
                return Err(MacroError::new(
                    attr.span,
                    "`#[effect(...)]` is only valid with `#[derive(Effect)]`",
                ));
            }
            let entries = parse_attr_paren_entries(attr, "effect")?;
            if entries.is_empty() {
                return Err(MacroError::new(
                    attr.span,
                    "Expected `#[effect(name = \"Effect-Name\")]`",
                ));
            }
            for (key_ident, val_tokens) in entries {
                let key = key_ident.to_string();
                match key.as_str() {
                    "name" => {
                        if effect_name.is_some() {
                            return Err(MacroError::new(
                                key_ident.span(),
                                "Duplicate `name` option in `#[effect(...)]`",
                            ));
                        }
                        let s = parse_string_value(&val_tokens, key_ident.span(), "effect(name)")?;
                        if s.is_empty() {
                            return Err(MacroError::new(
                                val_tokens[0].span(),
                                "`#[effect(name = \"...\")]` must not be empty",
                            ));
                        }
                        effect_name = Some(s);
                    }
                    other => {
                        return Err(MacroError::new(
                            key_ident.span(),
                            format!(
                                "Unknown `#[effect(...)]` option `{}` (supported: `name`)",
                                other
                            ),
                        ));
                    }
                }
            }
        }
    }

    Ok(ContainerAttrs {
        crate_path: crate_path.unwrap_or_else(default_crate_path),
        nominal_name,
        effect_name,
    })
}

fn parse_variant_attrs(attrs: &[AttrItem]) -> Result<Option<String>, MacroError> {
    let mut explicit_name: Option<String> = None;
    for attr in attrs {
        if attr.name == "effect" {
            return Err(MacroError::new(
                attr.span,
                "`#[effect(...)]` is only valid on the container struct or enum",
            ));
        }
        if attr.name != "inject" {
            continue;
        }
        let entries = parse_attr_paren_entries(attr, "inject")?;
        if entries.is_empty() {
            return Err(MacroError::new(
                attr.span,
                "Expected `#[inject(name = \"Variant-Name\")]`",
            ));
        }
        for (key_ident, val_tokens) in entries {
            let key = key_ident.to_string();
            match key.as_str() {
                "name" => {
                    if explicit_name.is_some() {
                        return Err(MacroError::new(
                            key_ident.span(),
                            "Duplicate `name` option in `#[inject(...)]`",
                        ));
                    }
                    let s = parse_string_value(&val_tokens, key_ident.span(), "inject(name)")?;
                    if s.is_empty() {
                        return Err(MacroError::new(
                            val_tokens[0].span(),
                            "`#[inject(name = \"...\")]` must not be empty",
                        ));
                    }
                    explicit_name = Some(s);
                }
                other => {
                    return Err(MacroError::new(
                        key_ident.span(),
                        format!(
                            "Unknown `#[inject(...)]` option `{}` on enum variant (supported: `name`)",
                            other
                        ),
                    ));
                }
            }
        }
    }
    Ok(explicit_name)
}

fn parse_named_field_attrs(attrs: &[AttrItem]) -> Result<Option<String>, MacroError> {
    let mut rename: Option<String> = None;
    for attr in attrs {
        if attr.name == "effect" {
            return Err(MacroError::new(
                attr.span,
                "`#[effect(...)]` is not supported on fields",
            ));
        }
        if attr.name != "inject" {
            continue;
        }
        let entries = parse_attr_paren_entries(attr, "inject")?;
        if entries.is_empty() {
            return Err(MacroError::new(
                attr.span,
                "Expected `#[inject(rename = \"field-key\")]`",
            ));
        }
        for (key_ident, val_tokens) in entries {
            let key = key_ident.to_string();
            match key.as_str() {
                "rename" => {
                    if rename.is_some() {
                        return Err(MacroError::new(
                            key_ident.span(),
                            "Duplicate `rename` option in `#[inject(...)]`",
                        ));
                    }
                    let s = parse_string_value(&val_tokens, key_ident.span(), "inject(rename)")?;
                    if s.is_empty() {
                        return Err(MacroError::new(
                            val_tokens[0].span(),
                            "`#[inject(rename = \"...\")]` must not be empty",
                        ));
                    }
                    rename = Some(s);
                }
                other => {
                    return Err(MacroError::new(
                        key_ident.span(),
                        format!(
                            "Unknown `#[inject(...)]` option `{}` on struct field (supported: `rename`)",
                            other
                        ),
                    ));
                }
            }
        }
    }
    Ok(rename)
}

fn reject_unnamed_field_attrs(attrs: &[AttrItem]) -> Result<(), MacroError> {
    for attr in attrs {
        if attr.name == "inject" || attr.name == "effect" {
            return Err(MacroError::new(
                attr.span,
                format!(
                    "`#[{}(...)]` is not supported on positional tuple fields",
                    attr.name
                ),
            ));
        }
    }
    Ok(())
}

/// Parses `(...)` inside `#[name(...)]` into a list of `(key_ident, value_tokens)`
/// pairs separated by commas, rejecting malformed forms like `#[inject]` or `#[inject = ...]`.
fn parse_attr_paren_entries(
    attr: &AttrItem,
    attr_name: &str,
) -> Result<Vec<(Ident, Vec<TokenTree>)>, MacroError> {
    if attr.body.len() != 1 {
        return Err(MacroError::new(
            attr.span,
            format!("Expected `#[{}(key = value)]`", attr_name),
        ));
    }
    let TokenTree::Group(group) = &attr.body[0] else {
        return Err(MacroError::new(
            attr.body[0].span(),
            format!("Expected parenthesized arguments `#[{}(...)]`", attr_name),
        ));
    };
    if group.delimiter() != Delimiter::Parenthesis {
        return Err(MacroError::new(
            group.span(),
            format!("Expected parenthesized arguments `#[{}(...)]`", attr_name),
        ));
    }

    let mut cur = Cursor::new(group.stream());
    let mut out = Vec::new();
    while !cur.is_eof() {
        let Some(TokenTree::Ident(key_ident)) = cur.next() else {
            return Err(MacroError::new(
                cur.current_span(),
                format!("Expected option name inside `#[{}(...)]`", attr_name),
            ));
        };
        if !cur.is_punct('=') {
            return Err(MacroError::new(
                cur.current_span(),
                format!(
                    "Expected `=` after `{}` inside `#[{}(...)]`",
                    key_ident, attr_name
                ),
            ));
        }
        let _ = cur.next(); // consume `=`
        let mut val = Vec::new();
        while !cur.is_eof() && !cur.is_punct(',') {
            val.push(cur.next().unwrap());
        }
        if val.is_empty() {
            return Err(MacroError::new(
                key_ident.span(),
                format!(
                    "Expected value after `{} =` inside `#[{}(...)]`",
                    key_ident, attr_name
                ),
            ));
        }
        out.push((key_ident, val));
        if cur.is_punct(',') {
            let _ = cur.next();
        }
    }
    Ok(out)
}

fn parse_string_value(
    tokens: &[TokenTree],
    key_span: Span,
    label: &str,
) -> Result<String, MacroError> {
    if tokens.len() != 1 {
        return Err(MacroError::new(
            tokens.get(1).map_or(key_span, TokenTree::span),
            format!("Expected a single string literal for `#[{} = \"...\"]`", label),
        ));
    }
    let TokenTree::Literal(lit) = &tokens[0] else {
        return Err(MacroError::new(
            tokens[0].span(),
            format!("Expected string literal for `#[{} = \"...\"]`", label),
        ));
    };
    parse_rust_string_literal(lit)
        .ok_or_else(|| MacroError::new(lit.span(), format!("Expected string literal for `#[{} = \"...\"]`", label)))
}

/// Parses `#[inject(crate = path::to::crate)]` or `#[inject(crate = "path::to::crate")]`.
fn parse_crate_path_value(
    tokens: &[TokenTree],
    key_span: Span,
) -> Result<Vec<TokenTree>, MacroError> {
    let path_tokens: Vec<TokenTree> = if tokens.len() == 1 {
        if let TokenTree::Literal(lit) = &tokens[0] {
            let raw = parse_rust_string_literal(lit).ok_or_else(|| {
                MacroError::new(
                    lit.span(),
                    "Expected crate path or string literal for `#[inject(crate = ...)]`",
                )
            })?;
            let parsed: TokenStream = raw.parse().map_err(|_| {
                MacroError::new(
                    lit.span(),
                    "Invalid Rust path in `#[inject(crate = \"...\")]`",
                )
            })?;
            parsed
                .into_iter()
                .map(|mut tt| {
                    tt.set_span(lit.span());
                    tt
                })
                .collect()
        } else {
            tokens.to_vec()
        }
    } else {
        tokens.to_vec()
    };

    validate_rust_path(&path_tokens, key_span)?;
    Ok(path_tokens)
}

fn validate_rust_path(tokens: &[TokenTree], fallback_span: Span) -> Result<(), MacroError> {
    if tokens.is_empty() {
        return Err(MacroError::new(
            fallback_span,
            "Expected non-empty Rust path for `#[inject(crate = ...)]`",
        ));
    }
    let mut i = 0;
    // Optional leading `::`
    if tokens.len() >= 2
        && matches!(&tokens[0], TokenTree::Punct(p) if p.as_char() == ':')
        && matches!(&tokens[1], TokenTree::Punct(p) if p.as_char() == ':')
    {
        i = 2;
    }
    let mut expect_ident = true;
    while i < tokens.len() {
        if expect_ident {
            match &tokens[i] {
                TokenTree::Ident(_) => {
                    i += 1;
                    expect_ident = false;
                }
                other => {
                    return Err(MacroError::new(
                        other.span(),
                        "Invalid Rust path in `#[inject(crate = ...)]`",
                    ));
                }
            }
        } else if i + 1 < tokens.len()
            && matches!(&tokens[i], TokenTree::Punct(p) if p.as_char() == ':')
            && matches!(&tokens[i + 1], TokenTree::Punct(p) if p.as_char() == ':')
        {
            i += 2;
            expect_ident = true;
        } else {
            return Err(MacroError::new(
                tokens[i].span(),
                "Invalid Rust path in `#[inject(crate = ...)]`",
            ));
        }
    }
    if expect_ident {
        return Err(MacroError::new(
            tokens.last().map_or(fallback_span, TokenTree::span),
            "Incomplete Rust path in `#[inject(crate = ...)]`",
        ));
    }
    Ok(())
}

/// Unescapes a Rust normal (`"..."`) or raw (`r"..."`, `r#"..."#`) string literal.
fn parse_rust_string_literal(lit: &Literal) -> Option<String> {
    let raw = lit.to_string();
    if let Some(after_r) = raw.strip_prefix('r') {
        let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
        let rest = &after_r[hashes..];
        let body = rest.strip_prefix('"')?;
        let mut end = body.len();
        for _ in 0..hashes {
            if end == 0 || body.as_bytes()[end - 1] != b'#' {
                return None;
            }
            end -= 1;
        }
        if end == 0 || body.as_bytes()[end - 1] != b'"' {
            return None;
        }
        return Some(body[..end - 1].to_string());
    }
    let inner = raw.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next()? {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '\\' => out.push('\\'),
            '0' => out.push('\0'),
            '\'' => out.push('\''),
            '"' => out.push('"'),
            '\n' => {
                while chars.peek().is_some_and(|ch| ch.is_whitespace()) {
                    chars.next();
                }
            }
            'x' => {
                let h1 = chars.next()?;
                let h2 = chars.next()?;
                let hex = format!("{}{}", h1, h2);
                let byte = u8::from_str_radix(&hex, 16).ok()?;
                out.push(byte as char);
            }
            'u' => {
                if chars.next()? != '{' {
                    return None;
                }
                let mut hex = String::new();
                loop {
                    let ch = chars.next()?;
                    if ch == '}' {
                        break;
                    }
                    if ch != '_' {
                        hex.push(ch);
                    }
                }
                let code = u32::from_str_radix(&hex, 16).ok()?;
                out.push(char::from_u32(code)?);
            }
            _ => return None,
        }
    }
    Some(out)
}

fn parse_generics(cur: &mut Cursor) -> Result<ParsedGenerics, MacroError> {
    if !cur.is_punct('<') {
        return Ok(ParsedGenerics {
            impl_params: Vec::new(),
            ty_args: Vec::new(),
            where_predicates: Vec::new(),
            type_param_names: Vec::new(),
        });
    }
    let open_span = cur.next().unwrap().span(); // consume `<`
    let mut raw_params: Vec<Vec<TokenTree>> = Vec::new();
    let mut current: Vec<TokenTree> = Vec::new();
    let mut depth = 1usize;

    let mut prev_was_dash = false;
    while let Some(tok) = cur.next() {
        let is_arrow = prev_was_dash && matches!(&tok, TokenTree::Punct(p) if p.as_char() == '>');
        prev_was_dash = matches!(
            &tok,
            TokenTree::Punct(p) if p.as_char() == '-' && p.spacing() == Spacing::Joint
        );
        match &tok {
            TokenTree::Punct(p) if p.as_char() == '<' => {
                depth += 1;
                current.push(tok);
            }
            TokenTree::Punct(p) if p.as_char() == '>' && !is_arrow => {
                depth -= 1;
                if depth == 0 {
                    if !current.is_empty() {
                        raw_params.push(current);
                    }
                    break;
                }
                current.push(tok);
            }
            TokenTree::Punct(p) if p.as_char() == ',' && depth == 1 => {
                if !current.is_empty() {
                    raw_params.push(core::mem::take(&mut current));
                }
            }
            _ => current.push(tok),
        }
    }
    if depth != 0 {
        return Err(MacroError::new(open_span, "Unclosed `<` in generic parameter list"));
    }

    let mut impl_params = Vec::new();
    let mut ty_args = Vec::new();
    let mut type_param_names = Vec::new();

    for (idx, param) in raw_params.into_iter().enumerate() {
        if idx > 0 {
            impl_params.push(spanned_punct(',', Spacing::Alone, Span::mixed_site()));
            ty_args.push(spanned_punct(',', Spacing::Alone, Span::mixed_site()));
        }
        // Strip leading attributes on generic params if present.
        let mut pcur = Cursor::new(param.into_iter().collect());
        let _ = parse_outer_attrs(&mut pcur)?;
        let rest: Vec<TokenTree> = pcur.tokens[pcur.pos..].to_vec();
        if rest.is_empty() {
            continue;
        }
        // Lifetime parameter: `'a` or `'a: 'b + 'c`
        if matches!(&rest[0], TokenTree::Punct(p) if p.as_char() == '\'') {
            impl_params.extend(rest.iter().cloned());
            if rest.len() >= 2 {
                ty_args.push(rest[0].clone());
                ty_args.push(rest[1].clone());
            }
            continue;
        }
        // Const generic: `const N: Ty [= default]`
        if matches!(&rest[0], TokenTree::Ident(id) if id.to_string() == "const") {
            let param_no_default = strip_generic_default(&rest);
            impl_params.extend(param_no_default);
            if let Some(name) = rest.get(1) {
                ty_args.push(name.clone());
            }
            continue;
        }
        // Type parameter: `T [: Bounds] [= default]`
        if let TokenTree::Ident(id) = &rest[0] {
            type_param_names.push(id.to_string());
            ty_args.push(rest[0].clone());
            impl_params.extend(strip_generic_default(&rest));
        }
    }

    Ok(ParsedGenerics {
        impl_params,
        ty_args,
        where_predicates: Vec::new(),
        type_param_names,
    })
}

/// Strips a top-level `= DefaultTy` suffix from a generic parameter's tokens.
fn strip_generic_default(tokens: &[TokenTree]) -> Vec<TokenTree> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut angle_depth = 0usize;
    let mut prev_was_dash = false;
    for tok in tokens {
        let is_arrow = prev_was_dash && matches!(tok, TokenTree::Punct(p) if p.as_char() == '>');
        prev_was_dash = matches!(
            tok,
            TokenTree::Punct(p) if p.as_char() == '-' && p.spacing() == Spacing::Joint
        );
        match tok {
            TokenTree::Punct(p) if p.as_char() == '<' => {
                angle_depth += 1;
                out.push(tok.clone());
            }
            TokenTree::Punct(p) if p.as_char() == '>' && !is_arrow => {
                angle_depth = angle_depth.saturating_sub(1);
                out.push(tok.clone());
            }
            TokenTree::Punct(p) if p.as_char() == '=' && angle_depth == 0 => {
                break;
            }
            _ => out.push(tok.clone()),
        }
    }
    out
}

fn parse_where_clause(cur: &mut Cursor) -> Result<Vec<TokenTree>, MacroError> {
    let _ = cur.next(); // consume `where`
    let mut out = Vec::new();
    let mut angle_depth = 0usize;
    let mut prev_was_dash = false;
    while let Some(tok) = cur.peek() {
        if angle_depth == 0 {
            if matches!(tok, TokenTree::Punct(p) if p.as_char() == ';') {
                break;
            }
            if matches!(tok, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace) {
                break;
            }
        }
        let tok = cur.next().unwrap();
        let is_arrow = prev_was_dash && matches!(&tok, TokenTree::Punct(p) if p.as_char() == '>');
        prev_was_dash = matches!(
            &tok,
            TokenTree::Punct(p) if p.as_char() == '-' && p.spacing() == Spacing::Joint
        );
        match &tok {
            TokenTree::Punct(p) if p.as_char() == '<' => angle_depth += 1,
            TokenTree::Punct(p) if p.as_char() == '>' && !is_arrow => {
                angle_depth = angle_depth.saturating_sub(1);
            }
            _ => {}
        }
        out.push(tok);
    }
    // Trim trailing comma if any.
    if matches!(out.last(), Some(TokenTree::Punct(p)) if p.as_char() == ',') {
        out.pop();
    }
    Ok(out)
}

fn parse_named_fields(stream: TokenStream) -> Result<Vec<NamedField>, MacroError> {
    let mut cur = Cursor::new(stream);
    let mut fields = Vec::new();
    while !cur.is_eof() {
        let attrs = parse_outer_attrs(&mut cur)?;
        let rename = parse_named_field_attrs(&attrs)?;
        skip_visibility(&mut cur);
        let Some(TokenTree::Ident(ident)) = cur.next() else {
            return Err(MacroError::new(
                cur.current_span(),
                "Expected field identifier in named struct or variant",
            ));
        };
        let span = ident.span();
        if !cur.is_punct(':') {
            return Err(MacroError::new(
                cur.current_span(),
                format!("Expected `:` after field `{}`", ident),
            ));
        }
        let _ = cur.next(); // consume `:`
        let ty = parse_type_until_comma(&mut cur)?;
        if ty.is_empty() {
            return Err(MacroError::new(
                span,
                format!("Expected type for field `{}`", ident),
            ));
        }
        fields.push(NamedField {
            ident,
            span,
            ty,
            rename,
        });
    }
    Ok(fields)
}

fn parse_unnamed_fields(stream: TokenStream) -> Result<Vec<UnnamedField>, MacroError> {
    let mut cur = Cursor::new(stream);
    let mut fields = Vec::new();
    while !cur.is_eof() {
        let attrs = parse_outer_attrs(&mut cur)?;
        reject_unnamed_field_attrs(&attrs)?;
        skip_visibility(&mut cur);
        let span = cur.current_span();
        let ty = parse_type_until_comma(&mut cur)?;
        if ty.is_empty() {
            return Err(MacroError::new(span, "Expected type in tuple field"));
        }
        fields.push(UnnamedField { span, ty });
    }
    Ok(fields)
}

fn parse_type_until_comma(cur: &mut Cursor) -> Result<Vec<TokenTree>, MacroError> {
    let mut ty = Vec::new();
    let mut angle_depth = 0usize;
    while let Some(tok) = cur.next() {
        match &tok {
            TokenTree::Punct(p) if p.as_char() == '<' => {
                angle_depth += 1;
                ty.push(tok);
            }
            TokenTree::Punct(p) if p.as_char() == '>' => {
                // Handle `->` in `fn(...) -> R` without decrementing angle_depth.
                let is_arrow = matches!(ty.last(), Some(TokenTree::Punct(prev)) if prev.as_char() == '-');
                if !is_arrow {
                    angle_depth = angle_depth.saturating_sub(1);
                }
                ty.push(tok);
            }
            TokenTree::Punct(p) if p.as_char() == ',' && angle_depth == 0 => {
                break;
            }
            _ => ty.push(tok),
        }
    }
    Ok(ty)
}

fn parse_enum_variants(stream: TokenStream) -> Result<Vec<ParsedVariant>, MacroError> {
    let mut cur = Cursor::new(stream);
    let mut variants = Vec::new();
    while !cur.is_eof() {
        let attrs = parse_outer_attrs(&mut cur)?;
        let explicit_name = parse_variant_attrs(&attrs)?;
        let Some(TokenTree::Ident(ident)) = cur.next() else {
            return Err(MacroError::new(
                cur.current_span(),
                "Expected enum variant identifier",
            ));
        };
        let span = ident.span();
        let fields = match cur.peek() {
            Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => {
                let TokenTree::Group(group) = cur.next().unwrap() else {
                    unreachable!()
                };
                ParsedFields::Named(parse_named_fields(group.stream())?)
            }
            Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
                let TokenTree::Group(group) = cur.next().unwrap() else {
                    unreachable!()
                };
                ParsedFields::Unnamed(parse_unnamed_fields(group.stream())?)
            }
            _ => ParsedFields::Unit,
        };
        // Skip optional `= discriminant` expression until top-level `,` or EOF.
        if cur.is_punct('=') {
            let _ = cur.next();
            while let Some(tok) = cur.peek() {
                if matches!(tok, TokenTree::Punct(p) if p.as_char() == ',') {
                    break;
                }
                let _ = cur.next();
            }
        }
        if cur.is_punct(',') {
            let _ = cur.next();
        } else if !cur.is_eof() && cur.peek_n(0).is_some() {
            return Err(MacroError::new(
                cur.current_span(),
                "Expected `,` between enum variants",
            ));
        }
        variants.push(ParsedVariant {
            ident,
            span,
            explicit_name,
            fields,
        });
    }
    Ok(variants)
}

pub(crate) fn ident_raw_name(ident: &Ident) -> String {
    let s = ident.to_string();
    s.strip_prefix("r#").unwrap_or(&s).to_string()
}

pub(crate) fn pascal_to_title_kebab(s: &str) -> String {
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

/// Returns `true` if any identifier inside `ty_tokens` (recursing through
/// groups) matches one of `type_param_names`.
pub(crate) fn ty_mentions_any_param(ty_tokens: &[TokenTree], type_param_names: &[String]) -> bool {
    if type_param_names.is_empty() {
        return false;
    }
    for tok in ty_tokens {
        match tok {
            TokenTree::Ident(id) => {
                let s = id.to_string();
                if type_param_names.iter().any(|p| p == &s) {
                    return true;
                }
            }
            TokenTree::Group(g) => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                if ty_mentions_any_param(&inner, type_param_names) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}
