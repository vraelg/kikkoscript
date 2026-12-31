use crate::{
    common::{
        Builtin,
        FieldRow, Scheme, Ty,
    },
    compat::*,
    compiler::Unifier,
    construct::symbol::UniqueSymbol,
    doctest::extract_kk_doc_blocks,
};

use super::{
    CompletionEntry, CompletionKind, DocumentSymbolInfo, DocumentSymbolKind, SignatureEntry,
};

/// Built-in conditions and standard restarts cataloged for LSP hover and
/// completion. Entries are `(name, kind, payload_sig, doc_summary)`.
const BUILTIN_CONDITION_DOCS: &[(&str, CompletionKind, &str, &str)] = &[
    (
        ":std/contract-failed",
        CompletionKind::Condition,
        ":std/contract-failed (Contract-Fail { contract :: String, value :: a })",
        "Raised when a `where` boundary contract fails. Offers restart `:use-value`.",
    ),
    (
        ":std/empty-list",
        CompletionKind::Condition,
        ":std/empty-list (Op-Cond { op :: String, message :: String })",
        "Raised by `first` or `rest` on an empty list `[]`. Offers restart `:use-value`.",
    ),
    (
        ":std/index-out-of-bounds",
        CompletionKind::Condition,
        ":std/index-out-of-bounds (Index-Cond { index :: Int, message :: String })",
        "Raised by `nth`, `bytes-set`, or `f64-set` when an index is out of bounds. `nth` offers restart `:use-value`.",
    ),
    (
        ":std/unwrap-none",
        CompletionKind::Condition,
        ":std/unwrap-none (Cond-Msg { message :: String })",
        "Raised by `unwrap None`. Offers restart `:use-value`.",
    ),
    (
        ":std/unwrap-err",
        CompletionKind::Condition,
        ":std/unwrap-err (Unwrap-Err-Cond { error :: e, message :: String })",
        "Raised by `unwrap (Err reason)`. Offers restart `:use-value`.",
    ),
    (
        ":std/assertion-failed",
        CompletionKind::Condition,
        ":std/assertion-failed (Cond-Msg { message :: String } | Assert-Eq-Cond { message :: String, actual :: a, expected :: b })",
        "Raised by `assert`, `assert-eq`, or `assert-raises` on test failure. Offers restart `:continue`.",
    ),
    (
        ":std/zero-div",
        CompletionKind::Condition,
        ":std/zero-div { dividend :: a, divisor :: a, op :: String, message :: String }",
        "Raised on division or remainder by zero (`/`, `mod`, `rem`, `div-euclid`, `rem-euclid`, `u64-div`, `u64-rem`), `rat n 0`, or `0.0 ** -n`.",
    ),
    (
        ":std/arithmetic-overflow",
        CompletionKind::Condition,
        ":std/arithmetic-overflow { op :: String, message :: String }",
        "Raised when signed 64-bit `Int` or exact `Rat` arithmetic overflows (`+`, `-`, `*`, `/`, `mod`, `rem`, `**`, unary `-`, `abs`, `div-euclid`, `rem-euclid`, `rat-num`, `rat-den`).",
    ),
    (
        ":std/invalid-float",
        CompletionKind::Condition,
        ":std/invalid-float { op :: String, message :: String }",
        "Raised by `floor`, `ceil`, `round`, or `float-to-int` on NaN, Infinity, or out-of-range floats.",
    ),
    (
        ":std/invalid-utf8-boundary",
        CompletionKind::Condition,
        ":std/invalid-utf8-boundary (Byte-Slice-Cond { start :: Int, end :: Int, byte-len :: Int, message :: String })",
        "Raised by `str-byte-slice` when byte bounds are out of range or split a multi-byte UTF-8 scalar. Offers restart `:use-value`.",
    ),
    (
        ":std/invalid-byte",
        CompletionKind::Condition,
        ":std/invalid-byte { op :: String, message :: String }",
        "Raised by `bytes-from-list`, `bytes-set`, or `bytes-push` for integers outside `0..=255`.",
    ),
    (
        ":std/invalid-range",
        CompletionKind::Condition,
        ":std/invalid-range { op :: String, message :: String }",
        "Raised by `bytes-write-u32-be` when an integer is outside `0..=4294967295`.",
    ),
    (
        ":std/invalid-length",
        CompletionKind::Condition,
        ":std/invalid-length { op :: String, message :: String }",
        "Raised by `f64-zeros` on negative or oversized length.",
    ),
    (
        ":std/length-mismatch",
        CompletionKind::Condition,
        ":std/length-mismatch { op :: String, message :: String }",
        "Raised by `bytes-xor`, `f64-dot`, or `f64-add` when operand lengths differ.",
    ),
    (
        ":std/match-fail",
        CompletionKind::Condition,
        ":std/match-fail { message :: String }",
        "Raised when a refutable pattern match fails at runtime.",
    ),
    (
        ":std/missing-field",
        CompletionKind::Condition,
        ":std/missing-field { field :: String, message :: String }",
        "Raised when a record projection encounters a missing field at runtime.",
    ),
    (
        ":std/grammar-error",
        CompletionKind::Condition,
        ":std/grammar-error { op :: String, message :: String }",
        "Raised by `grammar-parse*` on a missing rule name or exceeded rule recursion depth.",
    ),
    (
        ":std/grammar-left-recursion",
        CompletionKind::Condition,
        ":std/grammar-left-recursion { op :: String, message :: String }",
        "Raised by `grammar-parse*` when a grammar contains a left-recursive rule cycle.",
    ),
    (
        ":std/scope-deadlock",
        CompletionKind::Condition,
        ":std/scope-deadlock (Cond-Msg { message :: String })",
        "Raised by `std.concurrency.scope` when all runnable tasks are blocked on mutual `await` or empty queues.",
    ),
    (
        ":std/scope-aborted",
        CompletionKind::Condition,
        ":std/scope-aborted (Cond-Msg { message :: String })",
        "Raised inside `std.concurrency.scope` when a sibling task aborts.",
    ),
    (
        ":std/task-cancelled",
        CompletionKind::Condition,
        ":std/task-cancelled ()",
        "Raised when awaiting a cancelled task or when all branches of `race` are cancelled.",
    ),
    (
        ":std/queue-closed",
        CompletionKind::Condition,
        ":std/queue-closed (Cond-Msg { message :: String })",
        "Raised when calling `q.send` on a closed `std.concurrency.make-queue`.",
    ),
    (
        ":std/race-empty",
        CompletionKind::Condition,
        ":std/race-empty (Cond-Msg { message :: String })",
        "Raised by `std.concurrency.race-all` when invoked with an empty branch list.",
    ),
    (
        ":std/supervisor-intensity-exceeded",
        CompletionKind::Condition,
        ":std/supervisor-intensity-exceeded (Cond-Msg { message :: String })",
        "Raised by `std.supervisor.supervise-strict` when child restarts exceed the configured sliding-window intensity limit.",
    ),
    (
        ":use-value",
        CompletionKind::Restart,
        ":use-value replacement",
        "Standard keyword restart offered by `where` contracts, `first`, `rest`, `nth`, `str-byte-slice`, and `unwrap` to substitute a recovery value without unwinding.",
    ),
    (
        ":skip",
        CompletionKind::Restart,
        ":skip ()",
        "Standard keyword restart convention to skip a failing item and continue.",
    ),
    (
        ":continue",
        CompletionKind::Restart,
        ":continue ()",
        "Standard keyword restart offered by `assert` and `assert-eq` to continue past a failing check.",
    ),
];

/// Returns formatted Markdown hover documentation for a built-in condition or
/// standard restart keyword (`:std/contract-failed`, `:std/empty-list`,
/// `:use-value`, etc.).
pub fn builtin_condition_hover(name: &str) -> Option<String> {
    BUILTIN_CONDITION_DOCS.iter().find_map(|(n, kind, sig, doc)| {
        if *n == name {
            let tag = match kind {
                CompletionKind::Restart => "standard restart",
                _ => "built-in condition",
            };
            Some(format!("```kk\n{}\n```\n\n*{}*: {}", sig, tag, doc))
        } else {
            None
        }
    })
}

/// Returns static completion candidates for built-in conditions, restarts,
/// keywords, and VM primitives (used even when a document fails to parse).
pub fn static_completion_entries() -> Vec<CompletionEntry> {
    let mut out = Vec::new();
    for &(name, kind, sig, doc) in BUILTIN_CONDITION_DOCS {
        out.push(CompletionEntry {
            label: name.to_string(),
            kind,
            detail: Some(sig.to_string()),
            documentation: Some(format!("```kk\n{}\n```\n\n{}", sig, doc)),
        });
    }
    for spec in Builtin::public_specs() {
        let sig = Unifier::builtin_signature(spec.builtin);
        out.push(CompletionEntry {
            label: spec.name.to_string(),
            kind: CompletionKind::Function,
            detail: Some(sig.clone()),
            documentation: Some(format!(
                "```kk\n{} :: {}\n```\n\nBuilt-in VM primitive.",
                spec.name, sig
            )),
        });
    }
    for kw in [
        "true", "false", "if", "else", "match", "type", "record", "opaque", "trait",
        "impl", "for", "where", "effect", "can", "on-restart", "on-raise", "on-warn", "on-effect",
        "handle", "handler", "restart", "raise", "warn", "defer", "do", "end", "module", "use", "as",
        "@pub", "mut", "macro", "quote", "grammar", "actions", "and", "or", "mod", "rem",
    ] {
        out.push(CompletionEntry {
            label: kw.to_string(),
            kind: CompletionKind::Keyword,
            detail: Some("keyword".to_string()),
            documentation: None,
        });
    }
    out
}

/// Returns static signature entries for built-in VM primitives, conditions, and
/// standard restarts.
pub fn static_signature_entries() -> Vec<SignatureEntry> {
    let mut out = Vec::new();
    for &(name, _, sig, doc) in BUILTIN_CONDITION_DOCS {
        out.push(SignatureEntry {
            name: name.to_string(),
            signature: sig.to_string(),
            documentation: Some(doc.to_string()),
        });
    }
    for spec in Builtin::public_specs() {
        out.push(SignatureEntry {
            name: spec.name.to_string(),
            signature: Unifier::builtin_signature(spec.builtin),
            documentation: Some("Built-in VM primitive.".to_string()),
        });
    }
    out
}

pub(super) fn is_synthetic_field_name(name: &str) -> bool {
    name.starts_with("__") || name.ends_with("#mh") || name.ends_with("#mod")
}

pub(crate) fn is_synthetic_sym_name(name: &str) -> bool {
    if is_synthetic_field_name(name) {
        return true;
    }
    if let Some((_, suffix)) = name.rsplit_once("#m") {
        !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
    } else {
        false
    }
}

pub(super) fn strip_synthetic_fields(root: &Ty) -> Ty {
    enum StripWork<'a> {
        Visit(&'a Ty),
        BuildRecord {
            keys: Vec<String>,
            tail: Option<crate::common::RowVarId>,
        },
        BuildVariant {
            keys: Vec<String>,
            tail: Option<crate::common::RowVarId>,
        },
        BuildFunction(crate::common::EffectRow),
        BuildTuple(usize),
        BuildList,
        BuildMap,
        BuildSet,
        BuildNamed(String, usize),
        BuildUnion(usize),
        BuildIntersection(usize),
        BuildNeg,
        BuildEffectHandle(crate::common::EffectTag),
    }

    let mut work: Vec<StripWork<'_>> = vec![StripWork::Visit(root)];
    let mut vals: Vec<Ty> = Vec::new();
    while let Some(item) = work.pop() {
        match item {
            StripWork::Visit(ty) => match ty {
                Ty::Record(row) => {
                    let mut cur = row;
                    let mut pairs: Vec<(&str, &Ty)> = Vec::new();
                    let tail = loop {
                        match cur {
                            FieldRow::Empty => break None,
                            FieldRow::Var(rv) => break Some(*rv),
                            FieldRow::Extend { label, ty, tail } => {
                                if !is_synthetic_field_name(label) {
                                    pairs.push((label.as_str(), ty));
                                }
                                cur = tail;
                            }
                        }
                    };
                    let keys: Vec<String> = pairs.iter().map(|(k, _)| (*k).to_string()).collect();
                    work.push(StripWork::BuildRecord { keys, tail });
                    for (_, v) in pairs.into_iter().rev() {
                        work.push(StripWork::Visit(v));
                    }
                }
                Ty::Variant(row) => {
                    let mut cur = row;
                    let mut pairs: Vec<(&str, &Ty)> = Vec::new();
                    let tail = loop {
                        match cur {
                            FieldRow::Empty => break None,
                            FieldRow::Var(rv) => break Some(*rv),
                            FieldRow::Extend { label, ty, tail } => {
                                pairs.push((label.as_str(), ty));
                                cur = tail;
                            }
                        }
                    };
                    let keys: Vec<String> = pairs.iter().map(|(k, _)| (*k).to_string()).collect();
                    work.push(StripWork::BuildVariant { keys, tail });
                    for (_, v) in pairs.into_iter().rev() {
                        work.push(StripWork::Visit(v));
                    }
                }
                Ty::Function { arg, ret, effect } => {
                    work.push(StripWork::BuildFunction(effect.clone()));
                    work.push(StripWork::Visit(ret));
                    work.push(StripWork::Visit(arg));
                }
                Ty::Tuple(xs) => {
                    work.push(StripWork::BuildTuple(xs.len()));
                    for x in xs.iter().rev() {
                        work.push(StripWork::Visit(x));
                    }
                }
                Ty::List(inner) => {
                    work.push(StripWork::BuildList);
                    work.push(StripWork::Visit(inner));
                }
                Ty::Map(k, v) => {
                    work.push(StripWork::BuildMap);
                    work.push(StripWork::Visit(v));
                    work.push(StripWork::Visit(k));
                }
                Ty::Set(inner) => {
                    work.push(StripWork::BuildSet);
                    work.push(StripWork::Visit(inner));
                }
                Ty::Named(name, args) => {
                    work.push(StripWork::BuildNamed(name.clone(), args.len()));
                    for a in args.iter().rev() {
                        work.push(StripWork::Visit(a));
                    }
                }
                Ty::Union(xs) => {
                    work.push(StripWork::BuildUnion(xs.len()));
                    for x in xs.iter().rev() {
                        work.push(StripWork::Visit(x));
                    }
                }
                Ty::Intersection(xs) => {
                    work.push(StripWork::BuildIntersection(xs.len()));
                    for x in xs.iter().rev() {
                        work.push(StripWork::Visit(x));
                    }
                }
                Ty::Neg(inner) => {
                    work.push(StripWork::BuildNeg);
                    work.push(StripWork::Visit(inner));
                }
                Ty::EffectHandle { tag, arg, ret } => {
                    work.push(StripWork::BuildEffectHandle(tag.clone()));
                    work.push(StripWork::Visit(ret));
                    work.push(StripWork::Visit(arg));
                }
                other => vals.push(other.clone()),
            },
            StripWork::BuildRecord { keys, tail } => {
                let start = vals.len().saturating_sub(keys.len());
                let field_vals = vals.drain(start..);
                let mut cleaned = BTreeMap::new();
                for (k, v) in keys.into_iter().zip(field_vals) {
                    cleaned.entry(k).or_insert(v);
                }
                vals.push(Ty::Record(FieldRow::from_fields(cleaned, tail)));
            }
            StripWork::BuildVariant { keys, tail } => {
                let start = vals.len().saturating_sub(keys.len());
                let field_vals = vals.drain(start..);
                let mut cleaned = BTreeMap::new();
                for (k, v) in keys.into_iter().zip(field_vals) {
                    cleaned.entry(k).or_insert(v);
                }
                vals.push(Ty::Variant(FieldRow::from_fields(cleaned, tail)));
            }
            StripWork::BuildFunction(effect) => {
                let ret = vals.pop().unwrap_or(Ty::Unit);
                let arg = vals.pop().unwrap_or(Ty::Unit);
                vals.push(Ty::Function {
                    arg: Box::new(arg),
                    ret: Box::new(ret),
                    effect,
                });
            }
            StripWork::BuildTuple(n) => {
                let start = vals.len().saturating_sub(n);
                let xs: Vec<Ty> = vals.drain(start..).collect();
                vals.push(Ty::Tuple(xs));
            }
            StripWork::BuildList => {
                let inner = vals.pop().unwrap_or(Ty::Unit);
                vals.push(Ty::List(Box::new(inner)));
            }
            StripWork::BuildMap => {
                let v = vals.pop().unwrap_or(Ty::Unit);
                let k = vals.pop().unwrap_or(Ty::Unit);
                vals.push(Ty::Map(Box::new(k), Box::new(v)));
            }
            StripWork::BuildSet => {
                let inner = vals.pop().unwrap_or(Ty::Unit);
                vals.push(Ty::Set(Box::new(inner)));
            }
            StripWork::BuildNamed(name, n) => {
                let start = vals.len().saturating_sub(n);
                let args: Vec<Ty> = vals.drain(start..).collect();
                vals.push(Ty::Named(name, args));
            }
            StripWork::BuildUnion(n) => {
                let start = vals.len().saturating_sub(n);
                let xs: Vec<Ty> = vals.drain(start..).collect();
                vals.push(Ty::Union(xs));
            }
            StripWork::BuildIntersection(n) => {
                let start = vals.len().saturating_sub(n);
                let xs: Vec<Ty> = vals.drain(start..).collect();
                vals.push(Ty::Intersection(xs));
            }
            StripWork::BuildNeg => {
                let inner = vals.pop().unwrap_or(Ty::Unit);
                vals.push(Ty::Neg(Box::new(inner)));
            }
            StripWork::BuildEffectHandle(tag) => {
                let ret = vals.pop().unwrap_or(Ty::Unit);
                let arg = vals.pop().unwrap_or(Ty::Unit);
                vals.push(Ty::EffectHandle {
                    tag,
                    arg: Box::new(arg),
                    ret: Box::new(ret),
                });
            }
        }
    }
    vals.pop().unwrap_or_else(|| root.clone())
}

fn clean_user_scheme(scheme: &Scheme) -> Scheme {
    let mut cleaned = scheme.clone();
    cleaned.ty = strip_synthetic_fields(&scheme.ty);
    for (_, elem_ty) in &mut cleaned.homogeneous_rows {
        *elem_ty = strip_synthetic_fields(elem_ty);
    }
    for (_, rc) in &mut cleaned.record_constraints {
        let filtered: BTreeMap<String, Ty> = rc
            .fields
            .iter()
            .filter(|(k, _)| !is_synthetic_field_name(k))
            .map(|(k, v)| (k.clone(), strip_synthetic_fields(v)))
            .collect();
        rc.fields = filtered;
        if let Some(ref mut h) = rc.homogeneous {
            *h = strip_synthetic_fields(h);
        }
    }
    cleaned
}

pub(super) fn format_user_scheme(scheme: &Scheme) -> String {
    clean_user_scheme(scheme).to_string()
}

pub(super) fn format_user_scheme_capped(scheme: &Scheme, max_bytes: usize) -> String {
    clean_user_scheme(scheme).format_capped(max_bytes)
}

pub(super) fn format_user_inferred(inferred: &crate::common::InferredType) -> String {
    crate::common::InferredType {
        scheme: clean_user_scheme(&inferred.scheme),
        effects: inferred.effects.clone(),
    }
    .to_string()
}

pub(super) fn format_sig_hover(name: &str, detail: &str, doc: Option<&str>) -> String {
    let header = if detail == "macro"
        || detail.starts_with("type ")
        || detail.starts_with("opaque type ")
        || detail.starts_with("record ")
        || detail.starts_with("opaque record ")
        || detail.starts_with("trait ")
        || detail.starts_with("effect ")
    {
        if detail == "macro" {
            format!("```kk\nmacro {}\n```", name)
        } else {
            format!("```kk\n{}\n```", detail)
        }
    } else {
        format!("```kk\n{} :: {}\n```", name, detail)
    };
    match doc {
        Some(d) if !d.is_empty() => format!("{}\n\n{}", header, d),
        _ => header,
    }
}

pub(super) fn build_completion_entries(
    doc_symbols: &[DocumentSymbolInfo],
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &super::symbols::DefIndex,
    prelude_iface: Option<&crate::compiler::interface::ModuleInterface>,
    std_mods: &[(
        crate::prelude::StdMod,
        Arc<crate::compiler::interface::CompiledModule>,
    )],
) -> Vec<CompletionEntry> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::new();

    for sym in doc_symbols {
        if !is_synthetic_sym_name(&sym.name) && seen.insert(sym.name.clone()) {
            let kind = match sym.kind {
                DocumentSymbolKind::Function | DocumentSymbolKind::Macro => CompletionKind::Function,
                DocumentSymbolKind::Type | DocumentSymbolKind::Trait => CompletionKind::Type,
                _ => CompletionKind::Variable,
            };
            let documentation = match (&sym.detail, &sym.doc) {
                (Some(d), doc) => Some(format_sig_hover(&sym.name, d, doc.as_deref())),
                (None, Some(doc)) => Some(doc.clone()),
                (None, None) => None,
            };
            out.push(CompletionEntry {
                label: sym.name.clone(),
                kind,
                detail: sym.detail.clone(),
                documentation,
            });
        }
    }

    // Active-document declared and `use`-imported types, traits, and constructors.
    let mut active_types: Vec<(&String, &str, Option<&str>)> = index
        .type_defs
        .iter()
        .filter(|(name, _)| !is_synthetic_sym_name(name))
        .map(|(name, (_, _, detail, doc, _))| (name, detail.as_str(), doc.as_deref()))
        .collect();
    active_types.sort_by(|a, b| a.0.cmp(b.0));
    for (name, detail, doc) in active_types {
        if seen.insert(name.clone()) {
            out.push(CompletionEntry {
                label: name.clone(),
                kind: CompletionKind::Type,
                detail: Some(detail.to_string()),
                documentation: Some(format_sig_hover(name, detail, doc)),
            });
        }
    }

    let mut active_traits: Vec<(&String, &str, Option<&str>)> = index
        .trait_defs
        .iter()
        .filter(|(name, _)| !is_synthetic_sym_name(name))
        .map(|(name, (_, _, detail, doc))| (name, detail.as_str(), doc.as_deref()))
        .collect();
    active_traits.sort_by(|a, b| a.0.cmp(b.0));
    for (name, detail, doc) in active_traits {
        if seen.insert(name.clone()) {
            out.push(CompletionEntry {
                label: name.clone(),
                kind: CompletionKind::Type,
                detail: Some(detail.to_string()),
                documentation: Some(format_sig_hover(name, detail, doc)),
            });
        }
    }

    let mut active_ctors: Vec<(&String, &str, Option<&str>)> = index
        .ctor_defs
        .iter()
        .filter(|(name, _)| !is_synthetic_sym_name(name))
        .map(|(name, (_, _, detail, doc))| (name, detail.as_str(), doc.as_deref()))
        .collect();
    active_ctors.sort_by(|a, b| a.0.cmp(b.0));
    for (name, detail, doc) in active_ctors {
        if seen.insert(name.clone()) {
            let kind = if detail.contains("->") {
                CompletionKind::Function
            } else {
                CompletionKind::Variable
            };
            out.push(CompletionEntry {
                label: name.clone(),
                kind,
                detail: Some(detail.to_string()),
                documentation: Some(format_sig_hover(name, detail, doc)),
            });
        }
    }

    // Active-document inferred bindings (defined or `use`-imported in this file,
    // top-level `std.*` effects, and `std`, excluding sibling module symbols).
    let mut named_schemes: Vec<(&String, &Scheme)> = names
        .iter()
        .filter_map(|(id, name)| {
            if is_synthetic_sym_name(name)
                || index.sibling_mod_syms.contains(id)
                || (!index.sym_defs.contains_key(id)
                    && !index.std_top_level_syms.contains(id)
                    && name != "std")
            {
                None
            } else {
                schemes.get(id).map(|s| (name, s))
            }
        })
        .collect();
    named_schemes.sort_by(|a, b| a.0.cmp(b.0));
    for (name, scheme) in named_schemes {
        if seen.insert(name.clone()) {
            let ty_str = format_user_scheme(scheme);
            let kind = if ty_str.contains("->") {
                CompletionKind::Function
            } else {
                CompletionKind::Variable
            };
            out.push(CompletionEntry {
                label: name.clone(),
                kind,
                detail: Some(ty_str.clone()),
                documentation: Some(format!("```kk\n{} :: {}\n```", name, ty_str)),
            });
        }
    }

    // Top-level `std.*` effects/exports from already-loaded `std_mods` (ensures
    // `Write`, `Exit`, `Read-File`, `Par-Map`, `Term-Enter-Raw`, etc. appear in
    // single-file completions even before the user references them directly).
    for (_, std_mod) in std_mods {
        for (name, scheme) in &std_mod.interface.value_schemes {
            if name == "std" || is_synthetic_sym_name(name) {
                continue;
            }
            if seen.insert(name.clone()) {
                let ty_str = format_user_scheme(scheme);
                let kind = if ty_str.contains("->") {
                    CompletionKind::Function
                } else {
                    CompletionKind::Variable
                };
                out.push(CompletionEntry {
                    label: name.clone(),
                    kind,
                    detail: Some(ty_str.clone()),
                    documentation: Some(format!("```kk\n{} :: {}\n```", name, ty_str)),
                });
            }
        }
    }

    // Standard prelude exports from the already-compiled `PreludeSnapshot`
    // interface (always available even when not yet referenced in the document).
    if let Some(prelude_iface) = prelude_iface {
        for (name, scheme) in &prelude_iface.value_schemes {
            if is_synthetic_sym_name(name) {
                continue;
            }
            if seen.insert(name.clone()) {
                let ty_str = format_user_scheme(scheme);
                let kind = if ty_str.contains("->") {
                    CompletionKind::Function
                } else {
                    CompletionKind::Variable
                };
                out.push(CompletionEntry {
                    label: name.clone(),
                    kind,
                    detail: Some(ty_str.clone()),
                    documentation: Some(format!("```kk\n{} :: {}\n```", name, ty_str)),
                });
            }
        }
    }

    for entry in static_completion_entries() {
        if seen.insert(entry.label.clone()) {
            out.push(entry);
        }
    }

    out
}

const MAX_QUALIFIED_ALIAS_SIGNATURES: usize = 256;
const MAX_SYMBOL_SIGNATURE_VISITS: usize = 4_096;
const MAX_QUALIFIED_SIGNATURE_BYTES: usize = 512 * 1024;

/// Registers one qualified callable signature (`"{prefix}.{name}"`) only when
/// its exact byte weight fits in `remaining_qualified_bytes`, debiting the
/// budget before allocating `format!` strings or cloning signature/doc text.
fn try_push_qualified_signature(
    prefix: &str,
    name: &str,
    detail: &str,
    doc: Option<&str>,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<SignatureEntry>,
    remaining_qualified_bytes: &mut usize,
) -> bool {
    let doc_len = doc.map_or(0, str::len);
    let full_name_len = prefix.len().saturating_add(1).saturating_add(name.len());
    let entry_bytes = core::mem::size_of::<SignatureEntry>()
        .saturating_add(full_name_len.saturating_mul(2))
        .saturating_add(detail.len())
        .saturating_add(doc_len);
    if entry_bytes > *remaining_qualified_bytes {
        return false;
    }
    *remaining_qualified_bytes -= entry_bytes;
    let full_name = format!("{}.{}", prefix, name);
    if !seen.contains(&full_name) {
        seen.insert(full_name.clone());
        out.push(SignatureEntry {
            name: full_name,
            signature: detail.to_string(),
            documentation: doc.map(str::to_string),
        });
    }
    true
}

fn push_symbol_signatures(
    prefix: Option<&str>,
    syms: &[DocumentSymbolInfo],
    seen: &mut BTreeSet<String>,
    out: &mut Vec<SignatureEntry>,
    remaining_alias_budget: &mut usize,
    remaining_visits: &mut usize,
    remaining_qualified_bytes: &mut usize,
) {
    for sym in syms {
        if *remaining_visits == 0 {
            return;
        }
        *remaining_visits -= 1;

        if is_synthetic_sym_name(&sym.name) {
            continue;
        }

        let is_callable = sym.detail.as_deref().is_some_and(|detail| match sym.kind {
            DocumentSymbolKind::Function => true,
            DocumentSymbolKind::Effect => !detail.starts_with("effect "),
            DocumentSymbolKind::Variable => detail.contains("->"),
            DocumentSymbolKind::Type
            | DocumentSymbolKind::Trait
            | DocumentSymbolKind::Module
            | DocumentSymbolKind::Macro => false,
        });

        match prefix {
            None => {
                // Keep top-level declarations unprojected under their local
                // binding names so doc comments attach to in-file callers.
                if is_callable {
                    if let Some(ref detail) = sym.detail {
                        if !seen.contains(&sym.name) {
                            seen.insert(sym.name.clone());
                            out.push(SignatureEntry {
                                name: sym.name.clone(),
                                signature: detail.clone(),
                                documentation: sym.doc.clone(),
                            });
                        }
                    }
                }
                if !sym.children.is_empty() {
                    let child_prefix = if sym.kind == DocumentSymbolKind::Module {
                        Some(sym.name.as_str())
                    } else {
                        None
                    };
                    push_symbol_signatures(
                        child_prefix,
                        &sym.children,
                        seen,
                        out,
                        remaining_alias_budget,
                        remaining_visits,
                        remaining_qualified_bytes,
                    );
                }
            }
            Some(p) => {
                if !sym.is_public {
                    continue;
                }
                if sym.exported_names.is_empty() {
                    if is_callable {
                        if let Some(ref detail) = sym.detail {
                            let _ = try_push_qualified_signature(
                                p,
                                &sym.name,
                                detail,
                                sym.doc.as_deref(),
                                seen,
                                out,
                                remaining_qualified_bytes,
                            );
                        }
                    }
                    if !sym.children.is_empty() {
                        if sym.kind == DocumentSymbolKind::Module {
                            let full_name_len =
                                p.len().saturating_add(1).saturating_add(sym.name.len());
                            if full_name_len <= *remaining_qualified_bytes {
                                *remaining_qualified_bytes -= full_name_len;
                                let nested_prefix = format!("{}.{}", p, sym.name);
                                push_symbol_signatures(
                                    Some(nested_prefix.as_str()),
                                    &sym.children,
                                    seen,
                                    out,
                                    remaining_alias_budget,
                                    remaining_visits,
                                    remaining_qualified_bytes,
                                );
                            }
                        } else {
                            push_symbol_signatures(
                                None,
                                &sym.children,
                                seen,
                                out,
                                remaining_alias_budget,
                                remaining_visits,
                                remaining_qualified_bytes,
                            );
                        }
                    }
                } else {
                    if !is_callable && sym.kind != DocumentSymbolKind::Module {
                        if !sym.children.is_empty() {
                            push_symbol_signatures(
                                None,
                                &sym.children,
                                seen,
                                out,
                                remaining_alias_budget,
                                remaining_visits,
                                remaining_qualified_bytes,
                            );
                        }
                        continue;
                    }
                    // Register qualified `@pub` aliases for nested module
                    // members under strict alias-count, visit, and cumulative
                    // byte caps so nested multi-alias modules cannot trigger
                    // exponential or large-doc cloning blowup.
                    let mut recursed_non_module_children = false;
                    for exp in &sym.exported_names {
                        if is_synthetic_sym_name(exp) {
                            continue;
                        }
                        if *remaining_alias_budget == 0 || *remaining_visits == 0 {
                            break;
                        }
                        *remaining_alias_budget -= 1;
                        if is_callable {
                            if let Some(ref detail) = sym.detail {
                                let pushed = try_push_qualified_signature(
                                    p,
                                    exp,
                                    detail,
                                    sym.doc.as_deref(),
                                    seen,
                                    out,
                                    remaining_qualified_bytes,
                                );
                                if !pushed && sym.children.is_empty() {
                                    break;
                                }
                            }
                        }
                        if !sym.children.is_empty() {
                            if sym.kind == DocumentSymbolKind::Module {
                                let full_name_len =
                                    p.len().saturating_add(1).saturating_add(exp.len());
                                if full_name_len > *remaining_qualified_bytes {
                                    break;
                                }
                                *remaining_qualified_bytes -= full_name_len;
                                let nested_prefix = format!("{}.{}", p, exp);
                                push_symbol_signatures(
                                    Some(nested_prefix.as_str()),
                                    &sym.children,
                                    seen,
                                    out,
                                    remaining_alias_budget,
                                    remaining_visits,
                                    remaining_qualified_bytes,
                                );
                            } else if !recursed_non_module_children {
                                recursed_non_module_children = true;
                                push_symbol_signatures(
                                    None,
                                    &sym.children,
                                    seen,
                                    out,
                                    remaining_alias_budget,
                                    remaining_visits,
                                    remaining_qualified_bytes,
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

pub(super) fn build_signature_entries(
    doc_symbols: &[DocumentSymbolInfo],
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &super::symbols::DefIndex,
    prelude_iface: Option<&crate::compiler::interface::ModuleInterface>,
    std_mods: &[(
        crate::prelude::StdMod,
        Arc<crate::compiler::interface::CompiledModule>,
    )],
) -> Vec<SignatureEntry> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::new();
    let mut remaining_alias_budget = MAX_QUALIFIED_ALIAS_SIGNATURES;
    let mut remaining_visits = MAX_SYMBOL_SIGNATURE_VISITS;
    let mut remaining_qualified_bytes = MAX_QUALIFIED_SIGNATURE_BYTES;

    push_symbol_signatures(
        None,
        doc_symbols,
        &mut seen,
        &mut out,
        &mut remaining_alias_budget,
        &mut remaining_visits,
        &mut remaining_qualified_bytes,
    );

    // Active-document callable schemes (defined or `use`-imported in this file,
    // plus top-level `std.*` effects, excluding sibling modules and record modules).
    let mut named_schemes: Vec<(&String, &Scheme)> = names
        .iter()
        .filter_map(|(id, name)| {
            if is_synthetic_sym_name(name)
                || index.sibling_mod_syms.contains(id)
                || (!index.sym_defs.contains_key(id) && !index.std_top_level_syms.contains(id))
                || index.sym_kinds.get(id) == Some(&super::SymbolKindTag::Module)
            {
                None
            } else {
                schemes
                    .get(id)
                    .filter(|s| !matches!(s.ty, Ty::Record(_)))
                    .map(|s| (name, s))
            }
        })
        .collect();
    named_schemes.sort_by(|a, b| a.0.cmp(b.0));
    for (name, scheme) in named_schemes {
        let sig = format_user_scheme(scheme);
        if sig.contains("->") && seen.insert(name.clone()) {
            out.push(SignatureEntry {
                name: name.clone(),
                signature: sig,
                documentation: None,
            });
        }
    }

    // Top-level callable `std.*` effects from already-loaded `std_mods`.
    for (_, std_mod) in std_mods {
        for (name, scheme) in &std_mod.interface.value_schemes {
            if name == "std"
                || is_synthetic_sym_name(name)
                || matches!(scheme.ty, Ty::Record(_))
            {
                continue;
            }
            let sig = format_user_scheme(scheme);
            if sig.contains("->") && seen.insert(name.clone()) {
                out.push(SignatureEntry {
                    name: name.clone(),
                    signature: sig,
                    documentation: None,
                });
            }
        }
    }

    // Standard prelude callable signatures from the already-compiled `PreludeSnapshot`.
    if let Some(prelude_iface) = prelude_iface {
        for (name, scheme) in &prelude_iface.value_schemes {
            if is_synthetic_sym_name(name) || matches!(scheme.ty, Ty::Record(_)) {
                continue;
            }
            let sig = format_user_scheme(scheme);
            if sig.contains("->") && seen.insert(name.clone()) {
                out.push(SignatureEntry {
                    name: name.clone(),
                    signature: sig,
                    documentation: None,
                });
            }
        }
    }

    for entry in static_signature_entries() {
        if seen.insert(entry.name.clone()) {
            out.push(entry);
        }
    }

    out
}


/// comments are ignored cleanly.
pub(super) fn partition_doc_comments(contents: &str) -> (Option<String>, HashMap<usize, String>) {
    let blocks = extract_kk_doc_blocks(contents);
    let lines: Vec<&str> = contents.split('\n').collect();
    let mut module_docs: Vec<String> = Vec::new();
    let mut fallback_leading_doc: Option<String> = None;
    let mut by_line: HashMap<usize, String> = HashMap::new();

    // First non-empty line in the file (ignoring leading blank lines).
    let first_non_blank = lines
        .iter()
        .position(|l| !l.trim().is_empty())
        .unwrap_or(0);

    for (idx, block) in blocks.into_iter().enumerate() {
        let md = block.to_markdown();
        if md.is_empty() {
            continue;
        }
        if block.is_file_doc {
            module_docs.push(md);
            continue;
        }
        let next_line_idx = block.end_line + 1;
        let followed_by_blank_or_eof = lines
            .get(next_line_idx)
            .map(|l| l.trim().is_empty())
            .unwrap_or(true);
        if idx == 0 && block.start_line == first_non_blank && followed_by_blank_or_eof {
            fallback_leading_doc = Some(md);
        } else if !followed_by_blank_or_eof {
            by_line.insert(next_line_idx, md);
        }
    }

    let module_doc = if !module_docs.is_empty() {
        Some(module_docs.join("\n\n"))
    } else {
        fallback_leading_doc
    };

    (module_doc, by_line)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inspect::TextRange;

    fn dummy_range() -> TextRange {
        TextRange {
            start_line: 0,
            start_col: 0,
            end_line: 0,
            end_col: 1,
            start_byte: 0,
            end_byte: 1,
        }
    }

    fn mk_sym(
        name: &str,
        kind: DocumentSymbolKind,
        detail: Option<&str>,
        exported_names: &[&str],
        children: Vec<DocumentSymbolInfo>,
    ) -> DocumentSymbolInfo {
        DocumentSymbolInfo {
            name: name.into(),
            kind,
            detail: detail.map(Into::into),
            doc: None,
            range: dummy_range(),
            selection_range: dummy_range(),
            children,
            is_public: true,
            exported_names: exported_names.iter().map(|s| (*s).into()).collect(),
        }
    }

    #[test]
    fn push_symbol_signatures_skips_effect_aliases_non_callables_and_preserves_alias_budget() {
        let mod_sym = mk_sym(
            "net",
            DocumentSymbolKind::Module,
            Some("Module"),
            &[],
            vec![
                // EffectAlias: detail starts with `effect ` even if it contains `->` in a comment/row.
                mk_sym(
                    "Net-IO",
                    DocumentSymbolKind::Effect,
                    Some("effect Net-IO = (Tcp-Open, Tcp-Write) ; a -> b"),
                    &["Net-Alias"],
                    vec![],
                ),
                // Non-callable Type/Trait/Macro with `->` in detail and exported aliases:
                // must neither emit signatures nor consume `remaining_alias_budget`.
                mk_sym(
                    "Handler-Fn",
                    DocumentSymbolKind::Type,
                    Some("type Handler-Fn = Int -> Int"),
                    &["Handler-Alias-1", "Handler-Alias-2"],
                    vec![],
                ),
                mk_sym(
                    "Mapper",
                    DocumentSymbolKind::Trait,
                    Some("trait Mapper[a] = { run :: a -> a }"),
                    &["Mapper-Alias"],
                    vec![],
                ),
                mk_sym(
                    "my-macro",
                    DocumentSymbolKind::Macro,
                    Some("macro [x] -> x"),
                    &["macro-alias"],
                    vec![],
                ),
                // Real callable Effect and Function with exported aliases: must still
                // get signatures because non-callables did not burn the tight budget of 2.
                mk_sym(
                    "Tcp-Open",
                    DocumentSymbolKind::Effect,
                    Some("Tcp-Target -> Result[Int, String] can Tcp-Open"),
                    &["Open-Alias"],
                    vec![],
                ),
                mk_sym(
                    "connect",
                    DocumentSymbolKind::Function,
                    Some("String -> Int -> Result[Int, String] can Tcp-Open"),
                    &["dial"],
                    vec![],
                ),
            ],
        );

        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        let mut alias_budget = 2usize;
        let mut visits = 128usize;
        let mut bytes = 4096usize;

        push_symbol_signatures(
            None,
            &[mod_sym],
            &mut seen,
            &mut out,
            &mut alias_budget,
            &mut visits,
            &mut bytes,
        );

        let names: Vec<&str> = out.iter().map(|e| e.name.as_str()).collect();
        assert!(
            names.contains(&"net.Open-Alias"),
            "real callable Effect alias must be emitted, got: {:?}",
            names
        );
        assert!(
            names.contains(&"net.dial"),
            "callable Function alias must not be starved by non-callable aliases, got: {:?}",
            names
        );
        assert!(
            !names.iter().any(|n| n.contains("Net-IO")
                || n.contains("Net-Alias")
                || n.contains("Handler-Fn")
                || n.contains("Handler-Alias")
                || n.contains("Mapper")
                || n.contains("my-macro")
                || n.contains("macro-alias")),
            "EffectAlias, Type, Trait, and Macro must not appear in callable signatures, got: {:?}",
            names
        );
        assert_eq!(
            alias_budget, 0,
            "exactly the two callable aliases should consume the alias budget"
        );
    }
}

