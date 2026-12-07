//! Compile-time `match` exhaustiveness and redundancy checking using
//! Maranget's pattern-matrix usefulness algorithm (*"Warnings for pattern
//! matching"*, JFP 2007).
//!
//! For every `match` expression verified by [`Unifier`](super::Unifier):
//! 1. **Redundancy**: Each arm `i` is checked for usefulness against arms
//!    `0..i`. Any unreachable arm fails compilation with a pinpoint span.
//! 2. **Exhaustiveness**: After all arms are added, a witness search checks
//!    whether any value of the scrutinee type could fall through; if so,
//!    compilation fails with a concrete missing counterexample pattern (such
//!    as `False`, `Branch _`, `[_, .._]`, or `(False, True)`).

use crate::{
    common::{
        lit::Lit,
        span::Span,
        ty::{FieldRow, Ty},
    },
    compat::*,
    compiler::syntax::{Note, Syntax},
    construct::{
        symbol::UniqueSymbol,
        tree::{MatchArm, Pattern},
    },
};

/// Normalized internal pattern representation for the usefulness matrix.
#[derive(Debug, Clone)]
enum Pat {
    Wildcard,
    Ctor { ctor: Ctor, args: Vec<Pat> },
}

/// Canonical head constructor for pattern matrix specialization.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Ctor {
    Unit,
    Bool(bool),
    Int(i64),
    /// Bit-encoded `f64` for exact `Eq`/`Ord` without NaN pitfalls.
    Float(u64),
    /// Exact normalized rational `(num, den)` for `Rat` / `Decimal` patterns.
    Rat(i128, u128),
    String(String),
    Tuple(usize),
    ListNil,
    ListCons,
    /// Product over a fixed sorted set of record field names for this column.
    Record(Vec<String>),
    /// Nominal label or declared ADT constructor (payload arity = 1, or 0 for
    /// unit-payload nullary display formatting).
    Label(String),
}

impl Ctor {
    fn arity(&self) -> usize {
        match self {
            Ctor::Unit
            | Ctor::Bool(_)
            | Ctor::Int(_)
            | Ctor::Float(_)
            | Ctor::Rat(_, _)
            | Ctor::String(_)
            | Ctor::ListNil => 0,
            Ctor::Tuple(n) => *n,
            Ctor::ListCons => 2,
            Ctor::Record(fields) => fields.len(),
            Ctor::Label(_) => 1,
        }
    }
}

/// Hard step cap on Maranget pattern-matrix specialization so adversarial
/// wide-tuple matches cannot cause exponential compile-time DoS.
const MAX_EXHAUST_STEPS: usize = 50_000;

/// Runs compile-time redundancy and exhaustiveness checks on a typed `match`.
pub(crate) fn check_match<T, F>(
    arms: &[MatchArm<T, UniqueSymbol>],
    scrut_ty: &Ty,
    match_span: &Span,
    resolve_adt_ctors: &mut F,
) -> Result<(), Syntax>
where
    F: FnMut(&str, &[Ty]) -> Option<Vec<(String, Ty, bool)>>,
{
    let mut matrix: Vec<Vec<Pat>> = Vec::with_capacity(arms.len());
    let col_tys = vec![scrut_ty.clone()];
    let mut steps = 0usize;

    for arm in arms {
        let pat = lower_pattern(&arm.pattern.item);
        let row = vec![pat.clone()];

        let useful = is_useful(&matrix, &row, &col_tys, resolve_adt_ctors, &mut steps).map_err(
            |()| {
                Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    match_span,
                )
            },
        )?;
        if !useful {
            return Err(Syntax::error_with_note(
                "Unreachable match arm: earlier arms already cover this pattern",
                Note::new_with_hint(
                    "Remove this redundant arm or move more specific patterns before broader ones",
                    &arm.pattern.span,
                ),
            ));
        }

        // Guarded arms (`| pat if cond -> ...`) may fail at runtime, so they
        // never contribute unconditional coverage to the exhaustiveness matrix.
        if arm.guard.is_none() {
            matrix.push(row);
        }
    }

    let witness_opt =
        find_witness(&matrix, &[Pat::Wildcard], &col_tys, resolve_adt_ctors, &mut steps).map_err(
            |()| {
                Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    match_span,
                )
            },
        )?;
    if let Some(mut witnesses) = witness_opt {
        let witness = witnesses.pop().unwrap_or(Pat::Wildcard);
        let rendered = format_witness(&witness, scrut_ty, resolve_adt_ctors);
        let hint = if rendered == "_" {
            "Add a catch-all wildcard arm `| _ -> ...` to handle all remaining values".to_string()
        } else {
            format!(
                "Add a matching arm such as `| {} -> ...` (or a wildcard `| _ -> ...`)",
                rendered
            )
        };
        return Err(Syntax::error_with_note(
            &format!("Non-exhaustive match: pattern `{}` is not covered", rendered),
            Note::new_with_hint(&hint, match_span),
        ));
    }

    Ok(())
}

/// Converts a KikkoScript surface [`Pattern`] into a normalized [`Pat`].
fn lower_pattern(pat: &Pattern<UniqueSymbol>) -> Pat {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => Pat::Wildcard,
        Pattern::Typed(inner, _) => lower_pattern(&inner.item),
        Pattern::Lit(lit) => match lit {
            Lit::Unit => Pat::Ctor {
                ctor: Ctor::Unit,
                args: Vec::new(),
            },
            Lit::Boolean(b) => Pat::Ctor {
                ctor: Ctor::Bool(*b),
                args: Vec::new(),
            },
            Lit::Integer(n) => Pat::Ctor {
                ctor: Ctor::Int(*n),
                args: Vec::new(),
            },
            Lit::Float(f) => Pat::Ctor {
                ctor: Ctor::Float(f.to_bits()),
                args: Vec::new(),
            },
            Lit::Rat(r) => Pat::Ctor {
                ctor: Ctor::Rat(r.num(), r.den()),
                args: Vec::new(),
            },
            Lit::Decimal(pair) => Pat::Ctor {
                ctor: Ctor::Rat(pair.0.num(), pair.0.den()),
                args: Vec::new(),
            },
            Lit::Regex(_) => Pat::Wildcard,
            Lit::String(s) => Pat::Ctor {
                ctor: Ctor::String(s.clone()),
                args: Vec::new(),
            },
        },
        Pattern::Label(tag, inner) => Pat::Ctor {
            ctor: Ctor::Label(tag.clone()),
            args: vec![lower_pattern(&inner.item)],
        },
        Pattern::Tuple(elems) => Pat::Ctor {
            ctor: Ctor::Tuple(elems.len()),
            args: elems.iter().map(|e| lower_pattern(&e.item)).collect(),
        },
        Pattern::List { head, rest } => {
            let mut acc = match rest {
                Some(r) => lower_pattern(&r.item),
                None => Pat::Ctor {
                    ctor: Ctor::ListNil,
                    args: Vec::new(),
                },
            };
            for elem in head.iter().rev() {
                acc = Pat::Ctor {
                    ctor: Ctor::ListCons,
                    args: vec![lower_pattern(&elem.item), acc],
                };
            }
            acc
        }
        Pattern::Record(fields) => {
            let mut sorted: BTreeMap<String, Pat> = BTreeMap::new();
            for (k, sub) in fields {
                sorted.insert(k.clone(), lower_pattern(&sub.item));
            }
            let keys: Vec<String> = sorted.keys().cloned().collect();
            let args: Vec<Pat> = sorted.into_values().collect();
            Pat::Ctor {
                ctor: Ctor::Record(keys),
                args,
            }
        }
    }
}

/// Computes the complete finite constructor signature (if any) for `ty`, along
/// with each constructor's argument types.
///
/// Returns `Some(ctors)` when the type has a known finite constructor set
/// (e.g. `Bool`, `Unit`, `Tuple`, `List`, `Record`, closed `Variant`, declared
/// `Named` ADT), or `None` for infinite/open types (`Int`, `Float`, `String`,
/// open `Variant`, unconstrained `Var`).
fn complete_ctors<F>(
    ty: &Ty,
    col_pats: &[&Pat],
    resolve_adt_ctors: &mut F,
) -> Option<Vec<(Ctor, Vec<Ty>)>>
where
    F: FnMut(&str, &[Ty]) -> Option<Vec<(String, Ty, bool)>>,
{
    match ty {
        Ty::Unit => Some(vec![(Ctor::Unit, Vec::new())]),
        Ty::Bool => Some(vec![
            (Ctor::Bool(true), Vec::new()),
            (Ctor::Bool(false), Vec::new()),
        ]),
        Ty::Tuple(elems) => Some(vec![(Ctor::Tuple(elems.len()), elems.clone())]),
        Ty::List(elem) => Some(vec![
            (Ctor::ListNil, Vec::new()),
            (Ctor::ListCons, vec![(**elem).clone(), ty.clone()]),
        ]),
        Ty::Record(row) => {
            let (row_fields, _) = row.flatten();
            let mut key_set: BTreeSet<String> = BTreeSet::new();
            for pat in col_pats {
                if let Pat::Ctor {
                    ctor: Ctor::Record(keys),
                    ..
                } = pat
                {
                    for k in keys {
                        key_set.insert(k.clone());
                    }
                }
            }
            let keys: Vec<String> = key_set.into_iter().collect();
            let field_tys: Vec<Ty> = keys
                .iter()
                .map(|k| row_fields.get(k).cloned().unwrap_or(Ty::Unit))
                .collect();
            Some(vec![(Ctor::Record(keys), field_tys)])
        }
        Ty::Variant(row) => {
            let (fields, tail) = row.flatten();
            if tail.is_some() || fields.is_empty() {
                // Open variant row: an unknown tag can always appear unless
                // covered by a wildcard/variable arm.
                None
            } else {
                Some(
                    fields
                        .into_iter()
                        .map(|(tag, payload)| (Ctor::Label(tag), vec![payload]))
                        .collect(),
                )
            }
        }
        Ty::Named(name, args) => {
            let ctors = resolve_adt_ctors(name, args)?;
            Some(
                ctors
                    .into_iter()
                    .map(|(tag, payload, _)| (Ctor::Label(tag), vec![payload]))
                    .collect(),
            )
        }
        Ty::Int
        | Ty::Float
        | Ty::Rat
        | Ty::String
        | Ty::Bytes
        | Ty::FloatArray
        | Ty::Regex
        | Ty::Map(_, _)
        | Ty::Set(_)
        | Ty::Var(_)
        | Ty::Function { .. }
        | Ty::EffectHandle { .. }
        | Ty::ProtocolHandle { .. }
        | Ty::Skolem(_, _)
        | Ty::Union(_) => None,
    }
}

/// Computes the argument types for a single constructor `ctor` applied to `ty`.
fn ctor_arg_types<F>(ctor: &Ctor, ty: &Ty, resolve_adt_ctors: &mut F) -> Vec<Ty>
where
    F: FnMut(&str, &[Ty]) -> Option<Vec<(String, Ty, bool)>>,
{
    match (ctor, ty) {
        (Ctor::Tuple(_), Ty::Tuple(elems)) => elems.clone(),
        (Ctor::ListCons, Ty::List(elem)) => vec![(**elem).clone(), ty.clone()],
        (Ctor::Record(keys), Ty::Record(row)) => {
            let (fields, _) = row.flatten();
            keys.iter()
                .map(|k| fields.get(k).cloned().unwrap_or(Ty::Unit))
                .collect()
        }
        (Ctor::Label(tag), Ty::Variant(row)) => {
            let (fields, _) = row.flatten();
            vec![fields.get(tag).cloned().unwrap_or(Ty::Unit)]
        }
        (Ctor::Label(tag), Ty::Named(name, args)) => {
            if let Some(ctors) = resolve_adt_ctors(name, args) {
                if let Some((_, payload, _)) = ctors.into_iter().find(|(t, _, _)| t == tag) {
                    return vec![payload];
                }
            }
            vec![Ty::Unit]
        }
        (c, _) => vec![Ty::Unit; c.arity()],
    }
}

/// Aligns a record pattern against the canonical `target_keys` of the column.
fn expand_record_args(pat: &Pat, target_keys: &[String]) -> Option<Vec<Pat>> {
    match pat {
        Pat::Wildcard => Some(vec![Pat::Wildcard; target_keys.len()]),
        Pat::Ctor {
            ctor: Ctor::Record(pat_keys),
            args,
        } => {
            let mut out = Vec::with_capacity(target_keys.len());
            for key in target_keys {
                if let Some(pos) = pat_keys.iter().position(|k| k == key) {
                    out.push(args[pos].clone());
                } else {
                    out.push(Pat::Wildcard);
                }
            }
            Some(out)
        }
        _ => None,
    }
}

/// Specializes matrix `matrix` with respect to head constructor `ctor`.
fn specialize_matrix(matrix: &[Vec<Pat>], ctor: &Ctor) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in matrix {
        if let Some(spec) = specialize_row(row, ctor) {
            out.push(spec);
        }
    }
    out
}

fn specialize_row(row: &[Pat], ctor: &Ctor) -> Option<Vec<Pat>> {
    let (head, tail) = row.split_first()?;
    if let Ctor::Record(target_keys) = ctor {
        let mut expanded = expand_record_args(head, target_keys)?;
        expanded.extend_from_slice(tail);
        return Some(expanded);
    }
    match head {
        Pat::Wildcard => {
            let mut out = vec![Pat::Wildcard; ctor.arity()];
            out.extend_from_slice(tail);
            Some(out)
        }
        Pat::Ctor {
            ctor: row_ctor,
            args,
        } if row_ctor == ctor => {
            let mut out = args.clone();
            out.extend_from_slice(tail);
            Some(out)
        }
        _ => None,
    }
}

/// Default matrix `D(P)`: keeps only rows whose first pattern is a wildcard.
fn default_matrix(matrix: &[Vec<Pat>]) -> Vec<Vec<Pat>> {
    matrix
        .iter()
        .filter_map(|row| match row.first() {
            Some(Pat::Wildcard) => Some(row[1..].to_vec()),
            _ => None,
        })
        .collect()
}

/// Maranget's `U(P, q)` — returns `true` iff pattern vector `vec` can match
/// some value not already covered by `matrix`.
fn is_useful<F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    col_tys: &[Ty],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<bool, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<Vec<(String, Ty, bool)>>,
{
    Ok(find_witness(matrix, vec, col_tys, resolve_adt_ctors, steps)?.is_some())
}

/// Maranget's witness-constructing `U_rec(P, q)`: returns `Some(witness_row)`
/// if `vec` is useful against `matrix`, or `None` if `matrix` already covers
/// every value matched by `vec`.
fn find_witness<F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    col_tys: &[Ty],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<Vec<(String, Ty, bool)>>,
{
    *steps += 1;
    if *steps > MAX_EXHAUST_STEPS {
        return Err(());
    }
    if vec.is_empty() {
        return Ok(if matrix.is_empty() {
            Some(Vec::new())
        } else {
            None
        });
    }
    if matrix.is_empty() {
        return Ok(Some(vec.to_vec()));
    }

    let head_ty = &col_tys[0];
    let tail_tys = &col_tys[1..];

    // If the column is a `Record`, normalize every head constructor to the
    // column's unified field set before specializing.
    if let Ty::Record(_) = head_ty {
        let mut col_pats: Vec<&Pat> = matrix.iter().filter_map(|r| r.first()).collect();
        col_pats.push(&vec[0]);
        let Some(complete) = complete_ctors(head_ty, &col_pats, resolve_adt_ctors) else {
            return Ok(None);
        };
        let (rec_ctor, field_tys) = complete.into_iter().next().unwrap();
        let spec_mat = specialize_matrix(matrix, &rec_ctor);
        let Some(spec_vec) = specialize_row(vec, &rec_ctor) else {
            return Ok(None);
        };
        let mut next_tys = field_tys;
        next_tys.extend_from_slice(tail_tys);
        let Some(mut wit) = find_witness(&spec_mat, &spec_vec, &next_tys, resolve_adt_ctors, steps)?
        else {
            return Ok(None);
        };
        let arity = rec_ctor.arity();
        let rest = wit.split_off(arity);
        let mut res = vec![Pat::Ctor {
            ctor: rec_ctor,
            args: wit,
        }];
        res.extend(rest);
        return Ok(Some(res));
    }

    match &vec[0] {
        Pat::Ctor { ctor, args } => {
            let spec_mat = specialize_matrix(matrix, ctor);
            let mut spec_vec = args.clone();
            spec_vec.extend_from_slice(&vec[1..]);
            let mut next_tys = ctor_arg_types(ctor, head_ty, resolve_adt_ctors);
            next_tys.extend_from_slice(tail_tys);
            let Some(mut wit) =
                find_witness(&spec_mat, &spec_vec, &next_tys, resolve_adt_ctors, steps)?
            else {
                return Ok(None);
            };
            let arity = ctor.arity();
            let rest = wit.split_off(arity);
            let mut res = vec![Pat::Ctor {
                ctor: ctor.clone(),
                args: wit,
            }];
            res.extend(rest);
            Ok(Some(res))
        }
        Pat::Wildcard => {
            let col_pats: Vec<&Pat> = matrix.iter().filter_map(|r| r.first()).collect();

            // Gather head constructors that actually appear in column 0.
            let mut seen_ctors: Vec<Ctor> = Vec::new();
            for pat in &col_pats {
                if let Pat::Ctor { ctor, .. } = pat {
                    if !seen_ctors.contains(ctor) {
                        seen_ctors.push(ctor.clone());
                    }
                }
            }

            if let Some(all_ctors) = complete_ctors(head_ty, &col_pats, resolve_adt_ctors) {
                let all_present = all_ctors.iter().all(|(c, _)| seen_ctors.contains(c));
                if all_present {
                    // Complete signature present: test every constructor.
                    for (ctor, arg_tys) in all_ctors {
                        let spec_mat = specialize_matrix(matrix, &ctor);
                        let mut spec_vec = vec![Pat::Wildcard; ctor.arity()];
                        spec_vec.extend_from_slice(&vec[1..]);
                        let mut next_tys = arg_tys;
                        next_tys.extend_from_slice(tail_tys);
                        if let Some(mut wit) =
                            find_witness(&spec_mat, &spec_vec, &next_tys, resolve_adt_ctors, steps)?
                        {
                            let arity = ctor.arity();
                            let rest = wit.split_off(arity);
                            let mut res = vec![Pat::Ctor { ctor, args: wit }];
                            res.extend(rest);
                            return Ok(Some(res));
                        }
                    }
                    Ok(None)
                } else {
                    // At least one constructor is missing from column 0: check
                    // the default matrix `D(P)` for remaining columns.
                    let def_mat = default_matrix(matrix);
                    let Some(rest) =
                        find_witness(&def_mat, &vec[1..], tail_tys, resolve_adt_ctors, steps)?
                    else {
                        return Ok(None);
                    };
                    let head_witness = if seen_ctors.is_empty() {
                        Pat::Wildcard
                    } else {
                        let (missing_ctor, _) = all_ctors
                            .into_iter()
                            .find(|(c, _)| !seen_ctors.contains(c))
                            .unwrap();
                        let arity = missing_ctor.arity();
                        Pat::Ctor {
                            ctor: missing_ctor,
                            args: vec![Pat::Wildcard; arity],
                        }
                    };
                    let mut res = vec![head_witness];
                    res.extend(rest);
                    Ok(Some(res))
                }
            } else {
                // Infinite or open type (`Int`, `String`, open `Variant`, `Var`):
                // only a default wildcard row can cover all constructors.
                let def_mat = default_matrix(matrix);
                let Some(rest) =
                    find_witness(&def_mat, &vec[1..], tail_tys, resolve_adt_ctors, steps)?
                else {
                    return Ok(None);
                };
                let mut res = vec![Pat::Wildcard];
                res.extend(rest);
                Ok(Some(res))
            }
        }
    }
}

/// Formats a counterexample witness [`Pat`] into readable KikkoScript syntax.
fn format_witness<F>(pat: &Pat, ty: &Ty, resolve_adt_ctors: &mut F) -> String
where
    F: FnMut(&str, &[Ty]) -> Option<Vec<(String, Ty, bool)>>,
{
    match pat {
        Pat::Wildcard => "_".to_string(),
        Pat::Ctor { ctor, args } => match ctor {
            Ctor::Unit => "()".to_string(),
            Ctor::Bool(true) => "True".to_string(),
            Ctor::Bool(false) => "False".to_string(),
            Ctor::Int(n) => n.to_string(),
            Ctor::Float(bits) => format!("{:?}", f64::from_bits(*bits)),
            Ctor::Rat(n, d) => {
                if *d == 1 {
                    format!("{}", n)
                } else {
                    format!("{}/{}", n, d)
                }
            }
            Ctor::String(s) => format!("{:?}", s),
            Ctor::Tuple(_) => {
                let elem_tys = match ty {
                    Ty::Tuple(ts) => ts.as_slice(),
                    _ => &[],
                };
                let parts: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        let sub_ty = elem_tys.get(i).unwrap_or(&Ty::Unit);
                        format_witness(a, sub_ty, resolve_adt_ctors)
                    })
                    .collect();
                format!("({})", parts.join(", "))
            }
            Ctor::ListNil => "[]".to_string(),
            Ctor::ListCons => format_list_witness(pat, ty, resolve_adt_ctors),
            Ctor::Record(keys) => {
                let row_fields = match ty {
                    Ty::Record(row) => row.flatten().0,
                    _ => BTreeMap::new(),
                };
                let mut parts = Vec::new();
                for (k, a) in keys.iter().zip(args.iter()) {
                    if matches!(a, Pat::Wildcard) && keys.len() > 1 {
                        continue;
                    }
                    let fty = row_fields.get(k).unwrap_or(&Ty::Unit);
                    parts.push(format!("{}: {}", k, format_witness(a, fty, resolve_adt_ctors)));
                }
                if parts.is_empty() {
                    "{}".to_string()
                } else {
                    format!("{{ {} }}", parts.join(", "))
                }
            }
            Ctor::Label(tag) => {
                let (payload_ty, is_nullary) = label_payload_info(tag, ty, resolve_adt_ctors);
                let inner = args.first().unwrap_or(&Pat::Wildcard);
                if is_nullary || matches!(inner, Pat::Ctor { ctor: Ctor::Unit, .. }) {
                    tag.clone()
                } else {
                    let rendered = format_witness(inner, &payload_ty, resolve_adt_ctors);
                    let needs_parens = matches!(
                        inner,
                        Pat::Ctor {
                            ctor: Ctor::Label(_),
                            ..
                        }
                    ) && rendered.contains(' ');
                    if needs_parens {
                        format!("{} ({})", tag, rendered)
                    } else {
                        format!("{} {}", tag, rendered)
                    }
                }
            }
        },
    }
}

fn format_list_witness<F>(pat: &Pat, ty: &Ty, resolve_adt_ctors: &mut F) -> String
where
    F: FnMut(&str, &[Ty]) -> Option<Vec<(String, Ty, bool)>>,
{
    let elem_ty = match ty {
        Ty::List(e) => (**e).clone(),
        _ => Ty::Unit,
    };
    let mut heads = Vec::new();
    let mut cur = pat;
    while let Pat::Ctor {
        ctor: Ctor::ListCons,
        args,
    } = cur
    {
        heads.push(format_witness(&args[0], &elem_ty, resolve_adt_ctors));
        cur = &args[1];
    }
    match cur {
        Pat::Ctor {
            ctor: Ctor::ListNil,
            ..
        } => format!("[{}]", heads.join(", ")),
        _ => {
            heads.push(".._".to_string());
            format!("[{}]", heads.join(", "))
        }
    }
}

fn label_payload_info<F>(tag: &str, ty: &Ty, resolve_adt_ctors: &mut F) -> (Ty, bool)
where
    F: FnMut(&str, &[Ty]) -> Option<Vec<(String, Ty, bool)>>,
{
    match ty {
        Ty::Named(name, args) => {
            if let Some(ctors) = resolve_adt_ctors(name, args) {
                if let Some((_, payload, is_nullary)) = ctors.into_iter().find(|(t, _, _)| t == tag)
                {
                    return (payload, is_nullary);
                }
            }
            (Ty::Unit, false)
        }
        Ty::Variant(FieldRow::Extend { .. }) => {
            let (fields, _) = match ty {
                Ty::Variant(r) => r.flatten(),
                _ => unreachable!(),
            };
            let payload = fields.get(tag).cloned().unwrap_or(Ty::Unit);
            let is_nullary = matches!(payload, Ty::Unit);
            (payload, is_nullary)
        }
        _ => (Ty::Unit, false),
    }
}
