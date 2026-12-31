//! Post-elaboration multi-argument uncurrying pass.
//!
//! Collapses direct nested lambdas `p0 -> p1 -> ... -> body` into multi-argument
//! [`ScopedLambda`] nodes (`arity = 1 + extra_args.len()`) strictly after
//! Hindley-Milner / Hybrid B type checking and trait/contract elaboration, and
//! strictly before cycle analysis (`analyze_scope_cycles`), Vaporization
//! (`vaporize.rs`), and bytecode emission.
//!
//! ## Safety Invariants
//! 1. Only merges when the outer lambda's body is *directly* another
//!    `SST::ScopedLambda` (never across `Block`, effects, bindings, or
//!    elaborated boundary-contract pre-checks/wrappers).
//! 2. Only merges when the outer parameter pattern is statically irrefutable
//!    (`Wildcard`, `Symbol`, `Typed`, `As`, and irrefutable `Tuple` / `Record`
//!    destructurings) so partial calls with refutable patterns (e.g. `f None`)
//!    preserve identical failure timing while destructured tuple/record
//!    parameters still unlock multi-arg `TailCallSelfN`.
//! 3. Respects the `u8` calling arity cap (`<= 255`) and `u16` local slot cap
//!    (`<= u16::MAX`).

use crate::{
    common::Spanned,
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, HandleArmMatch, Pattern, SST},
    },
};

const MAX_UNCURRIED_ARITY: usize = 255;

/// Returns `true` when destructuring `pat` is statically irrefutable under
/// Hindley-Milner / Hybrid B type checking (never failing on well-typed calls,
/// including nested `Tuple` and `Record` destructurings with irrefutable leaves).
fn is_irrefutable_uncurry_pattern(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => true,
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
            is_irrefutable_uncurry_pattern(&inner.item)
        }
        Pattern::Tuple(elems) => elems
            .iter()
            .all(|elem| is_irrefutable_uncurry_pattern(&elem.item)),
        Pattern::Record { fields, .. } => fields
            .iter()
            .all(|(_, field_pat)| is_irrefutable_uncurry_pattern(&field_pat.item)),
        Pattern::Lit(_) | Pattern::Label(_, _) | Pattern::List { .. } | Pattern::Or(_) => false,
    }
}

/// Bottom-up uncurrying pass over a post-elaboration [`SST`].
pub(crate) fn uncurry_sst(sst: &mut Spanned<SST>) {
    match &mut sst.item {
        SST::ScopedLambda(sl) => {
            uncurry_sst(&mut sl.body);
            if !is_irrefutable_uncurry_pattern(&sl.arg.item) {
                return;
            }
            if !matches!(&sl.body.item, SST::ScopedLambda(_)) {
                return;
            }
            // Check arity and local-slot caps before detaching inner lambda.
            let can_merge = if let SST::ScopedLambda(inner) = &sl.body.item {
                let total_arity = 1 + sl.extra_args.len() + 1 + inner.extra_args.len();
                let total_locals = sl.scope.locals.len() + inner.scope.locals.len();
                total_arity <= MAX_UNCURRIED_ARITY && total_locals <= u16::MAX as usize
            } else {
                false
            };
            if !can_merge {
                return;
            }
            let placeholder = Spanned::new(SST::Base(Base::Wildcard), sl.body.span.clone());
            let inner_spanned = core::mem::replace(&mut *sl.body, placeholder);
            let crate::construct::tree::SstParts::ScopedLambda(inner) =
                inner_spanned.item.into_parts()
            else {
                unreachable!()
            };
            // Merge inner locals into outer scope; drop any inner nonlocals
            // now satisfied by outer locals (eliminating heap capture cells).
            for &loc in inner.scope.locals.as_slice() {
                sl.scope.locals.push(loc);
            }
            for &nonloc in inner.scope.nonlocals.as_slice() {
                if !sl.scope.is_local(nonloc) {
                    sl.scope.nonlocals.push(nonloc);
                }
            }
            sl.extra_args.push(inner.arg);
            sl.extra_args.extend(inner.extra_args);
            *sl.body = *inner.body;
        }
        SST::ScopedDefer(sd) => {
            uncurry_sst(&mut sd.body);
        }
        SST::ScopedModule(sm) => {
            uncurry_sst(&mut sm.body);
        }
        SST::ScopedHandle(sh) => {
            uncurry_sst(&mut sh.body);
            for arm in &mut sh.arms {
                if let HandleArmMatch::Effect(eff) = &mut arm.matcher {
                    uncurry_sst(eff);
                }
                if let Some(g) = &mut arm.guard {
                    uncurry_sst(g);
                }
                uncurry_sst(&mut arm.body);
            }
        }
        SST::ScopedRestart(sr) => {
            uncurry_sst(&mut sr.body);
            for arm in &mut sr.arms {
                uncurry_sst(&mut arm.body);
            }
        }
        SST::Base(base) => match base {
            Base::Wildcard
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Lit(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_)
            | Base::TypeDecl(_) => {}
            Base::Impl(decl) => {
                for (_, _, expr) in &mut decl.methods {
                    uncurry_sst(expr);
                }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    uncurry_sst(x);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    uncurry_sst(v);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                uncurry_sst(b);
                for (_, v) in fs {
                    uncurry_sst(v);
                }
            }
            Base::Field(e, _)
            | Base::Module(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e)
            | Base::Assign(_, e)
            | Base::DeclareMut(_, e)
            | Base::MutAssign(_, e) => {
                uncurry_sst(e);
            }
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                uncurry_sst(a);
                uncurry_sst(b);
            }
            Base::If(c, t, e) => {
                uncurry_sst(c);
                uncurry_sst(t);
                uncurry_sst(e);
            }
            Base::Match(s, arms) => {
                uncurry_sst(s);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        uncurry_sst(g);
                    }
                    uncurry_sst(&mut arm.body);
                }
            }
            Base::Handle { body, arms, .. } => {
                uncurry_sst(body);
                for arm in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &mut arm.kind {
                        uncurry_sst(eff);
                    }
                    if let Some(g) = &mut arm.guard {
                        uncurry_sst(g);
                    }
                    uncurry_sst(&mut arm.body);
                }
            }
            Base::Restart { body, arms } => {
                uncurry_sst(body);
                for arm in arms {
                    uncurry_sst(&mut arm.body);
                }
            }
        },
    }
}
