//! Static last-use ownership analysis ("Vaporization", ADR-0007).
//!
//! Computes exact last-use sites for non-captured local variables inside each
//! lexical scope so [`Compiler`](crate::compiler::Compiler) can emit
//! `Opcode::Move` instead of `Opcode::Load`. Moving a dead local out of its
//! stack slot keeps `Arc::strong_count == 1` on uniquely owned lists, records,
//! and strings, allowing Functional-but-in-Place (`Arc::make_mut`) updates to
//! reuse backing buffers in $O(1)$ amortized time while preserving 100% pure
//! immutable value semantics.
//!
//! Because KikkoScript’s delimited continuations are strictly one-shot, a frame
//! can never resume the same continuation twice, so static backward liveness is
//! sound even across algebraic effects, conditions, and restarts.

use crate::{
    common::Spanned,
    compat::*,
    construct::{
        scope::Scope,
        symbol::UniqueSymbol,
        tree::{Base, HandleArmMatch, Pattern, RestartArm, ScopedHandleArm, SST},
    },
};

/// Output of static last-use analysis for a single lexical scope.
#[derive(Debug, Clone, Default)]
pub(crate) struct MovePlan {
    /// Preorder `Base::Symbol` visit indices in `Compiler::walk` that should
    /// emit `Opcode::Move` instead of `Opcode::Load`.
    move_sites: HashSet<usize>,
    /// Total number of `Base::Symbol` visits expected in this scope (used as a
    /// strict debug invariant to guarantee `vaporize` and `Compiler::walk` stay
    /// in exact lockstep).
    pub(crate) total_sites: usize,
}

impl MovePlan {
    #[inline]
    pub(crate) fn should_move(&self, site_idx: usize) -> bool {
        self.move_sites.contains(&site_idx)
    }
}

/// Analyzes `body` within `scope`, treating `live_at_exit` (e.g. module
/// exports) as live after `body` finishes, and returns the exact [`MovePlan`]
/// of safe `Opcode::Move` sites.
pub(crate) fn analyze_scope_moves(
    body: &Spanned<SST>,
    scope: &Scope,
    live_at_exit: &[UniqueSymbol],
) -> MovePlan {
    let mut captured = HashSet::new();
    collect_captured_locals(body, &mut captured);

    let mut total_sites = 0usize;
    count_symbol_sites(body, &mut total_sites);

    let mut live: HashSet<UniqueSymbol> = live_at_exit.iter().copied().collect();
    let mut move_sites = HashSet::new();
    let mut cursor = total_sites;
    analyze_backward(body, scope, &captured, &mut cursor, &mut live, &mut move_sites);
    debug_assert_eq!(
        cursor, 0,
        "vaporize backward cursor must match forward site count"
    );

    MovePlan {
        move_sites,
        total_sites,
    }
}

/// Analyzes all arm expressions inside a `ScopedHandle` dispatch closure.
pub(crate) fn analyze_handle_dispatch_moves(
    arms: &[ScopedHandleArm<Spanned<SST>>],
    scope: &Scope,
) -> MovePlan {
    let mut captured = HashSet::new();
    let mut total_sites = 0usize;
    let mut body_ranges = Vec::with_capacity(arms.len());

    for arm in arms {
        if let HandleArmMatch::Effect(eff) = &arm.matcher {
            collect_captured_locals(eff, &mut captured);
            count_symbol_sites(eff, &mut total_sites);
        }
        if let Some(guard) = &arm.guard {
            collect_captured_locals(guard, &mut captured);
            count_symbol_sites(guard, &mut total_sites);
        }
        collect_captured_locals(&arm.body, &mut captured);
        let body_start = total_sites;
        count_symbol_sites(&arm.body, &mut total_sites);
        body_ranges.push((body_start, total_sites));
    }

    // Only arm bodies execute exclusively once matched (effect match expressions
    // and guards run before arm entry and may fall through to subsequent arms,
    // so we conservatively keep locals live across guards).
    let mut move_sites = HashSet::new();
    for (arm, (body_start, body_end)) in arms.iter().zip(body_ranges) {
        let mut live = HashSet::new();
        let mut cursor = body_end;
        analyze_backward(
            &arm.body,
            scope,
            &captured,
            &mut cursor,
            &mut live,
            &mut move_sites,
        );
        debug_assert_eq!(
            cursor, body_start,
            "vaporize handle-arm cursor must match forward site range"
        );
    }

    MovePlan {
        move_sites,
        total_sites,
    }
}

/// Analyzes all recovery arm bodies inside a `ScopedRestart` dispatch closure.
pub(crate) fn analyze_restart_dispatch_moves(
    arms: &[RestartArm<Spanned<SST>, UniqueSymbol>],
    scope: &Scope,
) -> MovePlan {
    let mut captured = HashSet::new();
    let mut total_sites = 0usize;
    let mut body_ranges = Vec::with_capacity(arms.len());

    for arm in arms {
        collect_captured_locals(&arm.body, &mut captured);
        let body_start = total_sites;
        count_symbol_sites(&arm.body, &mut total_sites);
        body_ranges.push((body_start, total_sites));
    }

    let mut move_sites = HashSet::new();
    for (arm, (body_start, body_end)) in arms.iter().zip(body_ranges) {
        let mut live = HashSet::new();
        let mut cursor = body_end;
        analyze_backward(
            &arm.body,
            scope,
            &captured,
            &mut cursor,
            &mut live,
            &mut move_sites,
        );
        debug_assert_eq!(
            cursor, body_start,
            "vaporize restart-arm cursor must match forward site range"
        );
    }

    MovePlan {
        move_sites,
        total_sites,
    }
}

/// Collects every local symbol of the current scope captured by any nested
/// closure, module, handler, or restart scope. Captured locals may be aliased
/// by closures and are never moved.
fn collect_captured_locals(sst: &Spanned<SST>, captured: &mut HashSet<UniqueSymbol>) {
    match &sst.item {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
            for &sym in sl.scope.nonlocals.as_slice() {
                captured.insert(sym);
            }
        }
        SST::ScopedModule(sm) => {
            for &sym in sm.scope.nonlocals.as_slice() {
                captured.insert(sym);
            }
        }
        SST::ScopedHandle(sh) => {
            for &sym in sh.body_scope.nonlocals.as_slice() {
                captured.insert(sym);
            }
            for &sym in sh.dispatch_scope.nonlocals.as_slice() {
                captured.insert(sym);
            }
        }
        SST::ScopedRestart(sr) => {
            for &sym in sr.body_scope.nonlocals.as_slice() {
                captured.insert(sym);
            }
            for &sym in sr.dispatch_scope.nonlocals.as_slice() {
                captured.insert(sym);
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
            | Base::TypeUse(_) => {}
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                    collect_captured_locals(predicate, captured);
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    collect_captured_locals(&c.predicate, captured);
                }
                _ => {}
            },
            Base::Impl(decl) => {
                for (_, _, expr) in &decl.methods {
                    collect_captured_locals(expr, captured);
                }
            }
            Base::Tuple(xs) | Base::List(xs) | Base::Block(xs) => {
                for x in xs {
                    collect_captured_locals(x, captured);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_captured_locals(v, captured);
                }
            }
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                for (_, v) in fs {
                    collect_captured_locals(v, captured);
                }
                collect_captured_locals(base, captured);
            }
            Base::Field(r, _)
            | Base::Module(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::Assign(_, r)
            | Base::DeclareMut(_, r)
            | Base::MutAssign(_, r) => collect_captured_locals(r, captured),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                collect_captured_locals(a, captured);
                collect_captured_locals(b, captured);
            }
            Base::If(c, t, e) => {
                collect_captured_locals(c, captured);
                collect_captured_locals(t, captured);
                collect_captured_locals(e, captured);
            }
            Base::Match(s, arms) => {
                collect_captured_locals(s, captured);
                for a in arms {
                    if let Some(g) = &a.guard {
                        collect_captured_locals(g, captured);
                    }
                    collect_captured_locals(&a.body, captured);
                }
            }
            Base::Restart { body, arms } => {
                collect_captured_locals(body, captured);
                for a in arms {
                    collect_captured_locals(&a.body, captured);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_captured_locals(body, captured);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(e) = &a.kind {
                        collect_captured_locals(e, captured);
                    }
                    if let Some(g) = &a.guard {
                        collect_captured_locals(g, captured);
                    }
                    collect_captured_locals(&a.body, captured);
                }
            }
        },
    }
}

/// Counts every `Base::Symbol` reachable in the current scope in the exact
/// evaluation order used by `Compiler::walk`.
fn count_symbol_sites(sst: &Spanned<SST>, total_sites: &mut usize) {
    match &sst.item {
        SST::ScopedLambda(_)
        | SST::ScopedModule(_)
        | SST::ScopedHandle(_)
        | SST::ScopedRestart(_)
        | SST::ScopedDefer(_) => {}
        SST::Base(base) => match base {
            Base::Symbol(_) => {
                *total_sites += 1;
            }
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
            // `Compiler::walk` erases any remaining `Base::TypeDecl` to `Lit::Unit`
            // (contracts are already lowered to `Base::Assign` by `elaborate.rs`),
            // so `count_symbol_sites` must NOT walk `TypeDecl` predicates.
            Base::TypeDecl(_) => {}
            Base::Impl(decl) => {
                for (_, _, expr) in &decl.methods {
                    count_symbol_sites(expr, total_sites);
                }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    count_symbol_sites(x, total_sites);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    count_symbol_sites(v, total_sites);
                }
            }
            // Must match `Compiler::record_update`: fields first, then base.
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                for (_, v) in fs {
                    count_symbol_sites(v, total_sites);
                }
                count_symbol_sites(base, total_sites);
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::Assign(_, r) => {
                count_symbol_sites(r, total_sites);
            }
            // Must match `Compiler::call`: `arg` first, then `fun`
            Base::Call(fun, arg) => {
                count_symbol_sites(arg, total_sites);
                count_symbol_sites(fun, total_sites);
            }
            Base::BinOp(_, left, right) => {
                count_symbol_sites(left, total_sites);
                count_symbol_sites(right, total_sites);
            }
            Base::If(c, t, e) => {
                count_symbol_sites(c, total_sites);
                count_symbol_sites(t, total_sites);
                count_symbol_sites(e, total_sites);
            }
            Base::Match(s, arms) => {
                count_symbol_sites(s, total_sites);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        count_symbol_sites(g, total_sites);
                    }
                    count_symbol_sites(&arm.body, total_sites);
                }
            }
            Base::Module(_, _)
            | Base::Handle { .. }
            | Base::Restart { .. }
            | Base::DeclareMut(_, _)
            | Base::MutAssign(_, _) => {}
        },
    }
}

/// Conservatively marks any local symbol references inside an erased
/// `Base::TypeDecl` predicate as live without consuming backward site indices.
fn mark_symbols_live(sst: &Spanned<SST>, live: &mut HashSet<UniqueSymbol>) {
    match &sst.item {
        SST::ScopedLambda(_)
        | SST::ScopedModule(_)
        | SST::ScopedHandle(_)
        | SST::ScopedRestart(_)
        | SST::ScopedDefer(_) => {}
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                live.insert(*sym);
            }
            Base::Impl(decl) => {
                for (_, _, expr) in &decl.methods {
                    mark_symbols_live(expr, live);
                }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    mark_symbols_live(x, live);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    mark_symbols_live(v, live);
                }
            }
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                mark_symbols_live(base, live);
                for (_, v) in fs {
                    mark_symbols_live(v, live);
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::Assign(_, r) => mark_symbols_live(r, live),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                mark_symbols_live(a, live);
                mark_symbols_live(b, live);
            }
            Base::If(c, t, e) => {
                mark_symbols_live(c, live);
                mark_symbols_live(t, live);
                mark_symbols_live(e, live);
            }
            Base::Match(s, arms) => {
                mark_symbols_live(s, live);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        mark_symbols_live(g, live);
                    }
                    mark_symbols_live(&arm.body, live);
                }
            }
            _ => {}
        },
    }
}

/// Exact backward liveness analysis (strict reverse of `Compiler::walk`
/// evaluation order), decrementing `cursor` at each `Base::Symbol` and
/// populating `move_sites` with every safe last-use local read.
fn analyze_backward(
    sst: &Spanned<SST>,
    scope: &Scope,
    captured: &HashSet<UniqueSymbol>,
    cursor: &mut usize,
    live: &mut HashSet<UniqueSymbol>,
    move_sites: &mut HashSet<usize>,
) {
    match &sst.item {
        SST::ScopedLambda(_)
        | SST::ScopedModule(_)
        | SST::ScopedHandle(_)
        | SST::ScopedRestart(_)
        | SST::ScopedDefer(_) => {}
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                debug_assert!(*cursor > 0, "vaporize cursor underflow");
                *cursor -= 1;
                let site = *cursor;
                let is_local = scope.is_local(*sym);
                let is_captured = captured.contains(sym);
                if is_local && !is_captured && !live.contains(sym) {
                    move_sites.insert(site);
                }
                live.insert(*sym);
            }
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Contract {
                    predicate,
                    check_sym,
                    ..
                } => {
                    live.remove(check_sym);
                    mark_symbols_live(predicate, live);
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    live.remove(&c.check_sym);
                    mark_symbols_live(&c.predicate, live);
                }
                _ => {}
            },
            Base::Effect(sym, _) => {
                live.remove(sym);
            }
            Base::EffectAlias(_, _) => {}
            Base::Trait(decl) => {
                live.remove(&decl.sym.item);
                for m in &decl.methods {
                    live.remove(&m.sym.item);
                }
            }
            Base::Impl(decl) => {
                live.remove(&decl.dict_sym);
                for (_, _, expr) in decl.methods.iter().rev() {
                    analyze_backward(expr, scope, captured, cursor, live, move_sites);
                }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs.iter().rev() {
                    analyze_backward(x, scope, captured, cursor, live, move_sites);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs.iter().rev() {
                    analyze_backward(v, scope, captured, cursor, live, move_sites);
                }
            }
            // Reverse of `Compiler::record_update` (`fields` then `base`):
            // walk `base` first in backward pass, then `fields` in reverse.
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                analyze_backward(base, scope, captured, cursor, live, move_sites);
                for (_, v) in fs.iter().rev() {
                    analyze_backward(v, scope, captured, cursor, live, move_sites);
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r) => {
                analyze_backward(r, scope, captured, cursor, live, move_sites);
            }
            Base::Assign(pat, expr) => {
                // Writing `pat` kills its target symbols for reads before this
                // assignment, then `expr` runs before the write.
                kill_pattern_symbols(&pat.item, live);
                analyze_backward(expr, scope, captured, cursor, live, move_sites);
            }
            // Reverse of `Compiler::call` (`arg` then `fun`): walk `fun`, then `arg`
            Base::Call(fun, arg) => {
                analyze_backward(fun, scope, captured, cursor, live, move_sites);
                analyze_backward(arg, scope, captured, cursor, live, move_sites);
            }
            Base::BinOp(_, left, right) => {
                analyze_backward(right, scope, captured, cursor, live, move_sites);
                analyze_backward(left, scope, captured, cursor, live, move_sites);
            }
            // Exact reverse of forward `(cond, then_b, else_b)`: walk `else_b`,
            // then `then_b` (both against independent clones of post-`if` `live`),
            // then merge and walk `cond`.
            Base::If(cond, then_b, else_b) => {
                let mut live_else = live.clone();
                let mut live_then = live.clone();
                analyze_backward(else_b, scope, captured, cursor, &mut live_else, move_sites);
                analyze_backward(then_b, scope, captured, cursor, &mut live_then, move_sites);
                live.clear();
                live.extend(live_then);
                live.extend(live_else);
                analyze_backward(cond, scope, captured, cursor, live, move_sites);
            }
            Base::Match(scrutinee, arms) => {
                let mut merged = HashSet::new();
                // Walk arms in reverse so a failed `if` guard preserves liveness
                // of any outer locals read by subsequent arms.
                for arm in arms.iter().rev() {
                    let mut live_arm = live.clone();
                    analyze_backward(
                        &arm.body,
                        scope,
                        captured,
                        cursor,
                        &mut live_arm,
                        move_sites,
                    );
                    if let Some(g) = &arm.guard {
                        live_arm.extend(merged.iter().copied());
                        analyze_backward(g, scope, captured, cursor, &mut live_arm, move_sites);
                    }
                    kill_pattern_symbols(&arm.pattern.item, &mut live_arm);
                    merged.extend(live_arm);
                }
                *live = merged;
                analyze_backward(scrutinee, scope, captured, cursor, live, move_sites);
            }
            Base::Module(_, _)
            | Base::Handle { .. }
            | Base::Restart { .. }
            | Base::DeclareMut(_, _)
            | Base::MutAssign(_, _) => {}
        },
    }
}

fn kill_pattern_symbols(pat: &Pattern<UniqueSymbol>, live: &mut HashSet<UniqueSymbol>) {
    match pat {
        Pattern::Symbol(sym) => {
            live.remove(sym);
        }
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            kill_pattern_symbols(&inner.item, live);
        }
        Pattern::As(alias, inner) => {
            live.remove(&alias.item);
            kill_pattern_symbols(&inner.item, live);
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                kill_pattern_symbols(&x.item, live);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                kill_pattern_symbols(&x.item, live);
            }
            if let Some(r) = rest {
                kill_pattern_symbols(&r.item, live);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                kill_pattern_symbols(&p.item, live);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}
