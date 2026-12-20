//! Static last-use ownership analysis ("Vaporization", ADR-0007).
//!
//! Computes exact last-use sites for non-captured local variables inside each
//! lexical scope so [`Compiler`](crate::compiler::Compiler) can emit:
//! 1. `Opcode::Move` instead of `Opcode::Load` on dead local reads,
//! 2. `Opcode::TakeField` / `Opcode::TakeFieldAt` on overwritten fields of dead
//!    record-update bases (`St { ..st, xs = st.xs ++ [n] }`), and
//! 3. By-move partial arguments for dead, definitely-initialized captures of
//!    strictly one-shot `ScopedHandle` and `ScopedRestart` bodies.
//!
//! Keeping `Arc::strong_count == 1` on uniquely owned lists, records, maps,
//! sets, and strings allows Functional-but-in-Place (`Arc::make_mut`) updates
//! to reuse backing buffers in O(1) amortized time while preserving 100% pure
//! immutable value semantics.
//!
//! Because KikkoScript's delimited continuations are strictly one-shot, a frame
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
    /// Preorder `Base::Symbol` visit indices of `Base::Field(Base::Symbol(st), k)`
    /// inside dead-base record updates that should emit `TakeField` / `TakeFieldAt`.
    take_field_sites: HashSet<usize>,
    /// All local symbols of this scope that may be heap-captured via `Capture`
    /// by any nested closure, defer, module, handler, or restart.
    captured: HashSet<UniqueSymbol>,
    /// Preorder `ScopedHandle` / `ScopedRestart` indices -> dead, definitely-
    /// initialized local symbols passed into the one-shot body thunk by move.
    moved_body_captures: HashMap<usize, Vec<UniqueSymbol>>,
    /// Total number of `Base::Symbol` visits expected in this scope (used as a
    /// strict debug invariant to guarantee `vaporize` and `Compiler::walk` stay
    /// in exact lockstep).
    pub(crate) total_sites: usize,
    /// Total number of `ScopedHandle` / `ScopedRestart` nodes expected in this scope.
    pub(crate) total_scoped_bodies: usize,
}

impl MovePlan {
    #[inline]
    pub(crate) fn should_move(&self, site_idx: usize) -> bool {
        self.move_sites.contains(&site_idx)
    }

    #[inline]
    pub(crate) fn should_take_field(&self, site_idx: usize) -> bool {
        self.take_field_sites.contains(&site_idx)
    }

    #[inline]
    pub(crate) fn is_captured(&self, sym: UniqueSymbol) -> bool {
        self.captured.contains(&sym)
    }

    #[inline]
    pub(crate) fn moved_body_captures(&self, body_idx: usize) -> &[UniqueSymbol] {
        self.moved_body_captures
            .get(&body_idx)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }
}

/// Maximum number of dead local captures promoted to by-move body-thunk
/// parameters per `ScopedHandle` / `ScopedRestart` (keeps `arity <= 9` so
/// `CallN` / `enter_closure` stay on the inline argument path).
const MAX_MOVED_BODY_CAPTURES: usize = 8;

/// Analyzes `body` within `scope`, treating `live_at_exit` (e.g. module
/// exports) as live after `body` finishes and `param_syms` as definitely
/// initialized upon entering `body`, returning the exact [`MovePlan`].
pub(crate) fn analyze_scope_moves(
    body: &Spanned<SST>,
    scope: &Scope,
    live_at_exit: &[UniqueSymbol],
    param_syms: &[UniqueSymbol],
) -> MovePlan {
    let mut hard_captured = HashSet::new();
    collect_hard_captured_locals(body, &mut hard_captured, false);

    let mut total_sites = 0usize;
    let mut def_init_at_body = Vec::new();
    let mut def_init: HashSet<UniqueSymbol> = param_syms.iter().copied().collect();
    count_sites_and_def_init(body, &mut total_sites, &mut def_init, &mut def_init_at_body);
    let total_scoped_bodies = def_init_at_body.len();

    loop {
        let mut live: HashSet<UniqueSymbol> = live_at_exit.iter().copied().collect();
        let mut move_sites = HashSet::new();
        let mut take_field_sites = HashSet::new();
        let mut moved_body_captures = HashMap::new();
        let mut newly_captured = HashSet::new();
        let mut protected_bases = Vec::new();
        let mut cursor = total_sites;
        let mut body_cursor = total_scoped_bodies;
        let mut ctx = BackwardCtx {
            scope,
            hard_captured: &hard_captured,
            def_init_at_body: &def_init_at_body,
            cursor: &mut cursor,
            body_cursor: &mut body_cursor,
            protected_bases: &mut protected_bases,
            move_sites: &mut move_sites,
            take_field_sites: &mut take_field_sites,
            moved_body_captures: &mut moved_body_captures,
            newly_captured: &mut newly_captured,
        };
        analyze_backward(body, &mut live, None, &mut ctx);
        debug_assert_eq!(
            cursor, 0,
            "vaporize backward cursor must match forward site count"
        );
        debug_assert_eq!(
            body_cursor, 0,
            "vaporize backward scoped-body cursor must match forward count"
        );
        if newly_captured.is_empty() {
            return MovePlan {
                move_sites,
                take_field_sites,
                captured: hard_captured,
                moved_body_captures,
                total_sites,
                total_scoped_bodies,
            };
        }
        hard_captured.extend(newly_captured);
    }
}

/// Analyzes all arm expressions inside a `ScopedHandle` dispatch closure.
pub(crate) fn analyze_handle_dispatch_moves(
    arms: &[ScopedHandleArm<Spanned<SST>>],
    scope: &Scope,
    param_syms: &[UniqueSymbol],
) -> MovePlan {
    let mut hard_captured = HashSet::new();
    let mut total_sites = 0usize;
    let mut def_init_at_body = Vec::new();
    let mut body_ranges = Vec::with_capacity(arms.len());
    let base_init: HashSet<UniqueSymbol> = param_syms.iter().copied().collect();

    for arm in arms {
        let mut arm_init = base_init.clone();
        if let HandleArmMatch::Effect(eff) = &arm.matcher {
            // Effect matchers may fall through to later arms: keep all captures hard.
            collect_hard_captured_locals(eff, &mut hard_captured, true);
            count_sites_and_def_init(eff, &mut total_sites, &mut arm_init, &mut def_init_at_body);
        }
        insert_pattern_symbols(&arm.pattern.item, &mut arm_init);
        if let Some(guard) = &arm.guard {
            collect_hard_captured_locals(guard, &mut hard_captured, true);
            count_sites_and_def_init(
                guard,
                &mut total_sites,
                &mut arm_init,
                &mut def_init_at_body,
            );
        }
        collect_hard_captured_locals(&arm.body, &mut hard_captured, false);
        let site_start = total_sites;
        let body_start = def_init_at_body.len();
        count_sites_and_def_init(
            &arm.body,
            &mut total_sites,
            &mut arm_init,
            &mut def_init_at_body,
        );
        body_ranges.push((site_start, total_sites, body_start, def_init_at_body.len()));
    }
    let total_scoped_bodies = def_init_at_body.len();

    // Only arm bodies execute exclusively once matched (effect match expressions
    // and guards run before arm entry and may fall through to subsequent arms,
    // so we conservatively keep locals live across guards).
    loop {
        let mut move_sites = HashSet::new();
        let mut take_field_sites = HashSet::new();
        let mut moved_body_captures = HashMap::new();
        let mut newly_captured = HashSet::new();
        for (arm, &(site_start, site_end, body_start, body_end)) in
            arms.iter().zip(body_ranges.iter())
        {
            let mut live = HashSet::new();
            let mut protected_bases = Vec::new();
            let mut cursor = site_end;
            let mut body_cursor = body_end;
            let mut ctx = BackwardCtx {
                scope,
                hard_captured: &hard_captured,
                def_init_at_body: &def_init_at_body,
                cursor: &mut cursor,
                body_cursor: &mut body_cursor,
                protected_bases: &mut protected_bases,
                move_sites: &mut move_sites,
                take_field_sites: &mut take_field_sites,
                moved_body_captures: &mut moved_body_captures,
                newly_captured: &mut newly_captured,
            };
            analyze_backward(&arm.body, &mut live, None, &mut ctx);
            debug_assert_eq!(
                cursor, site_start,
                "vaporize handle-arm cursor must match forward site range"
            );
            debug_assert_eq!(
                body_cursor, body_start,
                "vaporize handle-arm scoped-body cursor must match forward range"
            );
        }
        if newly_captured.is_empty() {
            return MovePlan {
                move_sites,
                take_field_sites,
                captured: hard_captured,
                moved_body_captures,
                total_sites,
                total_scoped_bodies,
            };
        }
        hard_captured.extend(newly_captured);
    }
}

/// Analyzes all recovery arm bodies inside a `ScopedRestart` dispatch closure.
pub(crate) fn analyze_restart_dispatch_moves(
    arms: &[RestartArm<Spanned<SST>, UniqueSymbol>],
    scope: &Scope,
    param_syms: &[UniqueSymbol],
) -> MovePlan {
    let mut hard_captured = HashSet::new();
    let mut total_sites = 0usize;
    let mut def_init_at_body = Vec::new();
    let mut body_ranges = Vec::with_capacity(arms.len());
    let base_init: HashSet<UniqueSymbol> = param_syms.iter().copied().collect();

    for arm in arms {
        let mut arm_init = base_init.clone();
        insert_pattern_symbols(&arm.pattern.item, &mut arm_init);
        collect_hard_captured_locals(&arm.body, &mut hard_captured, false);
        let site_start = total_sites;
        let body_start = def_init_at_body.len();
        count_sites_and_def_init(
            &arm.body,
            &mut total_sites,
            &mut arm_init,
            &mut def_init_at_body,
        );
        body_ranges.push((site_start, total_sites, body_start, def_init_at_body.len()));
    }
    let total_scoped_bodies = def_init_at_body.len();

    loop {
        let mut move_sites = HashSet::new();
        let mut take_field_sites = HashSet::new();
        let mut moved_body_captures = HashMap::new();
        let mut newly_captured = HashSet::new();
        for (arm, &(site_start, site_end, body_start, body_end)) in
            arms.iter().zip(body_ranges.iter())
        {
            let mut live = HashSet::new();
            let mut protected_bases = Vec::new();
            let mut cursor = site_end;
            let mut body_cursor = body_end;
            let mut ctx = BackwardCtx {
                scope,
                hard_captured: &hard_captured,
                def_init_at_body: &def_init_at_body,
                cursor: &mut cursor,
                body_cursor: &mut body_cursor,
                protected_bases: &mut protected_bases,
                move_sites: &mut move_sites,
                take_field_sites: &mut take_field_sites,
                moved_body_captures: &mut moved_body_captures,
                newly_captured: &mut newly_captured,
            };
            analyze_backward(&arm.body, &mut live, None, &mut ctx);
            debug_assert_eq!(
                cursor, site_start,
                "vaporize restart-arm cursor must match forward site range"
            );
            debug_assert_eq!(
                body_cursor, body_start,
                "vaporize restart-arm scoped-body cursor must match forward range"
            );
        }
        if newly_captured.is_empty() {
            return MovePlan {
                move_sites,
                take_field_sites,
                captured: hard_captured,
                moved_body_captures,
                total_sites,
                total_scoped_bodies,
            };
        }
        hard_captured.extend(newly_captured);
    }
}

/// Collects every local symbol of the current scope that must be heap-captured
/// via `UpvalueCell`. When `include_scoped_bodies` is `false`, strictly
/// one-shot `ScopedHandle.body_scope` and `ScopedRestart.body_scope` nonlocals
/// are omitted here and evaluated individually during backward liveness.
fn collect_hard_captured_locals(
    sst: &Spanned<SST>,
    captured: &mut HashSet<UniqueSymbol>,
    include_scoped_bodies: bool,
) {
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
            if include_scoped_bodies {
                for &sym in sh.body_scope.nonlocals.as_slice() {
                    captured.insert(sym);
                }
            }
            for &sym in sh.dispatch_scope.nonlocals.as_slice() {
                captured.insert(sym);
            }
        }
        SST::ScopedRestart(sr) => {
            if include_scoped_bodies {
                for &sym in sr.body_scope.nonlocals.as_slice() {
                    captured.insert(sym);
                }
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
                    collect_hard_captured_locals(predicate, captured, include_scoped_bodies);
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    collect_hard_captured_locals(&c.predicate, captured, include_scoped_bodies);
                }
                _ => {}
            },
            Base::Impl(decl) => {
                for (_, _, expr) in &decl.methods {
                    collect_hard_captured_locals(expr, captured, include_scoped_bodies);
                }
            }
            Base::Tuple(xs) | Base::List(xs) | Base::Block(xs) => {
                for x in xs {
                    collect_hard_captured_locals(x, captured, include_scoped_bodies);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_hard_captured_locals(v, captured, include_scoped_bodies);
                }
            }
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                for (_, v) in fs {
                    collect_hard_captured_locals(v, captured, include_scoped_bodies);
                }
                collect_hard_captured_locals(base, captured, include_scoped_bodies);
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
            | Base::MutAssign(_, r) => {
                collect_hard_captured_locals(r, captured, include_scoped_bodies)
            }
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                collect_hard_captured_locals(a, captured, include_scoped_bodies);
                collect_hard_captured_locals(b, captured, include_scoped_bodies);
            }
            Base::If(c, t, e) => {
                collect_hard_captured_locals(c, captured, include_scoped_bodies);
                collect_hard_captured_locals(t, captured, include_scoped_bodies);
                collect_hard_captured_locals(e, captured, include_scoped_bodies);
            }
            Base::Match(s, arms) => {
                collect_hard_captured_locals(s, captured, include_scoped_bodies);
                for a in arms {
                    if let Some(g) = &a.guard {
                        collect_hard_captured_locals(g, captured, include_scoped_bodies);
                    }
                    collect_hard_captured_locals(&a.body, captured, include_scoped_bodies);
                }
            }
            Base::Restart { body, arms } => {
                collect_hard_captured_locals(body, captured, include_scoped_bodies);
                for a in arms {
                    collect_hard_captured_locals(&a.body, captured, include_scoped_bodies);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_hard_captured_locals(body, captured, include_scoped_bodies);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(e) = &a.kind {
                        collect_hard_captured_locals(e, captured, include_scoped_bodies);
                    }
                    if let Some(g) = &a.guard {
                        collect_hard_captured_locals(g, captured, include_scoped_bodies);
                    }
                    collect_hard_captured_locals(&a.body, captured, include_scoped_bodies);
                }
            }
        },
    }
}

/// Forward preorder walk in exact `Compiler::walk` evaluation order: counts
/// every `Base::Symbol` site and records the set of definitely-initialized
/// locals at every `ScopedHandle` and `ScopedRestart`.
fn count_sites_and_def_init(
    sst: &Spanned<SST>,
    total_sites: &mut usize,
    def_init: &mut HashSet<UniqueSymbol>,
    def_init_at_body: &mut Vec<HashSet<UniqueSymbol>>,
) {
    match &sst.item {
        SST::ScopedLambda(_) | SST::ScopedModule(_) | SST::ScopedDefer(_) => {}
        SST::ScopedHandle(_) | SST::ScopedRestart(_) => {
            def_init_at_body.push(def_init.clone());
        }
        SST::Base(base) => match base {
            Base::Symbol(_) => {
                *total_sites += 1;
            }
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
            Base::Effect(sym, _) => {
                def_init.insert(*sym);
            }
            Base::Trait(decl) => {
                def_init.insert(decl.sym.item);
                for m in &decl.methods {
                    def_init.insert(m.sym.item);
                }
            }
            // `Compiler::walk` erases any remaining `Base::TypeDecl` to `Lit::Unit`
            // (contracts are already lowered to `Base::Assign` by `elaborate.rs`),
            // so `count_sites_and_def_init` must NOT walk `TypeDecl` predicates.
            Base::TypeDecl(_) => {}
            Base::Impl(decl) => {
                for (_, _, expr) in &decl.methods {
                    count_sites_and_def_init(expr, total_sites, def_init, def_init_at_body);
                }
                def_init.insert(decl.dict_sym);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    count_sites_and_def_init(x, total_sites, def_init, def_init_at_body);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    count_sites_and_def_init(v, total_sites, def_init, def_init_at_body);
                }
            }
            // Must match `Compiler::record_update`: fields first, then base.
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                for (_, v) in fs {
                    count_sites_and_def_init(v, total_sites, def_init, def_init_at_body);
                }
                count_sites_and_def_init(base, total_sites, def_init, def_init_at_body);
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r) => {
                count_sites_and_def_init(r, total_sites, def_init, def_init_at_body);
            }
            Base::Assign(pat, r) => {
                count_sites_and_def_init(r, total_sites, def_init, def_init_at_body);
                insert_pattern_symbols(&pat.item, def_init);
            }
            // Must match `Compiler::call`: strictly left-to-right (`fun` first, then `arg`).
            Base::Call(fun, arg) => {
                count_sites_and_def_init(fun, total_sites, def_init, def_init_at_body);
                count_sites_and_def_init(arg, total_sites, def_init, def_init_at_body);
            }
            Base::BinOp(_, left, right) => {
                count_sites_and_def_init(left, total_sites, def_init, def_init_at_body);
                count_sites_and_def_init(right, total_sites, def_init, def_init_at_body);
            }
            Base::If(c, t, e) => {
                count_sites_and_def_init(c, total_sites, def_init, def_init_at_body);
                let mut init_t = def_init.clone();
                count_sites_and_def_init(t, total_sites, &mut init_t, def_init_at_body);
                let mut init_e = def_init.clone();
                count_sites_and_def_init(e, total_sites, &mut init_e, def_init_at_body);
                init_t.retain(|s| init_e.contains(s));
                *def_init = init_t;
            }
            Base::Match(s, arms) => {
                count_sites_and_def_init(s, total_sites, def_init, def_init_at_body);
                let mut merged: Option<HashSet<UniqueSymbol>> = None;
                for arm in arms {
                    let mut init_arm = def_init.clone();
                    insert_pattern_symbols(&arm.pattern.item, &mut init_arm);
                    if let Some(g) = &arm.guard {
                        count_sites_and_def_init(g, total_sites, &mut init_arm, def_init_at_body);
                    }
                    count_sites_and_def_init(
                        &arm.body,
                        total_sites,
                        &mut init_arm,
                        def_init_at_body,
                    );
                    match &mut merged {
                        Some(acc) => acc.retain(|sym| init_arm.contains(sym)),
                        None => merged = Some(init_arm),
                    }
                }
                if let Some(m) = merged {
                    *def_init = m;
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

struct BackwardCtx<'a> {
    scope: &'a Scope,
    hard_captured: &'a HashSet<UniqueSymbol>,
    def_init_at_body: &'a [HashSet<UniqueSymbol>],
    cursor: &'a mut usize,
    body_cursor: &'a mut usize,
    protected_bases: &'a mut Vec<UniqueSymbol>,
    move_sites: &'a mut HashSet<usize>,
    take_field_sites: &'a mut HashSet<usize>,
    moved_body_captures: &'a mut HashMap<usize, Vec<UniqueSymbol>>,
    newly_captured: &'a mut HashSet<UniqueSymbol>,
}

/// Exact backward liveness analysis (strict reverse of `Compiler::walk`
/// evaluation order), decrementing `cursor` at each `Base::Symbol` and
/// `body_cursor` at each `ScopedHandle`/`ScopedRestart`.
fn analyze_backward(
    sst: &Spanned<SST>,
    live: &mut HashSet<UniqueSymbol>,
    take_ctx: Option<(UniqueSymbol, &HashSet<&str>)>,
    ctx: &mut BackwardCtx<'_>,
) {
    match &sst.item {
        SST::ScopedLambda(_) | SST::ScopedModule(_) | SST::ScopedDefer(_) => {}
        SST::ScopedHandle(sh) => {
            analyze_scoped_body_backward(
                sh.body_scope.nonlocals.as_slice(),
                sh.dispatch_scope.nonlocals.as_slice(),
                live,
                ctx,
            );
        }
        SST::ScopedRestart(sr) => {
            analyze_scoped_body_backward(
                sr.body_scope.nonlocals.as_slice(),
                sr.dispatch_scope.nonlocals.as_slice(),
                live,
                ctx,
            );
        }
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                debug_assert!(*ctx.cursor > 0, "vaporize cursor underflow");
                *ctx.cursor -= 1;
                let site = *ctx.cursor;
                let is_local = ctx.scope.is_local(*sym);
                let is_captured = ctx.hard_captured.contains(sym);
                let is_protected = ctx.protected_bases.contains(sym);
                if is_local && !is_captured && !is_protected && !live.contains(sym) {
                    ctx.move_sites.insert(site);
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
                    analyze_backward(expr, live, take_ctx, ctx);
                }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs.iter().rev() {
                    analyze_backward(x, live, take_ctx, ctx);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs.iter().rev() {
                    analyze_backward(v, live, take_ctx, ctx);
                }
            }
            // Reverse of `Compiler::record_update` (`fields` then `base`):
            // walk `base` first in backward pass, then `fields` in reverse.
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                let eligible_base = match &base.item {
                    SST::Base(Base::Symbol(sym))
                        if ctx.scope.is_local(*sym)
                            && !ctx.hard_captured.contains(sym)
                            && !live.contains(sym)
                            && !ctx.protected_bases.contains(sym) =>
                    {
                        Some(*sym)
                    }
                    _ => None,
                };
                if let Some(base_sym) = eligible_base {
                    analyze_backward(base, live, None, ctx);
                    let overwritten: HashSet<&str> =
                        fs.iter().map(|(k, _)| k.as_str()).collect();
                    // `base_sym` was dead before `base`; track whether `fields`
                    // reads `base_sym` while protecting it from `Opcode::Move`.
                    live.remove(&base_sym);
                    ctx.protected_bases.push(base_sym);
                    for (_, v) in fs.iter().rev() {
                        analyze_backward(v, live, Some((base_sym, &overwritten)), ctx);
                    }
                    ctx.protected_bases.pop();
                    live.insert(base_sym);
                } else {
                    analyze_backward(base, live, take_ctx, ctx);
                    for (_, v) in fs.iter().rev() {
                        analyze_backward(v, live, take_ctx, ctx);
                    }
                }
            }
            Base::Field(rec, field_name) => {
                if let Some((base_sym, overwritten)) = take_ctx {
                    if let SST::Base(Base::Symbol(sym)) = &rec.item {
                        if *sym == base_sym
                            && overwritten.contains(field_name.as_str())
                            && !live.contains(sym)
                        {
                            debug_assert!(*ctx.cursor > 0, "vaporize cursor underflow");
                            *ctx.cursor -= 1;
                            let site = *ctx.cursor;
                            ctx.take_field_sites.insert(site);
                            live.insert(*sym);
                            return;
                        }
                    }
                }
                analyze_backward(rec, live, take_ctx, ctx);
            }
            Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r) => {
                analyze_backward(r, live, take_ctx, ctx);
            }
            Base::Assign(pat, expr) => {
                // Writing `pat` kills its target symbols for reads before this
                // assignment, then `expr` runs before the write.
                let kills_take_base = take_ctx
                    .is_some_and(|(base_sym, _)| pattern_binds_symbol(&pat.item, base_sym));
                kill_pattern_symbols(&pat.item, live);
                analyze_backward(
                    expr,
                    live,
                    if kills_take_base { None } else { take_ctx },
                    ctx,
                );
            }
            // Reverse of `Compiler::call` (`fun` then `arg`): walk `arg`, then `fun`.
            Base::Call(fun, arg) => {
                analyze_backward(arg, live, take_ctx, ctx);
                analyze_backward(fun, live, take_ctx, ctx);
            }
            Base::BinOp(_, left, right) => {
                analyze_backward(right, live, take_ctx, ctx);
                analyze_backward(left, live, take_ctx, ctx);
            }
            // Exact reverse of forward `(cond, then_b, else_b)`: walk `else_b`,
            // then `then_b` (both against independent clones of post-`if` `live`),
            // then merge and walk `cond`.
            Base::If(cond, then_b, else_b) => {
                let mut live_else = live.clone();
                let mut live_then = live.clone();
                analyze_backward(else_b, &mut live_else, take_ctx, ctx);
                analyze_backward(then_b, &mut live_then, take_ctx, ctx);
                live.clear();
                live.extend(live_then);
                live.extend(live_else);
                analyze_backward(cond, live, take_ctx, ctx);
            }
            Base::Match(scrutinee, arms) => {
                let mut merged = HashSet::new();
                // Walk arms in reverse so a failed `if` guard preserves liveness
                // of any outer locals read by subsequent arms.
                for arm in arms.iter().rev() {
                    let mut live_arm = live.clone();
                    analyze_backward(&arm.body, &mut live_arm, take_ctx, ctx);
                    if let Some(g) = &arm.guard {
                        live_arm.extend(merged.iter().copied());
                        analyze_backward(g, &mut live_arm, take_ctx, ctx);
                    }
                    kill_pattern_symbols(&arm.pattern.item, &mut live_arm);
                    merged.extend(live_arm);
                }
                *live = merged;
                analyze_backward(scrutinee, live, take_ctx, ctx);
            }
            Base::Module(_, _)
            | Base::Handle { .. }
            | Base::Restart { .. }
            | Base::DeclareMut(_, _)
            | Base::MutAssign(_, _) => {}
        },
    }
}

fn analyze_scoped_body_backward(
    body_nonlocals: &[UniqueSymbol],
    dispatch_nonlocals: &[UniqueSymbol],
    live: &mut HashSet<UniqueSymbol>,
    ctx: &mut BackwardCtx<'_>,
) {
    debug_assert!(*ctx.body_cursor > 0, "vaporize scoped-body cursor underflow");
    *ctx.body_cursor -= 1;
    let body_idx = *ctx.body_cursor;
    let def_init = &ctx.def_init_at_body[body_idx];

    let mut moved = Vec::new();
    for &sym in body_nonlocals {
        if ctx.scope.is_local(sym) {
            if !ctx.hard_captured.contains(&sym)
                && !live.contains(&sym)
                && !ctx.protected_bases.contains(&sym)
                && def_init.contains(&sym)
                && moved.len() < MAX_MOVED_BODY_CAPTURES
            {
                moved.push(sym);
            } else if !ctx.hard_captured.contains(&sym) {
                ctx.newly_captured.insert(sym);
            }
        }
    }
    if !moved.is_empty() {
        ctx.moved_body_captures.insert(body_idx, moved);
    }
    for &sym in body_nonlocals {
        live.insert(sym);
    }
    for &sym in dispatch_nonlocals {
        live.insert(sym);
    }
}

fn insert_pattern_symbols(pat: &Pattern<UniqueSymbol>, set: &mut HashSet<UniqueSymbol>) {
    match pat {
        Pattern::Symbol(sym) => {
            set.insert(*sym);
        }
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            insert_pattern_symbols(&inner.item, set);
        }
        Pattern::As(alias, inner) => {
            set.insert(alias.item);
            insert_pattern_symbols(&inner.item, set);
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                insert_pattern_symbols(&x.item, set);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                insert_pattern_symbols(&x.item, set);
            }
            if let Some(r) = rest {
                insert_pattern_symbols(&r.item, set);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                insert_pattern_symbols(&p.item, set);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn pattern_binds_symbol(pat: &Pattern<UniqueSymbol>, target: UniqueSymbol) -> bool {
    match pat {
        Pattern::Symbol(sym) => *sym == target,
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            pattern_binds_symbol(&inner.item, target)
        }
        Pattern::As(alias, inner) => {
            alias.item == target || pattern_binds_symbol(&inner.item, target)
        }
        Pattern::Tuple(xs) => xs.iter().any(|x| pattern_binds_symbol(&x.item, target)),
        Pattern::List { head, rest } => {
            head.iter().any(|x| pattern_binds_symbol(&x.item, target))
                || rest
                    .as_ref()
                    .is_some_and(|r| pattern_binds_symbol(&r.item, target))
        }
        Pattern::Record { fields, .. } => fields
            .iter()
            .any(|(_, p)| pattern_binds_symbol(&p.item, target)),
        Pattern::Wildcard | Pattern::Lit(_) => false,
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
