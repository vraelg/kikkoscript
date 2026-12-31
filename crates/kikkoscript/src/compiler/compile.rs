//! Bytecode generator lowering scoped syntax trees ([`SST`]) into [`Lambda`]s.
//!
//! ## Pattern-Matching Stack Discipline
//!
//! Irrefutable patterns (assignments and lambda parameters) are compiled by
//! [`Compiler::destructure`], which consumes the top-of-stack value and raises
//! a runtime [`Trace`](crate::vm::trace::Trace) on mismatch.
//!
//! Fallible `match` arms are compiled by [`Compiler::match_expr`] and
//! [`Compiler::destructure_fallible`]:
//!
//! ```text
//! Before arm i:        [..., S]
//!   Copy               [..., S, S]         (duplicate scrutinee S)
//!   destructure_fallible:
//!     - on match:      [..., S]            (arm locals bound; copy consumed)
//!     - on failure:    [..., S]            (cleanup trampolines restore S and jump to arm i+1)
//!   Del                [...]               (pop saved S now that arm i succeeded)
//!   <arm body>         [..., result_i]
//!   Jump match_end     [..., result_i]
//!
//! After final arm fails:
//!   MatchFail                              (pops S and raises non-exhaustive match Trace)
//! ```

use core::mem;

use crate::{
    common::{
        Builtin,
        effect::WARNING_EFFECT_ID,
        lambda::{Captured, Lambda, MAX_LAMBDA_DECLS},
        Lit,
        Span, Spanned,
        Data,
    },
    compat::*,
    compiler::{
        peephole::{CodeBuf, IrOp, LabelId},
        syntax::Syntax,
        uncurry::uncurry_sst,
        vaporize::{
            analyze_handle_dispatch_moves, analyze_restart_dispatch_moves, analyze_scope_moves,
            MovePlan,
        },
    },
    construct::{
        scope::Scope,
        symbol::UniqueSymbol,
        tree::{
            Base, BinOp, HandleArmMatch, MatchArm, Pattern, ScopedHandle, ScopedLambda,
            ScopedRestart, UnaryOp, SST,
        },
    },
};

/// Sentinel symbol attached to `Base::Label` nodes synthesized from
/// cross-module `PortableConst` record defaults. Opaque constructors are
/// statically rejected inside record defaults, so `rewrite_opaque_expr` must
/// never seal a `PORTABLE_CONST_LABEL_SYM` label against an unrelated local
/// consumer `opaque` ADT sharing the same constructor name.
pub(crate) const PORTABLE_CONST_LABEL_SYM: UniqueSymbol = UniqueSymbol(usize::MAX);

#[inline]
fn checked_u16(val: usize, what: &str, span: Option<&Span>) -> Result<u16, Syntax> {
    u16::try_from(val).map_err(|_| {
        let msg = format!(
            "{} ({}) exceeds bytecode u16 limit ({})",
            what, val, MAX_LAMBDA_DECLS
        );
        match span {
            Some(sp) => Syntax::error(&msg, sp),
            None => Syntax::error_no_note(&msg),
        }
    })
}

/// Hashable deduplication key for O(1) constant-pool interning during bytecode
/// compilation (never stored on the resulting [`Lambda`]).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ConstKey {
    Unit,
    Bool(bool),
    Int(i64),
    FloatBits(u64),
    Rat(crate::common::Rat),
    String(String),
    Keyword(String),
    Kind(String),
    Builtin(Builtin),
    Effect(crate::common::effect::EffectId, String),
    UnitLabel(String),
}

impl ConstKey {
    fn from_data(data: &Data) -> Option<Self> {
        match data {
            Data::Unit => Some(Self::Unit),
            Data::Boolean(b) => Some(Self::Bool(*b)),
            Data::Integer(n) => Some(Self::Int(*n)),
            Data::Float(f) => Some(Self::FloatBits(f.to_bits())),
            Data::Rat(r) => Some(Self::Rat(**r)),
            Data::String(s) => Some(Self::String(s.as_str().to_string())),
            Data::Keyword(k) => Some(Self::Keyword(k.as_str().to_string())),
            Data::Kind(k) => Some(Self::Kind(k.as_str().to_string())),
            Data::Builtin(b) => Some(Self::Builtin(*b)),
            Data::Effect(e) => Some(Self::Effect(e.0, e.1.clone())),
            Data::Label(lb) if matches!(lb.1, Data::Unit) => {
                Some(Self::UnitLabel(lb.0.clone()))
            }
            _ => None,
        }
    }
}

/// Compiler is a bytecode generator that walks an SST and produces
/// verified fixed-width bytecode with Vaporization-safe peephole fusion.
#[derive(Debug)]
pub struct Compiler {
    /// The previous compiler (when compiling nested scopes).
    enclosing: Option<Box<Compiler>>,
    /// The current bytecode emission target.
    lambda: Lambda,
    /// Symbolic instruction stream lowered after peephole optimization.
    code_buf: CodeBuf,
    /// Compile-time O(1) interning table for scalar/string/symbol constants in
    /// `self.lambda.constants`.
    const_index: HashMap<ConstKey, usize>,
    /// Determined in hoisting.
    scope: Scope,
    /// If compiling a directly self-recursive lambda (`f = pat -> ... f ...`),
    /// references to this symbol emit `LoadSelf`/`CallSelf*`/`TailCallSelf*`.
    self_symbol: Option<UniqueSymbol>,
    /// When compiling a flattened worker for a tuple-parameter self-recursive
    /// function (`f = (a, b) -> ... f (a', b')`), holds the tuple arity `k`
    /// so `f (e0, ..., e_{k-1})` emits `CallSelfN(k)` / `TailCallSelfN(k)`
    /// without allocating an intermediate `SharedTuple`.
    self_tuple_arity: Option<usize>,
    /// Single-definition self-recursive local bindings in the current scope
    /// eligible for Tier-1 self-recursion.
    load_self_candidates: HashSet<UniqueSymbol>,
    /// Static last-use Vaporization move plan for the current scope (ADR-0007).
    move_plan: MovePlan,
    /// Preorder count of `Base::Symbol` nodes visited in the current scope.
    sym_visit_count: usize,
    /// Preorder count of `ScopedHandle` / `ScopedRestart` nodes visited in the current scope.
    scoped_body_visit_count: usize,
    /// Span keys `(source_ptr, offset, len)` of `Lit::Decimal` literals that
    /// type-inference constrained to `Ty::Float` (all others lower to exact `Rat`).
    decimal_float_spans: Arc<HashSet<crate::common::SpanKey>>,
    /// Statically verified closed/nominal record field slots (`span_key -> slot`)
    /// for guarded `FieldAt` / `LoadFieldAt` emission.
    field_slots: Arc<HashMap<crate::common::SpanKey, u16>>,
    /// Enables `Opcode::TakeCap` CoW updates ONLY when the program passed static
    /// typechecking (guaranteeing type-infallible `SeqConcat`/`Concat`/
    /// `RecordUpdate`/CoW builtins so `defer` cleanups never observe `Data::Unit`).
    allow_take_cap: bool,
}

impl Compiler {
    pub fn compile(tree: Spanned<SST>, scope: Scope) -> Result<Arc<Lambda>, Syntax> {
        Self::compile_with_hints_inner(
            tree,
            scope,
            Arc::new(HashSet::new()),
            Arc::new(HashMap::new()),
            false,
            None,
        )
    }

    pub fn compile_with_float_spans(
        tree: Spanned<SST>,
        scope: Scope,
        decimal_float_spans: Arc<HashSet<crate::common::SpanKey>>,
    ) -> Result<Arc<Lambda>, Syntax> {
        Self::compile_with_hints_inner(
            tree,
            scope,
            decimal_float_spans,
            Arc::new(HashMap::new()),
            false,
            None,
        )
    }

    pub(crate) fn compile_with_float_spans_and_ext_adts(
        tree: Spanned<SST>,
        scope: Scope,
        decimal_float_spans: Arc<HashSet<crate::common::SpanKey>>,
        external_adt_ctors: Option<&ExternalAdtCtorMap>,
    ) -> Result<Arc<Lambda>, Syntax> {
        Self::compile_with_hints_inner(
            tree,
            scope,
            decimal_float_spans,
            Arc::new(HashMap::new()),
            false,
            external_adt_ctors,
        )
    }

    pub fn compile_with_hints(
        tree: Spanned<SST>,
        scope: Scope,
        decimal_float_spans: Arc<HashSet<crate::common::SpanKey>>,
        field_slots: Arc<HashMap<crate::common::SpanKey, u16>>,
    ) -> Result<Arc<Lambda>, Syntax> {
        Self::compile_with_hints_inner(
            tree,
            scope,
            decimal_float_spans,
            field_slots,
            true,
            None,
        )
    }

    pub(crate) fn compile_with_hints_and_ext_adts(
        tree: Spanned<SST>,
        scope: Scope,
        decimal_float_spans: Arc<HashSet<crate::common::SpanKey>>,
        field_slots: Arc<HashMap<crate::common::SpanKey, u16>>,
        external_adt_ctors: Option<&ExternalAdtCtorMap>,
    ) -> Result<Arc<Lambda>, Syntax> {
        Self::compile_with_hints_inner(
            tree,
            scope,
            decimal_float_spans,
            field_slots,
            true,
            external_adt_ctors,
        )
    }

    fn compile_with_hints_inner(
        mut tree: Spanned<SST>,
        mut scope: Scope,
        decimal_float_spans: Arc<HashSet<crate::common::SpanKey>>,
        field_slots: Arc<HashMap<crate::common::SpanKey, u16>>,
        allow_take_cap: bool,
        external_adt_ctors: Option<&ExternalAdtCtorMap>,
    ) -> Result<Arc<Lambda>, Syntax> {
        lower_opaque_sealing(&mut tree, &mut scope, external_adt_ctors);
        uncurry_sst(&mut tree);
        let mut compiler =
            Compiler::base_with_hints(scope, decimal_float_spans, field_slots, allow_take_cap)?;
        compiler.setup_scope_recursion(&tree, &[])?;
        compiler.move_plan = analyze_scope_moves(
            &tree,
            &compiler.scope,
            &[],
            &[],
            &compiler.field_slots,
            compiler.allow_take_cap,
        );
        compiler.walk(&tree)?;
        debug_assert_eq!(compiler.sym_visit_count, compiler.move_plan.total_sites);
        debug_assert_eq!(
            compiler.scoped_body_visit_count,
            compiler.move_plan.total_scoped_bodies
        );
        compiler.finish_lambda()?;
        debug_assert_eq!(
            compiler.lambda.verify_detailed().err(),
            None,
            "compiled bytecode failed CFG stack-height verifier:\n{}",
            compiler.lambda
        );
        Ok(Arc::new(compiler.lambda))
    }

    /// Construct a new `Compiler`.
    fn base_with_hints(
        scope: Scope,
        decimal_float_spans: Arc<HashSet<crate::common::SpanKey>>,
        field_slots: Arc<HashMap<crate::common::SpanKey, u16>>,
        allow_take_cap: bool,
    ) -> Result<Compiler, Syntax> {
        let decls = scope.locals.len();
        let _ = checked_u16(decls, "Local variable count", None)?;
        let mut lambda = Lambda::empty();
        lambda.decls = decls;
        Ok(Compiler {
            enclosing: None,
            lambda,
            code_buf: CodeBuf::new(),
            const_index: HashMap::new(),
            scope,
            self_symbol: None,
            self_tuple_arity: None,
            load_self_candidates: HashSet::new(),
            move_plan: MovePlan::default(),
            sym_visit_count: 0,
            scoped_body_visit_count: 0,
            decimal_float_spans,
            field_slots,
            allow_take_cap,
        })
    }

    /// Optimizes the symbolic instruction stream with Vaporization-safe
    /// superinstructions and lowers it into fixed-width LE bytes on `self.lambda`.
    fn finish_lambda(&mut self) -> Result<(), Syntax> {
        let mut buf = mem::take(&mut self.code_buf);
        buf.optimize(&self.lambda.constants);
        buf.lower_into(&mut self.lambda)
    }

    #[inline]
    fn locals_u16(&self) -> Result<u16, Syntax> {
        checked_u16(self.scope.locals.len(), "Local variable count", None)
    }

        /// Interns `data` into `self.lambda.constants` in O(1) amortized time for
    /// hashable scalars/strings/labels/builtins and appends unique child
    /// `Data::Lambda` values directly without O(K) deep bytecode comparisons.
    fn intern_const(&mut self, data: Data) -> Result<u16, Syntax> {
        let idx = if let Some(key) = ConstKey::from_data(&data) {
            if let Some(&idx) = self.const_index.get(&key) {
                idx
            } else {
                let idx = self.lambda.constants.len();
                self.lambda.constants.push(data);
                self.const_index.insert(key, idx);
                idx
            }
        } else if matches!(data, Data::Lambda(_) | Data::Record(_)) {
            let idx = self.lambda.constants.len();
            self.lambda.constants.push(data);
            idx
        } else if let Data::Regex(ref rx) = data {
            if let Some(idx) = self.lambda.constants.iter().position(|d| {
                matches!(
                    d,
                    Data::Regex(existing)
                        if existing == rx && existing.grammar_origin() == rx.grammar_origin()
                )
            }) {
                idx
            } else {
                let idx = self.lambda.constants.len();
                self.lambda.constants.push(data);
                idx
            }
        } else {
            self.lambda.index_data(data)
        };
        checked_u16(idx, "Constant pool index", None)
    }

    /// Analyzes the current scope's `SST` for recursive closure cycles (ADR-0003).
    /// `pre_assigned` lists local symbols already initialized in the frame prologue
    /// (parameters or moved outer captures) so any subsequent reassignment inside
    /// `body` has `write_count >= 2` and is never wiped by `InitRecGroup`.
    fn setup_scope_recursion(
        &mut self,
        body: &Spanned<SST>,
        pre_assigned: &[UniqueSymbol],
    ) -> Result<(), Syntax> {
        let analysis = analyze_scope_cycles(body, &self.scope, pre_assigned);
        self.load_self_candidates = analysis.load_self;
        if !analysis.rec_group_locals.is_empty() {
            let mut locals_u16 = Vec::with_capacity(analysis.rec_group_locals.len());
            for local_idx in analysis.rec_group_locals {
                locals_u16.push(checked_u16(local_idx, "RecGroup local slot", None)?);
            }
            let _ = checked_u16(locals_u16.len(), "RecGroup size", None)?;
            self.code_buf.push(IrOp::InitRecGroup(locals_u16));
        }
        Ok(())
    }

    /// Replace the current compiler with a fresh one,
    /// keeping a reference to the old one in `self.enclosing`.
    fn enter_scope(&mut self, scope: Scope, arity: u16) -> Result<(), Syntax> {
        let mut nested = Compiler::base_with_hints(
            scope,
            Arc::clone(&self.decimal_float_spans),
            Arc::clone(&self.field_slots),
            self.allow_take_cap,
        )?;
        nested.lambda.arity = arity;
        let enclosing = mem::replace(self, nested);
        self.enclosing = Some(Box::new(enclosing));
        Ok(())
    }

    /// Restore the enclosing compiler, returning the nested one for `Lambda` extraction.
    fn exit_scope(&mut self) -> Compiler {
        let enclosing = self.enclosing.take();
        match enclosing {
            Some(compiler) => mem::replace(self, *compiler),
            None => unreachable!("Can not go back past root compiler"),
        }
    }

    /// Walks an SST to generate bytecode in non-tail position.
    #[inline]
    fn walk(&mut self, sst: &Spanned<SST>) -> Result<(), Syntax> {
        self.walk_expr(sst, false)
    }

    /// Walks an SST to generate bytecode, emitting static `TailCall*` /
    /// `TailCallSelf*` opcodes when `in_tail` is `true` inside a callable frame.
    fn walk_expr(&mut self, sst: &Spanned<SST>, in_tail: bool) -> Result<(), Syntax> {
        self.code_buf.mark_span(&sst.span);

        match &sst.item {
            SST::Base(Base::Wildcard) => unreachable!("wildcards are rejected during hoisting"),
            SST::Base(Base::Lit(lit)) => self.lit_spanned(lit, &sst.span),
            SST::Base(Base::Symbol(unique)) => self.symbol_from_walk(*unique),
            SST::Base(Base::Block(block)) => self.block(block, in_tail),
            SST::Base(Base::Label(_, name)) => {
                let index = self.intern_const(Data::label(name.clone(), Data::Unit))?;
                self.code_buf.push(IrOp::Con(index));
                Ok(())
            }
            SST::Base(Base::Tuple(tuple)) => self.tuple(tuple, &sst.span),
            SST::Base(Base::List(items)) => self.list(items, &sst.span),
            SST::Base(Base::Record(fields) | Base::NominalRecord(_, fields)) => {
                self.record(fields, &sst.span)
            }
            SST::Base(Base::NominalRecordDefaults(name, _)) => Err(Syntax::error(
                &format!(
                    "Internal compiler error: unelaborated default-fill construction for record `{}` reached bytecode compilation",
                    name
                ),
                &sst.span,
            )),
            SST::Base(
                Base::RecordUpdate(base, fields) | Base::NominalRecordUpdate(_, base, fields),
            ) => self.record_update(base, fields, &sst.span),
            SST::Base(Base::Field(rec, name)) => self.field(rec, name, &sst.span),
            SST::Base(Base::Assign(pattern, expression)) => self.assign(pattern, expression),
            SST::Base(Base::DeclareMut(_, _) | Base::MutAssign(_, _)) => {
                unreachable!("mutable declarations and mutations are lowered to Assign during hoisting")
            }
            SST::ScopedLambda(sl) => {
                self.lambda_with_self(&sl.arg, &sl.extra_args, &sl.body, sl.scope.clone(), None)
            }
            SST::ScopedModule(sm) => {
                self.module(&sm.body, sm.scope.clone(), &sm.exports, &sst.span)
            }
            SST::ScopedHandle(handle) => self.handle(handle, &sst.span),
            SST::ScopedRestart(restart) => self.restart(restart, &sst.span),
            SST::ScopedDefer(defer_thunk) => {
                self.lambda_with_self(
                    &defer_thunk.arg,
                    &[],
                    &defer_thunk.body,
                    defer_thunk.scope.clone(),
                    None,
                )?;
                self.code_buf.mark_span(&sst.span);
                self.code_buf.push(IrOp::Defer);
                self.lit(Lit::Unit)?;
                Ok(())
            }
            SST::Base(Base::Call(fun, arg)) => self.call(fun, arg, in_tail),
            SST::Base(Base::BinOp(op, left, right)) => self.binop(*op, left, right, in_tail),
            SST::Base(Base::UnaryOp(op, expr)) => self.unary_op(*op, expr),
            SST::Base(Base::If(cond, then_branch, else_branch)) => {
                self.if_expr(cond, then_branch, else_branch, in_tail)
            }
            SST::Base(Base::Match(scrutinee, arms)) => {
                self.match_expr(scrutinee, arms, &sst.span, in_tail)
            }
            SST::Base(Base::Module(_, _)) => {
                unreachable!("modules are lowered to ScopedModule during hoisting")
            }
            SST::Base(Base::Use(_)) => {
                unreachable!("use imports are lowered to assignments during hoisting")
            }
            SST::Base(Base::Pub(_)) => {
                unreachable!("@pub directives are lowered during hoisting")
            }
            SST::Base(Base::TypeUse(_)) => self.lit(Lit::Unit),
            SST::Base(Base::Handle { .. }) => {
                unreachable!("handle blocks are lowered to ScopedHandle during hoisting")
            }
            SST::Base(Base::Restart { .. }) => {
                unreachable!("restart blocks are lowered to ScopedRestart during hoisting")
            }
            SST::Base(Base::Defer(_)) => {
                unreachable!("defer blocks are lowered to ScopedDefer during hoisting")
            }
            SST::Base(Base::Raise(expr)) => {
                self.walk(expr)?;
                self.code_buf.mark_span(&sst.span);
                self.code_buf.push(IrOp::Raise);
                Ok(())
            }
            SST::Base(Base::Warn(expr)) => {
                self.walk(expr)?;
                self.code_buf.mark_span(&sst.span);
                self.code_buf.push(IrOp::Warn);
                Ok(())
            }
            SST::Base(Base::Effect(symbol, name)) => {
                if sst.span.source().is_builtin_std() {
                    if let Some(reserved_id) =
                        crate::common::effect::builtin_std_effect_id(name)
                    {
                        let index = self.intern_const(Data::effect(reserved_id, name.clone()))?;
                        self.code_buf.push(IrOp::Con(index));
                    } else {
                        let index = self.intern_const(Data::string(name.clone()))?;
                        self.code_buf.push(IrOp::Con(index));
                        self.code_buf.push(IrOp::Effect);
                    }
                } else {
                    let index = self.intern_const(Data::string(name.clone()))?;
                    self.code_buf.push(IrOp::Con(index));
                    self.code_buf.push(IrOp::Effect);
                }
                self.resolve_assign(*symbol)?;
                self.lit(Lit::Unit)
            }
            SST::Base(Base::Builtin(builtin)) => {
                let index = self.intern_const(Data::Builtin(*builtin))?;
                self.code_buf.push(IrOp::Con(index));
                Ok(())
            }
            SST::Base(Base::TypeDecl(_) | Base::EffectAlias(_, _)) => self.lit(Lit::Unit),
            SST::Base(Base::Trait(_) | Base::Impl(_)) => {
                unreachable!("trait and impl declarations are elaborated before bytecode compilation")
            }
            SST::Base(Base::TypeAscribe(expr, _)) => self.walk_expr(expr, in_tail),
        }
    }

    /// Resolves a `Base::Symbol` visited via `walk`, emitting `IrOp::Move`
    /// when static last-use Vaporization proves the local slot is dead after
    /// this read.
    fn symbol_from_walk(&mut self, unique_symbol: UniqueSymbol) -> Result<(), Syntax> {
        let site = self.sym_visit_count;
        self.sym_visit_count += 1;

        if self.self_symbol == Some(unique_symbol) {
            self.code_buf.push(IrOp::LoadSelf);
            return Ok(());
        }

        if let Some(i) = self.scope.local_index(unique_symbol) {
            let idx = checked_u16(i, "Local variable index", None)?;
            if self.move_plan.should_move(site) {
                self.code_buf.push(IrOp::Move(idx));
            } else {
                self.code_buf.push(IrOp::Load(idx));
            }
            Ok(())
        } else if let Some(i) = self.scope.nonlocal_index(unique_symbol) {
            let idx = checked_u16(i, "Capture index", None)?;
            if self.move_plan.should_take_cap(site) {
                self.code_buf.push(IrOp::TakeCap(idx));
            } else {
                self.code_buf.push(IrOp::LoadCap(idx));
            }
            Ok(())
        } else {
            unreachable!("Hoister guarantees every referenced symbol is local or captured")
        }
    }

    /// Resolves a synthetic symbol lookup (never increments `sym_visit_count`).
    fn symbol(&mut self, unique_symbol: UniqueSymbol) -> Result<(), Syntax> {
        if self.self_symbol == Some(unique_symbol) {
            self.code_buf.push(IrOp::LoadSelf);
            return Ok(());
        }

        if let Some(i) = self.scope.local_index(unique_symbol) {
            let idx = checked_u16(i, "Local variable index", None)?;
            self.code_buf.push(IrOp::Load(idx));
            Ok(())
        } else if let Some(i) = self.scope.nonlocal_index(unique_symbol) {
            let idx = checked_u16(i, "Capture index", None)?;
            self.code_buf.push(IrOp::LoadCap(idx));
            Ok(())
        } else {
            unreachable!("Hoister guarantees every referenced symbol is local or captured")
        }
    }

    /// Takes a `Lit` leaf and produces bytecode to load the constant.
    fn lit(&mut self, lit: Lit) -> Result<(), Syntax> {
        let idx = self.intern_const(lit.into_data())?;
        self.code_buf.push(IrOp::Con(idx));
        Ok(())
    }

    /// Lowers a spanned literal, honoring `VarKind::Fractional` resolution for
    /// `Lit::Decimal` (`Data::Float` when float-constrained, exact `Data::Rat` otherwise).
    fn lit_spanned(&mut self, lit: &Lit, span: &Span) -> Result<(), Syntax> {
        let data = match lit {
            Lit::Decimal(pair) => {
                if self.decimal_float_spans.contains(&span.key()) {
                    Data::Float(pair.1)
                } else {
                    Data::rat(pair.0)
                }
            }
            other => other.clone().into_data(),
        };
        let idx = self.intern_const(data)?;
        self.code_buf.push(IrOp::Con(idx));
        Ok(())
    }

    /// A block is a series of expressions where the last is returned.
    /// When the block directly registers any `defer` cleanup (outside nested
    /// blocks or closures), wraps it in `EnterDeferScope` / `ExitDeferScope`
    /// so `defer` runs on lexical block exit rather than call-frame exit.
    fn block(&mut self, children: &[Spanned<SST>], in_tail: bool) -> Result<(), Syntax> {
        if children.is_empty() {
            return self.lit(Lit::Unit);
        }

        let has_defer = block_has_direct_defer(children);
        if has_defer {
            self.code_buf.push(IrOp::EnterDeferScope);
        }
        let body_tail = in_tail && !has_defer;
        let last_idx = children.len() - 1;
        for (idx, child) in children.iter().enumerate() {
            let is_last = idx == last_idx;
            self.walk_expr(child, is_last && body_tail)?;
            if !is_last {
                self.code_buf.push(IrOp::Del);
            }
        }
        if has_defer {
            self.code_buf.push(IrOp::ExitDeferScope);
        }
        Ok(())
    }

    fn tuple(&mut self, tuple: &[Spanned<SST>], span: &Span) -> Result<(), Syntax> {
        let length = checked_u16(tuple.len(), "Tuple length", Some(span))?;
        for item in tuple.iter() {
            self.walk(item)?;
        }
        self.code_buf.push(IrOp::Tuple(length));
        Ok(())
    }

    fn list(&mut self, items: &[Spanned<SST>], span: &Span) -> Result<(), Syntax> {
        let length = checked_u16(items.len(), "List length", Some(span))?;
        for item in items {
            self.walk(item)?;
        }
        self.code_buf.push(IrOp::List(length));
        Ok(())
    }

    fn record(&mut self, fields: &[(String, Spanned<SST>)], span: &Span) -> Result<(), Syntax> {
        if Self::can_fold_const_record(fields, 0) {
            let data = self.eval_const_record(fields)?;
            let idx = self.intern_const(data)?;
            self.code_buf.push(IrOp::Con(idx));
            return Ok(());
        }
        let count = checked_u16(fields.len(), "Record field count", Some(span))?;
        for (name, value) in fields {
            let key_index = self.intern_const(Data::string(name.clone()))?;
            self.code_buf.push(IrOp::Con(key_index));
            self.walk(value)?;
        }
        self.code_buf.push(IrOp::Record(count));
        Ok(())
    }

    fn can_fold_const_record(fields: &[(String, Spanned<SST>)], depth: usize) -> bool {
        if depth > 8 || fields.len() > 64 {
            return false;
        }
        fields
            .iter()
            .all(|(_, v)| Self::can_fold_const_record_val(v, depth + 1))
    }

    fn can_fold_const_record_val(mut expr: &Spanned<SST>, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        while let SST::Base(Base::TypeAscribe(inner, _)) = &expr.item {
            expr = inner.as_ref();
        }
        match &expr.item {
            SST::Base(Base::Lit(lit)) => !matches!(lit, Lit::Regex(_)),
            SST::Base(Base::Builtin(_) | Base::Label(_, _)) => true,
            SST::Base(Base::Record(fs) | Base::NominalRecord(_, fs)) => {
                Self::can_fold_const_record(fs, depth + 1)
            }
            SST::ScopedLambda(sl) => sl.scope.nonlocals.is_empty(),
            _ => false,
        }
    }

    fn eval_const_record(&mut self, fields: &[(String, Spanned<SST>)]) -> Result<Data, Syntax> {
        if fields.is_empty() {
            return Ok(Data::empty_record_shared());
        }
        let mut map = BTreeMap::new();
        for (name, val) in fields {
            let data = self.eval_const_record_val(val)?;
            map.insert(name.clone(), data);
        }
        Ok(Data::record(map))
    }

    fn eval_const_record_val(&mut self, mut expr: &Spanned<SST>) -> Result<Data, Syntax> {
        while let SST::Base(Base::TypeAscribe(inner, _)) = &expr.item {
            expr = inner.as_ref();
        }
        match &expr.item {
            SST::Base(Base::Lit(lit)) => Ok(match lit {
                Lit::Decimal(pair) => {
                    if self.decimal_float_spans.contains(&expr.span.key()) {
                        Data::Float(pair.1)
                    } else {
                        Data::rat(pair.0)
                    }
                }
                other => other.clone().into_data(),
            }),
            SST::Base(Base::Builtin(b)) => Ok(Data::Builtin(*b)),
            SST::Base(Base::Label(_, name)) => Ok(Data::label(name.clone(), Data::Unit)),
            SST::Base(Base::Record(fs) | Base::NominalRecord(_, fs)) => {
                self.eval_const_record(fs)
            }
            SST::ScopedLambda(sl) => {
                let lam = self.compile_lambda_body(
                    &sl.arg,
                    &sl.extra_args,
                    &sl.body,
                    sl.scope.clone(),
                    None,
                )?;
                Ok(Data::Lambda(Arc::new(lam)))
            }
            _ => unreachable!("guarded by can_fold_const_record_val"),
        }
    }

    /// Compiles `{ ..base, k1: v1, ... }`. Evaluates field values first and
    /// `base` last so `{ ..user, age: user.age + 1 }` reads `user.age` safely
    /// and then moves `user` via `Opcode::Move` for zero-copy in-place update.
    fn record_update(
        &mut self,
        base: &Spanned<SST>,
        fields: &[(String, Spanned<SST>)],
        span: &Span,
    ) -> Result<(), Syntax> {
        let count = checked_u16(fields.len(), "RecordUpdate field count", Some(span))?;
        for (name, value) in fields {
            let key_index = self.intern_const(Data::string(name.clone()))?;
            self.code_buf.push(IrOp::Con(key_index));
            self.walk(value)?;
        }
        self.walk(base)?;
        self.code_buf.mark_span(span);
        self.code_buf.push(IrOp::RecordUpdate(count));
        Ok(())
    }

    fn field(&mut self, record: &Spanned<SST>, name: &str, span: &Span) -> Result<(), Syntax> {
        // Move an overwritten field out of a uniquely-owned dead record-update
        // base in-place (`TakeField` / `TakeFieldAt`).
        if let SST::Base(Base::Symbol(sym)) = &record.item {
            let site = self.sym_visit_count;
            if self.move_plan.should_take_field(site) {
                if let Some(i) = self.scope.local_index(*sym) {
                    self.sym_visit_count += 1;
                    let local_idx = checked_u16(i, "Local variable index", None)?;
                    let key_index = self.intern_const(Data::string(name))?;
                    self.code_buf.mark_span(span);
                    if let Some(&slot) = self.field_slots.get(&span.key()) {
                        self.code_buf
                            .push(IrOp::TakeFieldAt(local_idx, slot, key_index));
                    } else {
                        self.code_buf.push(IrOp::TakeField(local_idx, key_index));
                    }
                    return Ok(());
                }
            }
        }
        self.walk(record)?;
        let key_index = self.intern_const(Data::string(name))?;
        if let Some(&slot) = self.field_slots.get(&span.key()) {
            self.code_buf.mark_span(span);
            self.code_buf.push(IrOp::FieldAt(slot, key_index));
        } else {
            self.code_buf.push(IrOp::Con(key_index));
            self.code_buf.mark_span(span);
            self.code_buf.push(IrOp::Field);
        }
        Ok(())
    }

    /// Compiles `mod { ... }` by compiling an immediately-invoked scoped thunk
    /// that evaluates its body and returns a `Data::Record` of its exported
    /// top-level bindings.
    fn module(
        &mut self,
        body: &Spanned<SST>,
        scope: Scope,
        exports: &[(String, UniqueSymbol)],
        span: &Span,
    ) -> Result<(), Syntax> {
        let captures = self.capture_nonlocals(&scope)?;

        self.enter_scope(scope, 1)?;
        {
            self.lambda.captures = captures;
            // Discard unit arg passed to module thunk.
            self.code_buf.push(IrOp::Del);
            self.setup_scope_recursion(body, &[])?;
            let export_syms: Vec<UniqueSymbol> = exports.iter().map(|(_, u)| *u).collect();
            self.move_plan = analyze_scope_moves(
                body,
                &self.scope,
                &export_syms,
                &[],
                &self.field_slots,
                self.allow_take_cap,
            );
            self.walk(body)?;
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            debug_assert_eq!(
                self.scoped_body_visit_count,
                self.move_plan.total_scoped_bodies
            );
            // Discard body's final value; module evaluates to its export record.
            self.code_buf.push(IrOp::Del);

            let export_count = checked_u16(exports.len(), "Module export count", Some(span))?;
            for (name, unique) in exports {
                let key_index = self.intern_const(Data::string(name.clone()))?;
                self.code_buf.push(IrOp::Con(key_index));
                self.symbol(*unique)?;
            }
            self.code_buf.push(IrOp::Record(export_count));

            let locals = self.locals_u16()?;
            self.code_buf.push(IrOp::Return(locals));
            self.finish_lambda()?;
        }
        let lambda = self.exit_scope().lambda;

        // Immediately call the module closure with `()` (`[callee, ()]`).
        let is_zero_cap = lambda.captures.is_empty();
        let lambda_index = self.intern_const(Data::Lambda(Arc::new(lambda)))?;
        if is_zero_cap {
            self.code_buf.push(IrOp::Con(lambda_index));
        } else {
            self.code_buf.push(IrOp::Closure(lambda_index));
        }
        self.lit(Lit::Unit)?;
        self.code_buf.mark_span(span);
        self.code_buf.push(IrOp::Call);
        Ok(())
    }

    fn capture_nonlocals(&mut self, scope: &Scope) -> Result<Vec<Captured>, Syntax> {
        let _ = checked_u16(scope.nonlocals.len(), "Closure capture count", None)?;
        let mut captures = Vec::with_capacity(scope.nonlocals.len());
        for nonlocal in scope.nonlocals.as_slice().iter() {
            let captured = if self.scope.is_local(*nonlocal) {
                let index = self.scope.local_index(*nonlocal).unwrap();
                let idx_u16 = checked_u16(index, "Captured local slot", None)?;
                self.code_buf.push(IrOp::Capture(idx_u16));
                Captured::Local(index)
            } else {
                Captured::Nonlocal(self.scope.nonlocal_index(*nonlocal).unwrap())
            };
            captures.push(captured);
        }
        Ok(captures)
    }

    /// Compiles a strictly one-shot `ScopedHandle` or `ScopedRestart` body
    /// thunk, promoting any dead, definitely-initialized local captures from
    /// `orig_scope.nonlocals` into pre-applied by-move parameters (`Call` /
    /// `CallN`) so Vaporization `Opcode::Move` stays live inside the body.
    fn compile_scoped_body_thunk(
        &mut self,
        orig_scope: &Scope,
        body: &Spanned<SST>,
    ) -> Result<(), Syntax> {
        let body_idx = self.scoped_body_visit_count;
        self.scoped_body_visit_count += 1;
        let moved: Vec<UniqueSymbol> = self.move_plan.moved_body_captures(body_idx).to_vec();

        let mut body_scope = orig_scope.clone();
        for &sym in &moved {
            body_scope.nonlocals.remove(&sym);
            body_scope.locals.push(sym);
        }

        let body_captures = self.capture_nonlocals(&body_scope)?;
        let arity = (1 + moved.len()) as u16;
        self.enter_scope(body_scope, arity)?;
        {
            self.lambda.captures = body_captures;
            // `enter_closure(body_thunk, Data::Unit, None)` pushes `partial_args`
            // forward (`[moved[0], ..., moved[M-1]]`), then `Unit` on top.
            self.code_buf.push(IrOp::Del); // discard unit arg
            for &sym in moved.iter().rev() {
                self.resolve_assign(sym)?;
            }
            self.setup_scope_recursion(body, &moved)?;
            self.move_plan = analyze_scope_moves(
                body,
                &self.scope,
                &[],
                &moved,
                &self.field_slots,
                self.allow_take_cap,
            );
            self.walk_expr(body, true)?;
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            debug_assert_eq!(
                self.scoped_body_visit_count,
                self.move_plan.total_scoped_bodies
            );
            let locals = self.locals_u16()?;
            self.code_buf.push(IrOp::Return(locals));
            self.finish_lambda()?;
        }
        let body_lambda = self.exit_scope().lambda;
        let is_zero_cap = body_lambda.captures.is_empty();
        let body_const_idx = self.intern_const(Data::Lambda(Arc::new(body_lambda)))?;

        if moved.is_empty() {
            if is_zero_cap {
                self.code_buf.push(IrOp::Con(body_const_idx));
            } else {
                self.code_buf.push(IrOp::Closure(body_const_idx));
            }
        } else {
            // Left-to-right ABI: push callee first, then `moved` in forward order.
            if is_zero_cap {
                self.code_buf.push(IrOp::Con(body_const_idx));
            } else {
                self.code_buf.push(IrOp::Closure(body_const_idx));
            }
            for &sym in &moved {
                let i = self
                    .scope
                    .local_index(sym)
                    .expect("moved body capture must be a local of enclosing scope");
                let local_idx = checked_u16(i, "Local variable index", None)?;
                self.code_buf.push(IrOp::Move(local_idx));
            }
            if moved.len() == 1 {
                self.code_buf.push(IrOp::Call);
            } else {
                self.code_buf.push(IrOp::CallN(moved.len() as u8));
            }
        }
        Ok(())
    }

    /// Collects uncaptured local slots bound by `pat` that must be cleared to
    /// `Data::Unit` on fallible arm failure so subsequent arms keep
    /// `Arc::strong_count == 1` for FBIP copy-on-write mutation.
    fn arm_clear_locals(
        &self,
        pat: &Pattern<UniqueSymbol>,
        has_guard: bool,
    ) -> Result<Vec<u16>, Syntax> {
        if !has_guard && !pattern_can_fail_after_binding(pat) {
            return Ok(Vec::new());
        }
        let mut syms = Vec::new();
        collect_pattern_symbols(pat, &mut syms);
        let mut out = Vec::new();
        for sym in syms {
            if !self.move_plan.is_captured(sym) {
                if let Some(idx) = self.scope.local_index(sym) {
                    out.push(checked_u16(idx, "Local variable index", None)?);
                }
            }
        }
        Ok(out)
    }

    fn emit_clear_locals(&mut self, locals: &[u16]) -> Result<(), Syntax> {
        if locals.is_empty() {
            return Ok(());
        }
        let unit_idx = self.intern_const(Data::Unit)?;
        for &local_idx in locals {
            self.code_buf.push(IrOp::Con(unit_idx));
            self.code_buf.push(IrOp::Save(local_idx));
        }
        Ok(())
    }

    /// Compiles an in-language `handle <body> { | Eff pat -> arm_body }` block.
    fn handle(&mut self, handle: &ScopedHandle<Spanned<SST>>, span: &Span) -> Result<(), Syntax> {
        // 1. Compile one-shot body thunk: `([moved...], ()) -> <body>`
        self.compile_scoped_body_thunk(&handle.body_scope, &handle.body)?;

        // 2. Compile dispatch closure:
        //    `(raised_eff, payload, cap_record, internal_decline) -> ...`
        let dispatch_captures = self.capture_nonlocals(&handle.dispatch_scope)?;
        self.enter_scope(handle.dispatch_scope.clone(), 1)?;
        {
            self.lambda.captures = dispatch_captures;
            let mut arm_exprs: Vec<Spanned<SST>> = Vec::with_capacity(handle.arms.len() * 2);
            for a in &handle.arms {
                if let Some(g) = &a.guard {
                    arm_exprs.push(g.clone());
                }
                arm_exprs.push(a.body.clone());
            }
            let mut dispatch_params = vec![
                handle.raised_eff_sym,
                handle.payload_sym,
                handle.decline_sym,
            ];
            if let Some(cap_sym) = handle.cap_sym {
                dispatch_params.push(cap_sym);
            }
            self.setup_scope_recursion(
                &Spanned::new(SST::Base(Base::Block(arm_exprs)), span.clone()),
                &dispatch_params,
            )?;
            self.move_plan =
                analyze_handle_dispatch_moves(
                    &handle.arms,
                    &self.scope,
                    &dispatch_params,
                    &self.field_slots,
                    self.allow_take_cap,
                );
            let locals_count = self.locals_u16()?;

            // Unpack the 4-tuple passed by `Fiber::dispatch_yield`
            self.code_buf.push(IrOp::UnTuple(0));
            self.resolve_assign(handle.raised_eff_sym)?;

            self.code_buf.push(IrOp::UnTuple(1));
            self.resolve_assign(handle.payload_sym)?;

            if let Some(cap_sym) = handle.cap_sym {
                self.code_buf.push(IrOp::UnTuple(2));
                self.resolve_assign(cap_sym)?;
            }

            self.code_buf.push(IrOp::UnTuple(3));
            self.resolve_assign(handle.decline_sym)?;

            self.code_buf.push(IrOp::Del);

            for arm in &handle.arms {
                let arm_next = self.code_buf.new_label();
                let clear_locals = self.arm_clear_locals(&arm.pattern.item, arm.guard.is_some())?;
                let pat_fail = if clear_locals.is_empty() {
                    arm_next
                } else {
                    self.code_buf.new_label()
                };
                match &arm.matcher {
                    HandleArmMatch::Effect(eff_expr) => {
                        self.symbol(handle.raised_eff_sym)?;
                        self.walk(eff_expr)?;
                        self.code_buf.push(IrOp::Equal);
                        self.code_buf.push(IrOp::JumpIfFalse(arm_next));
                    }
                    HandleArmMatch::Raise => {
                        self.symbol(handle.raised_eff_sym)?;
                        self.code_buf.push(IrOp::IsCondition);
                        self.code_buf.push(IrOp::JumpIfFalse(arm_next));
                    }
                    HandleArmMatch::Warn => {
                        self.symbol(handle.raised_eff_sym)?;
                        let warn_idx =
                            self.intern_const(Data::effect(WARNING_EFFECT_ID, "Warning"))?;
                        self.code_buf.push(IrOp::Con(warn_idx));
                        self.code_buf.push(IrOp::Equal);
                        self.code_buf.push(IrOp::JumpIfFalse(arm_next));
                    }
                };

                self.symbol(handle.payload_sym)?;
                self.destructure_fallible(&arm.pattern, pat_fail)?;

                if let Some(guard_expr) = &arm.guard {
                    self.walk(guard_expr)?;
                    self.code_buf.push(IrOp::JumpIfFalse(pat_fail));
                }

                // Matched. Evaluate arm body and tail-return directly.
                self.walk_expr(&arm.body, true)?;
                self.code_buf.push(IrOp::Return(locals_count));

                if !clear_locals.is_empty() {
                    self.code_buf.bind_label(pat_fail);
                    self.emit_clear_locals(&clear_locals)?;
                }
                self.code_buf.bind_label(arm_next);
            }

            // Fallthrough: no arm matched -> invoke internal `decline ()` in tail position.
            self.symbol(handle.decline_sym)?;
            self.lit(Lit::Unit)?;
            self.code_buf.mark_span(span);
            self.code_buf.push(IrOp::Call);
            self.code_buf.push(IrOp::Return(locals_count));
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            debug_assert_eq!(
                self.scoped_body_visit_count,
                self.move_plan.total_scoped_bodies
            );
            self.finish_lambda()?;
        }
        let dispatch_lambda = self.exit_scope().lambda;
        let dispatch_zero_cap = dispatch_lambda.captures.is_empty();
        let dispatch_idx = self.intern_const(Data::Lambda(Arc::new(dispatch_lambda)))?;
        if dispatch_zero_cap {
            self.code_buf.push(IrOp::Con(dispatch_idx));
        } else {
            self.code_buf.push(IrOp::Closure(dispatch_idx));
        }

        self.code_buf.mark_span(span);
        self.code_buf.push(IrOp::Handler);
        Ok(())
    }

    /// Compiles `restart <body> { | <name> <pat> -> <recovery> }`.
    fn restart(
        &mut self,
        restart: &ScopedRestart<Spanned<SST>>,
        span: &Span,
    ) -> Result<(), Syntax> {
        // 1. One-shot body thunk: `([moved...], ()) -> <body>`
        self.compile_scoped_body_thunk(&restart.body_scope, &restart.body)?;

        // 2. Ordered, deduplicated restart names offered by this scope
        let mut names = Vec::new();
        for arm in &restart.arms {
            if !names.iter().any(|n| n == &arm.name) {
                names.push(arm.name.clone());
            }
        }
        let names_data = Data::list(names.into_iter().map(Data::string).collect());
        let names_idx = self.intern_const(names_data)?;
        self.code_buf.push(IrOp::Con(names_idx));

        // 3. Recovery dispatch closure: `(name, arg) -> ...`
        let dispatch_captures = self.capture_nonlocals(&restart.dispatch_scope)?;
        self.enter_scope(restart.dispatch_scope.clone(), 1)?;
        {
            self.lambda.captures = dispatch_captures;
            let arm_bodies: Vec<Spanned<SST>> =
                restart.arms.iter().map(|a| a.body.clone()).collect();
            let dispatch_params = [restart.name_sym, restart.arg_sym];
            self.setup_scope_recursion(
                &Spanned::new(SST::Base(Base::Block(arm_bodies)), span.clone()),
                &dispatch_params,
            )?;
            self.move_plan =
                analyze_restart_dispatch_moves(
                    &restart.arms,
                    &self.scope,
                    &dispatch_params,
                    &self.field_slots,
                    self.allow_take_cap,
                );
            let locals_count = self.locals_u16()?;

            self.code_buf.push(IrOp::UnTuple(0));
            self.resolve_assign(restart.name_sym)?;
            self.code_buf.push(IrOp::UnTuple(1));
            self.resolve_assign(restart.arg_sym)?;
            self.code_buf.push(IrOp::Del);

            for arm in &restart.arms {
                let arm_next = self.code_buf.new_label();
                let clear_locals = self.arm_clear_locals(&arm.pattern.item, false)?;
                let pat_fail = if clear_locals.is_empty() {
                    arm_next
                } else {
                    self.code_buf.new_label()
                };
                self.symbol(restart.name_sym)?;
                let name_idx = self.intern_const(Data::string(arm.name.clone()))?;
                self.code_buf.push(IrOp::Con(name_idx));
                self.code_buf.push(IrOp::Equal);
                self.code_buf.push(IrOp::JumpIfFalse(arm_next));

                self.symbol(restart.arg_sym)?;
                self.destructure_fallible(&arm.pattern, pat_fail)?;

                self.walk_expr(&arm.body, true)?;
                self.code_buf.push(IrOp::Return(locals_count));

                if !clear_locals.is_empty() {
                    self.code_buf.bind_label(pat_fail);
                    self.emit_clear_locals(&clear_locals)?;
                }
                self.code_buf.bind_label(arm_next);
            }

            self.symbol(restart.arg_sym)?;
            self.code_buf.mark_span(span);
            self.code_buf.push(IrOp::MatchFail);
            self.code_buf.push(IrOp::Return(locals_count));
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            debug_assert_eq!(
                self.scoped_body_visit_count,
                self.move_plan.total_scoped_bodies
            );
            self.finish_lambda()?;
        }
        let dispatch_lambda = self.exit_scope().lambda;
        let dispatch_zero_cap = dispatch_lambda.captures.is_empty();
        let dispatch_idx = self.intern_const(Data::Lambda(Arc::new(dispatch_lambda)))?;
        if dispatch_zero_cap {
            self.code_buf.push(IrOp::Con(dispatch_idx));
        } else {
            self.code_buf.push(IrOp::Closure(dispatch_idx));
        }

        self.code_buf.mark_span(span);
        self.code_buf.push(IrOp::Restart);
        Ok(())
    }

    /// Resolves the assignment of a variable.
    fn resolve_assign(&mut self, unique_symbol: UniqueSymbol) -> Result<(), Syntax> {
        if let Some(i) = self.scope.local_index(unique_symbol) {
            let idx = checked_u16(i, "Local variable index", None)?;
            self.code_buf.push(IrOp::Save(idx));
            Ok(())
        } else if let Some(i) = self.scope.nonlocal_index(unique_symbol) {
            let idx = checked_u16(i, "Capture index", None)?;
            self.code_buf.push(IrOp::SaveCap(idx));
            Ok(())
        } else {
            unreachable!("Hoister guarantees every assigned symbol is local or captured")
        }
    }

    /// Destructures an irrefutable pattern into a series of unpack and assign
    /// instructions. Consumes the topmost stack value.
    #[allow(clippy::only_used_in_recursion)]
    fn destructure(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        redeclare: bool,
    ) -> Result<(), Syntax> {
        self.code_buf.mark_span(&pattern.span);

        match &pattern.item {
            Pattern::Wildcard => {
                self.code_buf.push(IrOp::Del);
            }
            Pattern::Symbol(unique_symbol) => {
                self.resolve_assign(*unique_symbol)?;
            }
            Pattern::Lit(expected) => {
                self.lit_spanned(expected, &pattern.span)?;
                self.code_buf.push(IrOp::UnData);
            }
            Pattern::Label(name, inner) => {
                let kind_index = self.intern_const(Data::kind(name.clone()))?;
                self.code_buf.push(IrOp::Con(kind_index));
                self.code_buf.push(IrOp::UnLabel);
                self.destructure(inner, redeclare)?;
            }
            Pattern::Tuple(tuple) => {
                let tuple_len = checked_u16(tuple.len(), "Tuple pattern length", Some(&pattern.span))?;
                let fail_lbl = self.code_buf.new_label();
                let ok_lbl = self.code_buf.new_label();
                self.code_buf.push(IrOp::Copy);
                self.code_buf.push(IrOp::TryTupleLen(tuple_len, fail_lbl));
                self.code_buf.push(IrOp::Del);
                self.code_buf.push(IrOp::Jump(ok_lbl));
                self.code_buf.bind_label(fail_lbl);
                self.code_buf.push(IrOp::MatchFail);
                self.code_buf.bind_label(ok_lbl);

                for (index, sub_pattern) in tuple.iter().enumerate() {
                    self.code_buf.push(IrOp::UnTuple(index as u16));
                    self.destructure(sub_pattern, redeclare)?;
                }
                self.code_buf.push(IrOp::Del);
            }
            Pattern::List { head, rest } => {
                let head_len = checked_u16(head.len(), "List pattern length", Some(&pattern.span))?;
                let len_match = if rest.is_none() {
                    crate::compiler::peephole::ListLenMatch::Exact
                } else {
                    crate::compiler::peephole::ListLenMatch::AtLeast
                };
                let fail_lbl = self.code_buf.new_label();
                let ok_lbl = self.code_buf.new_label();
                self.code_buf.push(IrOp::Copy);
                self.code_buf
                    .push(IrOp::TryListLen(head_len, len_match, fail_lbl));
                self.code_buf.push(IrOp::Del);
                self.code_buf.push(IrOp::Jump(ok_lbl));
                self.code_buf.bind_label(fail_lbl);
                self.code_buf.push(IrOp::MatchFail);
                self.code_buf.bind_label(ok_lbl);

                for (index, sub_pattern) in head.iter().enumerate() {
                    self.code_buf.push(IrOp::UnList(index as u16));
                    self.destructure(sub_pattern, redeclare)?;
                }
                if let Some(rest_pat) = rest {
                    self.code_buf.push(IrOp::UnListSlice(head_len));
                    self.destructure(rest_pat, redeclare)?;
                }
                self.code_buf.push(IrOp::Del);
            }
            Pattern::Record { fields, .. } => {
                let all_slotted = !fields.is_empty()
                    && fields
                        .iter()
                        .all(|(_, sub)| self.field_slots.contains_key(&sub.span.key()));
                if all_slotted {
                    let last_idx = fields.len() - 1;
                    for (i, (name, sub_pattern)) in fields.iter().enumerate() {
                        let slot = self.field_slots[&sub_pattern.span.key()];
                        let key_index = self.intern_const(Data::string(name.clone()))?;
                        if i < last_idx {
                            self.code_buf.push(IrOp::Copy);
                        }
                        self.code_buf.push(IrOp::FieldAt(slot, key_index));
                        self.destructure(sub_pattern, redeclare)?;
                    }
                } else {
                    for (name, sub_pattern) in fields {
                        let key_index = self.intern_const(Data::string(name.clone()))?;
                        self.code_buf.push(IrOp::Con(key_index));
                        self.code_buf.push(IrOp::UnRecord);
                        self.destructure(sub_pattern, redeclare)?;
                    }
                    self.code_buf.push(IrOp::Del);
                }
            }
            Pattern::Typed(inner, _) => self.destructure(inner, redeclare)?,
            Pattern::As(alias, inner) => {
                self.code_buf.push(IrOp::Copy);
                self.resolve_assign(alias.item)?;
                self.destructure(inner, redeclare)?;
            }
            Pattern::Or(_) => {
                return Err(Syntax::error(
                    "Or-pattern `|` is not allowed in irrefutable binding positions",
                    &pattern.span,
                ));
            }
        }
        Ok(())
    }

    /// Destructures a fallible `match`-arm pattern against the top-of-stack
    /// value. On match, consumes the tested value and falls through; on
    /// mismatch, consumes the tested value and jumps to `fail_label`.
    fn destructure_fallible(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        fail_label: LabelId,
    ) -> Result<(), Syntax> {
        self.code_buf.mark_span(&pattern.span);

        match &pattern.item {
            Pattern::Wildcard => {
                self.code_buf.push(IrOp::Del);
            }
            Pattern::Symbol(unique_symbol) => {
                self.resolve_assign(*unique_symbol)?;
            }
            Pattern::Lit(expected) => {
                self.lit_spanned(expected, &pattern.span)?;
                self.code_buf.push(IrOp::TryUnData(fail_label));
            }
            Pattern::Label(name, inner) => {
                let kind_index = self.intern_const(Data::kind(name.clone()))?;
                self.code_buf.push(IrOp::Con(kind_index));
                self.code_buf.push(IrOp::TryUnLabel(fail_label));
                self.destructure_fallible(inner, fail_label)?;
            }
            Pattern::Tuple(elems) => {
                let len = checked_u16(elems.len(), "Tuple pattern length", Some(&pattern.span))?;
                self.code_buf.push(IrOp::TryTupleLen(len, fail_label));

                let inner_fail = self.code_buf.new_label();
                let mut has_inner = false;
                for (index, sub_pattern) in elems.iter().enumerate() {
                    self.code_buf.push(IrOp::UnTuple(index as u16));
                    self.destructure_fallible(sub_pattern, inner_fail)?;
                    has_inner = true;
                }
                // Matched every element: pop the parent tuple.
                self.code_buf.push(IrOp::Del);

                if has_inner {
                    let skip_cleanup = self.code_buf.new_label();
                    self.code_buf.push(IrOp::Jump(skip_cleanup));
                    self.code_buf.bind_label(inner_fail);
                    // Cleanup trampoline: pop parent tuple before jumping to outer failure target.
                    self.code_buf.push(IrOp::Del);
                    self.code_buf.push(IrOp::Jump(fail_label));
                    self.code_buf.bind_label(skip_cleanup);
                }
            }
            Pattern::List { head, rest } => {
                let head_len = checked_u16(head.len(), "List pattern length", Some(&pattern.span))?;
                let len_match = if rest.is_none() {
                    crate::compiler::peephole::ListLenMatch::Exact
                } else {
                    crate::compiler::peephole::ListLenMatch::AtLeast
                };
                self.code_buf
                    .push(IrOp::TryListLen(head_len, len_match, fail_label));

                let inner_fail = self.code_buf.new_label();
                let mut has_inner = false;
                for (index, sub_pattern) in head.iter().enumerate() {
                    self.code_buf.push(IrOp::UnList(index as u16));
                    self.destructure_fallible(sub_pattern, inner_fail)?;
                    has_inner = true;
                }
                if let Some(rest_pat) = rest {
                    self.code_buf.push(IrOp::UnListSlice(head_len));
                    self.destructure_fallible(rest_pat, inner_fail)?;
                    has_inner = true;
                }
                self.code_buf.push(IrOp::Del);

                if has_inner {
                    let skip_cleanup = self.code_buf.new_label();
                    self.code_buf.push(IrOp::Jump(skip_cleanup));
                    self.code_buf.bind_label(inner_fail);
                    self.code_buf.push(IrOp::Del);
                    self.code_buf.push(IrOp::Jump(fail_label));
                    self.code_buf.bind_label(skip_cleanup);
                }
            }
            Pattern::Record { fields, .. } => {
                let inner_fail = self.code_buf.new_label();
                if fields.is_empty() {
                    // Verify top-of-stack is a Record before matching `{}`.
                    self.code_buf.push(IrOp::Copy);
                    self.code_buf.push(IrOp::IsRecord);
                    self.code_buf.push(IrOp::JumpIfFalse(inner_fail));
                }
                for (name, sub_pattern) in fields {
                    let key_index = self.intern_const(Data::string(name.clone()))?;
                    self.code_buf.push(IrOp::Con(key_index));
                    self.code_buf.push(IrOp::TryRecordField(inner_fail));
                    self.destructure_fallible(sub_pattern, inner_fail)?;
                }
                self.code_buf.push(IrOp::Del);

                let skip_cleanup = self.code_buf.new_label();
                self.code_buf.push(IrOp::Jump(skip_cleanup));
                self.code_buf.bind_label(inner_fail);
                self.code_buf.push(IrOp::Del);
                self.code_buf.push(IrOp::Jump(fail_label));
                self.code_buf.bind_label(skip_cleanup);
            }
            Pattern::Typed(inner, _) => self.destructure_fallible(inner, fail_label)?,
            Pattern::As(alias, inner) => {
                self.code_buf.push(IrOp::Copy);
                self.resolve_assign(alias.item)?;
                self.destructure_fallible(inner, fail_label)?;
            }
            Pattern::Or(alts) => self.destructure_fallible_or(alts, fail_label)?,
        }
        Ok(())
    }

    #[inline(never)]
    fn destructure_fallible_or(
        &mut self,
        alts: &[Spanned<Pattern<UniqueSymbol>>],
        fail_label: LabelId,
    ) -> Result<(), Syntax> {
        if alts.is_empty() {
            self.code_buf.push(IrOp::Del);
            self.code_buf.push(IrOp::Jump(fail_label));
            return Ok(());
        }
        if alts.len() == 1 {
            return self.destructure_fallible(&alts[0], fail_label);
        }
        // Non-duplicating O(pattern size) join-point lowering using existing
        // opcodes: stack height is H+1 entering each alt and H at both
        // `join_ok` (match) and `fail_label` (mismatch).
        let join_ok = self.code_buf.new_label();
        let last_idx = alts.len() - 1;
        for (idx, alt) in alts.iter().enumerate() {
            if idx < last_idx {
                let next_alt = self.code_buf.new_label();
                let alt_clear = self.arm_clear_locals(&alt.item, false)?;
                self.code_buf.push(IrOp::Copy);
                self.destructure_fallible(alt, next_alt)?;
                self.code_buf.push(IrOp::Del);
                self.code_buf.push(IrOp::Jump(join_ok));
                self.code_buf.bind_label(next_alt);
                self.emit_clear_locals(&alt_clear)?;
            } else {
                self.destructure_fallible(alt, fail_label)?;
            }
        }
        self.code_buf.bind_label(join_ok);
        Ok(())
    }

    fn match_expr(
        &mut self,
        scrutinee: &Spanned<SST>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        match_span: &Span,
        in_tail: bool,
    ) -> Result<(), Syntax> {
        self.walk(scrutinee)?;

        let match_end = self.code_buf.new_label();

        for arm in arms {
            let next_arm = self.code_buf.new_label();
            let clear_locals = self.arm_clear_locals(&arm.pattern.item, arm.guard.is_some())?;
            self.code_buf.push(IrOp::Copy);
            self.destructure_fallible(&arm.pattern, next_arm)?;

            if let Some(guard) = &arm.guard {
                self.walk(guard)?;
                self.code_buf.mark_span(&guard.span);
                self.code_buf.push(IrOp::JumpIfFalse(next_arm));
            }

            self.code_buf.push(IrOp::Del);
            self.walk_expr(&arm.body, in_tail)?;
            self.code_buf.push(IrOp::Jump(match_end));

            self.code_buf.bind_label(next_arm);
            self.emit_clear_locals(&clear_locals)?;
        }

        self.code_buf.mark_span(match_span);
        self.code_buf.push(IrOp::MatchFail);
        self.code_buf.bind_label(match_end);
        Ok(())
    }

    /// Assign a value to a variable.
    fn assign(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        expression: &Spanned<SST>,
    ) -> Result<(), Syntax> {
        if let Some(target_sym) = unwrap_typed_symbol(&pattern.item) {
            if self.load_self_candidates.contains(&target_sym) {
                let mut unwrapped = expression;
                while let SST::Base(Base::TypeAscribe(inner, _)) = &unwrapped.item {
                    unwrapped = inner;
                }
                if let SST::ScopedLambda(sl) = &unwrapped.item {
                    let ScopedLambda {
                        arg,
                        extra_args,
                        body,
                        scope,
                    } = &**sl;
                    // Tier 1 cycle elimination: drop self from captures and
                    // emit `LoadSelf`/`CallSelf*`/`TailCallSelf*` inside the lambda body.
                    let mut trimmed_scope = scope.clone();
                    trimmed_scope.nonlocals.remove(&target_sym);
                    if extra_args.is_empty() {
                        if let Some(tuple_elems) = unwrap_flat_tuple_pattern(&arg.item) {
                            let mut found_self_call = false;
                            if all_self_refs_are_tuple_calls(
                                body,
                                target_sym,
                                tuple_elems.len(),
                                false,
                                &mut found_self_call,
                            ) && found_self_call
                            {
                                self.lambda_with_self_tuple_worker(
                                    arg,
                                    tuple_elems,
                                    body,
                                    trimmed_scope,
                                    target_sym,
                                )?;
                                self.destructure(pattern, false)?;
                                return self.lit(Lit::Unit);
                            }
                        }
                    }
                    self.lambda_with_self(arg, extra_args, body, trimmed_scope, Some(target_sym))?;
                    self.destructure(pattern, false)?;
                    return self.lit(Lit::Unit);
                }
                self.walk(unwrapped)?;
                self.destructure(pattern, false)?;
                return self.lit(Lit::Unit);
            }
        }

        self.walk(expression)?;
        self.destructure(pattern, false)?;
        self.lit(Lit::Unit)
    }

    fn compile_lambda_body(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        extra_args: &[Spanned<Pattern<UniqueSymbol>>],
        expression: &Spanned<SST>,
        scope: Scope,
        self_symbol: Option<UniqueSymbol>,
    ) -> Result<Lambda, Syntax> {
        let arity = u16::try_from(1 + extra_args.len()).map_err(|_| {
            Syntax::error("Function arity exceeds maximum (255)", &pattern.span)
        })?;
        let captures = self.capture_nonlocals(&scope)?;

        self.enter_scope(scope, arity)?;
        {
            self.self_symbol = self_symbol;
            self.lambda.captures = captures;

            // Match arguments in reverse (`[arg_0, ..., arg_{arity-1}]` sits on
            // the stack with `arg_{arity-1}` on top, matching left-to-right pushes
            // and zero-copy `TailCallSelfN` in-place frame reuse).
            for extra in extra_args.iter().rev() {
                self.destructure(extra, true)?;
            }
            self.destructure(pattern, true)?;

            // Analyze nested recursive closures and last-use move sites
            let mut param_syms = Vec::new();
            collect_pattern_symbols(&pattern.item, &mut param_syms);
            for extra in extra_args {
                collect_pattern_symbols(&extra.item, &mut param_syms);
            }
            self.setup_scope_recursion(expression, &param_syms)?;
            self.move_plan = analyze_scope_moves(
                expression,
                &self.scope,
                &[],
                &param_syms,
                &self.field_slots,
                self.allow_take_cap,
            );

            // Walk the function body in tail position
            self.walk_expr(expression, true)?;
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            debug_assert_eq!(
                self.scoped_body_visit_count,
                self.move_plan.total_scoped_bodies
            );

            let locals = self.locals_u16()?;
            self.code_buf.push(IrOp::Return(locals));
            self.finish_lambda()?;
        }
        Ok(self.exit_scope().lambda)
    }

    fn lambda_with_self(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        extra_args: &[Spanned<Pattern<UniqueSymbol>>],
        expression: &Spanned<SST>,
        scope: Scope,
        self_symbol: Option<UniqueSymbol>,
    ) -> Result<(), Syntax> {
        let lambda =
            self.compile_lambda_body(pattern, extra_args, expression, scope, self_symbol)?;

        let is_zero_cap = lambda.captures.is_empty();
        let lambda_index = self.intern_const(Data::Lambda(Arc::new(lambda)))?;
        if is_zero_cap {
            self.code_buf.push(IrOp::Con(lambda_index));
        } else {
            self.code_buf.push(IrOp::Closure(lambda_index));
        }

        Ok(())
    }

    /// Compiles a Tier-1 self-recursive tuple-parameter lambda
    /// (`f = (p0, ..., p_{k-1}) -> ... f (e0, ..., e_{k-1})`) as a thin unary
    /// wrapper that unpacks the external tuple once and tail-calls an internal
    /// `k`-arity worker lambda whose recursive calls emit `CallSelfN(k)` /
    /// `TailCallSelfN(k)` directly with zero intermediate `SharedTuple`
    /// allocation.
    ///
    /// Arguments are evaluated left-to-right (`e0`, ..., `e_{k-1}`, leaving
    /// `e_{k-1}` on top of the stack), and the worker destructures its
    /// guaranteed-infallible `Symbol`/`Wildcard` parameters in reverse
    /// (`p_{k-1}` down to `p0`), preserving exact evaluation order and
    /// `vaporize.rs` site parity.
    fn lambda_with_self_tuple_worker(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        tuple_elems: &[Spanned<Pattern<UniqueSymbol>>],
        expression: &Spanned<SST>,
        scope: Scope,
        self_symbol: UniqueSymbol,
    ) -> Result<(), Syntax> {
        let k = tuple_elems.len();
        let wrapper_captures = self.capture_nonlocals(&scope)?;
        let worker_captures: Vec<Captured> = (0..scope.nonlocals.len())
            .map(Captured::Nonlocal)
            .collect();

        self.enter_scope(scope, k as u16)?;
        {
            self.self_symbol = Some(self_symbol);
            self.self_tuple_arity = Some(k);
            self.lambda.captures = worker_captures;

            // Worker receives `[e0, ..., e_{k-1}]` with `e_{k-1}` on top.
            for elem in tuple_elems.iter().rev() {
                self.destructure(elem, true)?;
            }

            let mut param_syms = Vec::with_capacity(k);
            for elem in tuple_elems {
                collect_pattern_symbols(&elem.item, &mut param_syms);
            }
            self.setup_scope_recursion(expression, &param_syms)?;
            self.move_plan = analyze_scope_moves(
                expression,
                &self.scope,
                &[],
                &param_syms,
                &self.field_slots,
                self.allow_take_cap,
            );
            self.walk_expr(expression, true)?;
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            debug_assert_eq!(
                self.scoped_body_visit_count,
                self.move_plan.total_scoped_bodies
            );

            let locals = self.locals_u16()?;
            self.code_buf.push(IrOp::Return(locals));
            self.finish_lambda()?;
        }
        let worker_lambda = self.exit_scope().lambda;
        let worker_is_zero_cap = worker_lambda.captures.is_empty();

        // Build the unary ABI wrapper: unpacks the `k`-tuple once, moves all
        // `k` elements out of its locals to preserve FBIP CoW unique ownership,
        // and tail-calls `worker_lambda`.
        let mut wrapper_lambda = Lambda::empty();
        wrapper_lambda.arity = 1;
        wrapper_lambda.decls = k;
        wrapper_lambda.captures = wrapper_captures;
        let worker_idx = wrapper_lambda.index_data(Data::Lambda(Arc::new(worker_lambda))) as u16;

        let mut buf = CodeBuf::new();
        let fail_lbl = buf.new_label();
        let ok_lbl = buf.new_label();
        buf.mark_span(&pattern.span);
        buf.push(IrOp::Copy);
        buf.push(IrOp::TryTupleLen(k as u16, fail_lbl));
        buf.push(IrOp::Del);
        buf.push(IrOp::Jump(ok_lbl));
        buf.bind_label(fail_lbl);
        buf.mark_span(&pattern.span);
        buf.push(IrOp::MatchFail);
        buf.bind_label(ok_lbl);
        for i in 0..k {
            buf.push(IrOp::UnTuple(i as u16));
            buf.push(IrOp::Save(i as u16));
        }
        buf.push(IrOp::Del);
        if worker_is_zero_cap {
            buf.push(IrOp::Con(worker_idx));
        } else {
            buf.push(IrOp::Closure(worker_idx));
        }
        for i in 0..k {
            buf.push(IrOp::Move(i as u16));
        }
        buf.mark_span(&pattern.span);
        buf.push(IrOp::TailCallN(k as u8, k as u16));
        buf.push(IrOp::Return(k as u16));
        buf.optimize(&wrapper_lambda.constants);
        buf.lower_into(&mut wrapper_lambda)?;

        let wrapper_is_zero_cap = wrapper_lambda.captures.is_empty();
        let wrapper_idx = self.intern_const(Data::Lambda(Arc::new(wrapper_lambda)))?;
        if wrapper_is_zero_cap {
            self.code_buf.push(IrOp::Con(wrapper_idx));
        } else {
            self.code_buf.push(IrOp::Closure(wrapper_idx));
        }
        Ok(())
    }

    /// Flattens nested `Base::Call` chains up to 255 arguments and emits
    /// `Call`/`TailCall`/`CallN`/`TailCallN` or Tier-1 direct self-recursion
    /// `CallSelf`/`TailCallSelf`/`CallSelfN`/`TailCallSelfN`.
    ///
    /// Callee and arguments are evaluated strictly left-to-right (`head`, then
    /// `arg_0`, ..., `arg_{n-1}`), matching `vaporize.rs`, tuples, binary
    /// operators, and `docs/reference.md`.
    fn call(&mut self, fun: &Spanned<SST>, arg: &Spanned<SST>, in_tail: bool) -> Result<(), Syntax> {
        // Collect call chain arguments: `((f a0) a1)` yields `args_rev = [a1, a0]`
        // and `head = f`; iterating `args_rev.iter().rev()` yields `[a0, a1]`.
        let mut args_rev: Vec<&Spanned<SST>> = vec![arg];
        let mut head = fun;
        while args_rev.len() < 255 {
            if let SST::Base(Base::Call(inner_fun, inner_arg)) = &head.item {
                args_rev.push(inner_arg);
                head = inner_fun;
            } else {
                break;
            }
        }
        let argc = args_rev.len();
        let full_span = Span::combine(&head.span, &arg.span);

        // Tier-1 direct self-recursive call (flattened tuple worker OR exact arity).
        if let SST::Base(Base::Symbol(sym)) = &head.item {
            if self.self_symbol == Some(*sym) {
                if let (1, Some(k)) = (argc, self.self_tuple_arity) {
                    if let SST::Base(Base::Tuple(tuple_args)) = &args_rev[0].item {
                        if tuple_args.len() == k {
                            // Preserve exact preorder `Base::Symbol` site index parity with `vaporize.rs` (`head` first).
                            self.sym_visit_count += 1;
                            for elem in tuple_args {
                                self.walk(elem)?;
                            }
                            self.code_buf.mark_span(&full_span);
                            if in_tail {
                                let locals = self.locals_u16()?;
                                self.code_buf.push(IrOp::TailCallSelfN(k as u8, locals));
                            } else {
                                self.code_buf.push(IrOp::CallSelfN(k as u8));
                            }
                            return Ok(());
                        }
                    }
                }
                if self.self_tuple_arity.is_none() && argc == self.lambda.arity as usize {
                    // Preserve exact preorder `Base::Symbol` site index parity with `vaporize.rs` (`head` first).
                    self.sym_visit_count += 1;
                    for a in args_rev.iter().rev() {
                        self.walk(a)?;
                    }
                    self.code_buf.mark_span(&full_span);
                    if in_tail {
                        let locals = self.locals_u16()?;
                        if argc == 1 {
                            self.code_buf.push(IrOp::TailCallSelf(locals));
                        } else {
                            self.code_buf.push(IrOp::TailCallSelfN(argc as u8, locals));
                        }
                    } else if argc == 1 {
                        self.code_buf.push(IrOp::CallSelf);
                    } else {
                        self.code_buf.push(IrOp::CallSelfN(argc as u8));
                    }
                    return Ok(());
                }
            }
        }

        self.walk(head)?;
        for a in args_rev.iter().rev() {
            self.walk(a)?;
        }

        self.code_buf.mark_span(&full_span);
        if in_tail {
            let locals = self.locals_u16()?;
            if argc == 1 {
                self.code_buf.push(IrOp::TailCall(locals));
            } else {
                self.code_buf.push(IrOp::TailCallN(argc as u8, locals));
            }
        } else if argc == 1 {
            self.code_buf.push(IrOp::Call);
        } else {
            self.code_buf.push(IrOp::CallN(argc as u8));
        }
        Ok(())
    }

    fn binop(
        &mut self,
        op: BinOp,
        left: &Spanned<SST>,
        right: &Spanned<SST>,
        in_tail: bool,
    ) -> Result<(), Syntax> {
        let span = Span::combine(&left.span, &right.span);
        if op == BinOp::SmartMatch || op == BinOp::Mod {
            let builtin = if op == BinOp::Mod {
                Builtin::ModEuclid
            } else {
                Builtin::SmartMatch
            };
            let idx = self.intern_const(Data::Builtin(builtin))?;
            self.code_buf.push(IrOp::Con(idx));
            self.walk(left)?;
            self.walk(right)?;
            self.code_buf.mark_span(&span);
            self.code_buf.push(IrOp::Tuple(2));
            if in_tail {
                let locals = self.locals_u16()?;
                self.code_buf.push(IrOp::TailCall(locals));
            } else {
                self.code_buf.push(IrOp::Call);
            }
            return Ok(());
        }
        self.walk(left)?;
        self.walk(right)?;
        self.code_buf.mark_span(&span);
        let ir = match op {
            BinOp::Add => IrOp::Add,
            BinOp::Sub => IrOp::Sub,
            BinOp::Concat => IrOp::Concat,
            BinOp::SeqConcat => IrOp::SeqConcat,
            BinOp::Mul => IrOp::Mul,
            BinOp::Div => IrOp::Div,
            BinOp::Rem => IrOp::Rem,
            BinOp::Pow => IrOp::Pow,
            BinOp::Equal => IrOp::Equal,
            BinOp::NotEqual => IrOp::NotEqual,
            BinOp::Less => IrOp::Less,
            BinOp::Greater => IrOp::Greater,
            BinOp::LessEqual => IrOp::LessEqual,
            BinOp::GreaterEqual => IrOp::GreaterEqual,
            BinOp::Mod | BinOp::SmartMatch => unreachable!(),
        };
        self.code_buf.push(ir);
        Ok(())
    }

    fn unary_op(&mut self, op: UnaryOp, expr: &Spanned<SST>) -> Result<(), Syntax> {
        self.walk(expr)?;
        self.code_buf.mark_span(&expr.span);
        match op {
            UnaryOp::Neg => self.code_buf.push(IrOp::Neg),
            UnaryOp::Pos => {}
        }
        Ok(())
    }

    fn if_expr(
        &mut self,
        cond: &Spanned<SST>,
        then_branch: &Spanned<SST>,
        else_branch: &Spanned<SST>,
        in_tail: bool,
    ) -> Result<(), Syntax> {
        let else_lbl = self.code_buf.new_label();
        let end_lbl = self.code_buf.new_label();

        self.walk(cond)?;
        self.code_buf.mark_span(&cond.span);
        self.code_buf.push(IrOp::JumpIfFalse(else_lbl));

        self.walk_expr(then_branch, in_tail)?;
        self.code_buf.push(IrOp::Jump(end_lbl));

        self.code_buf.bind_label(else_lbl);
        self.walk_expr(else_branch, in_tail)?;
        self.code_buf.bind_label(end_lbl);
        Ok(())
    }
}

struct ScopeRecursion {
    load_self: HashSet<UniqueSymbol>,
    rec_group_locals: Vec<usize>,
}

/// Identifies recursive closure cycles within a single lexical scope (ADR-0003).
///
/// - **Tier 1 (`load_self`)**: Immutable single-definition functions that only
///   reference themselves directly (not via any sibling cycle and not captured
///   by a deeper nested closure).
/// - **Tier 2 (`rec_group_locals`)**: Immutable single-definition functions
///   participating in a mutual recursion cycle (`even`/`odd`) or captured by a
///   nested closure inside themselves, which are backed by a cycle-free
///   `RecGroup` with `Weak` intra-group back-edges.
fn analyze_scope_cycles(
    body: &Spanned<SST>,
    scope: &Scope,
    pre_assigned: &[UniqueSymbol],
) -> ScopeRecursion {
    let mut write_counts: HashMap<UniqueSymbol, usize> = HashMap::new();
    for &sym in pre_assigned {
        *write_counts.entry(sym).or_insert(0) += 1;
    }
    let mut lambda_defs: Vec<(UniqueSymbol, &ScopedLambda<Spanned<SST>>)> = Vec::new();

    collect_writes_and_defs(body, scope, true, &mut write_counts, &mut lambda_defs);

    // Only single-definition, never-mutated local lambda bindings qualify.
    let candidates: Vec<(UniqueSymbol, &ScopedLambda<Spanned<SST>>)> = lambda_defs
        .into_iter()
        .filter(|(sym, _)| write_counts.get(sym) == Some(&1))
        .collect();

    if candidates.is_empty() {
        return ScopeRecursion {
            load_self: HashSet::new(),
            rec_group_locals: Vec::new(),
        };
    }

    let n = candidates.len();
    let mut sym_to_idx: HashMap<UniqueSymbol, usize> = HashMap::new();
    for (idx, (sym, _)) in candidates.iter().enumerate() {
        sym_to_idx.insert(*sym, idx);
    }

    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut has_self_loop: Vec<bool> = vec![false; n];
    for (u, (_, sl)) in candidates.iter().enumerate() {
        let mut targets = Vec::new();
        for &nonlocal in sl.scope.nonlocals.as_slice() {
            if let Some(&v) = sym_to_idx.get(&nonlocal) {
                if v == u {
                    has_self_loop[u] = true;
                }
                targets.push(v);
            }
        }
        adj.push(targets);
    }

    // Iterative Tarjan's Strongly Connected Components in O(V + E) time and O(V)
    // heap space (no recursion, no O(N^4) pairwise reachability blowup).
    let sccs = tarjan_scc_iterative(n, &adj);
    let mut in_mutual_cycle = vec![false; n];
    let mut in_any_cycle = vec![false; n];
    for comp in sccs {
        if comp.len() > 1 {
            for u in comp {
                in_mutual_cycle[u] = true;
                in_any_cycle[u] = true;
            }
        } else if let Some(&u) = comp.first() {
            if has_self_loop[u] {
                in_any_cycle[u] = true;
            }
        }
    }

    let mut load_self = HashSet::new();
    let mut rec_group_locals = Vec::new();

    for (u, (sym, sl)) in candidates.iter().enumerate() {
        if !in_any_cycle[u] {
            continue;
        }

        // Check if a deeper nested closure/module/handle inside `sl.body`
        // captures `sym` (in which case `Opcode::LoadSelf` wouldn't refer to `sym`).
        let captured_by_nested = captures_in_nested_scopes(&sl.body, *sym);

        if !in_mutual_cycle[u] && !captured_by_nested {
            load_self.insert(*sym);
        } else if let Some(local_idx) = scope.local_index(*sym) {
            rec_group_locals.push(local_idx);
        }
    }

    rec_group_locals.sort_unstable();
    rec_group_locals.dedup();

    ScopeRecursion {
        load_self,
        rec_group_locals,
    }
}

/// Iterative Tarjan's Strongly Connected Components algorithm running in
/// `O(V + E)` time and `O(V)` heap stack space.
fn tarjan_scc_iterative(n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNVISITED: usize = usize::MAX;
    let mut index_of = vec![UNVISITED; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut next_index = 0usize;
    let mut sccs = Vec::new();

    for start in 0..n {
        if index_of[start] != UNVISITED {
            continue;
        }
        index_of[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, edge_pos)) = call_stack.last_mut() {
            let v_node = *v;
            if *edge_pos < adj[v_node].len() {
                let w = adj[v_node][*edge_pos];
                *edge_pos += 1;
                if index_of[w] == UNVISITED {
                    index_of[w] = next_index;
                    lowlink[w] = next_index;
                    next_index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v_node] = lowlink[v_node].min(index_of[w]);
                }
            } else {
                call_stack.pop();
                if lowlink[v_node] == index_of[v_node] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v_node {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
                if let Some((parent, _)) = call_stack.last() {
                    let p = *parent;
                    lowlink[p] = lowlink[p].min(lowlink[v_node]);
                }
            }
        }
    }

    sccs
}

fn count_pattern_writes(pattern: &Pattern<UniqueSymbol>, counts: &mut HashMap<UniqueSymbol, usize>) {
    match pattern {
        Pattern::Symbol(sym) => {
            *counts.entry(*sym).or_insert(0) += 1;
        }
        Pattern::Label(_, inner) => count_pattern_writes(&inner.item, counts),
        Pattern::Tuple(elems) => {
            for elem in elems {
                count_pattern_writes(&elem.item, counts);
            }
        }
        Pattern::List { head, rest } => {
            for elem in head {
                count_pattern_writes(&elem.item, counts);
            }
            if let Some(rest_pat) = rest {
                count_pattern_writes(&rest_pat.item, counts);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, pat) in fields {
                count_pattern_writes(&pat.item, counts);
            }
        }
        Pattern::Typed(inner, _) => count_pattern_writes(&inner.item, counts),
        Pattern::As(alias, inner) => {
            *counts.entry(alias.item).or_insert(0) += 1;
            count_pattern_writes(&inner.item, counts);
        }
        Pattern::Or(alts) => {
            if let Some(first) = alts.first() {
                count_pattern_writes(&first.item, counts);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn collect_writes_and_defs<'a>(
    sst: &'a Spanned<SST>,
    scope: &Scope,
    in_this_scope: bool,
    write_counts: &mut HashMap<UniqueSymbol, usize>,
    lambda_defs: &mut Vec<(UniqueSymbol, &'a ScopedLambda<Spanned<SST>>)>,
) {
    match &sst.item {
        SST::Base(base) => match base {
            Base::Wildcard
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Lit(_)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
            Base::TypeDecl(td) => {
                match &td.body {
                    crate::construct::tree::TypeDeclBody::Contract {
                        predicate,
                        check_sym,
                        ..
                    } => {
                        *write_counts.entry(*check_sym).or_insert(0) += 1;
                        collect_writes_and_defs(predicate, scope, false, write_counts, lambda_defs);
                    }
                    crate::construct::tree::TypeDeclBody::Record {
                        contract: Some(c), ..
                    } => {
                        *write_counts.entry(c.check_sym).or_insert(0) += 1;
                        collect_writes_and_defs(
                            &c.predicate,
                            scope,
                            false,
                            write_counts,
                            lambda_defs,
                        );
                    }
                    _ => {}
                }
            }
            Base::Effect(sym, _) => {
                *write_counts.entry(*sym).or_insert(0) += 1;
            }
            Base::EffectAlias(_, _) => {}
            Base::Trait(decl) => {
                *write_counts.entry(decl.sym.item).or_insert(0) += 1;
                for m in &decl.methods {
                    *write_counts.entry(m.sym.item).or_insert(0) += 1;
                }
            }
            Base::Impl(decl) => {
                *write_counts.entry(decl.dict_sym).or_insert(0) += 1;
                for (_, _, expr) in &decl.methods {
                    collect_writes_and_defs(expr, scope, in_this_scope, write_counts, lambda_defs);
                }
            }
            Base::Tuple(items) | Base::List(items) | Base::Block(items) => {
                for item in items {
                    collect_writes_and_defs(item, scope, in_this_scope, write_counts, lambda_defs);
                }
            }
            Base::Record(fields)
            | Base::NominalRecord(_, fields)
            | Base::NominalRecordDefaults(_, fields) => {
                for (_, val) in fields {
                    collect_writes_and_defs(val, scope, in_this_scope, write_counts, lambda_defs);
                }
            }
            Base::RecordUpdate(base, fields) | Base::NominalRecordUpdate(_, base, fields) => {
                for (_, val) in fields {
                    collect_writes_and_defs(val, scope, in_this_scope, write_counts, lambda_defs);
                }
                collect_writes_and_defs(base, scope, in_this_scope, write_counts, lambda_defs);
            }
            Base::Field(rec, _)
            | Base::Module(rec, _)
            | Base::UnaryOp(_, rec)
            | Base::TypeAscribe(rec, _)
            | Base::Raise(rec)
            | Base::Warn(rec)
            | Base::Defer(rec) => {
                collect_writes_and_defs(rec, scope, in_this_scope, write_counts, lambda_defs);
            }
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                collect_writes_and_defs(a, scope, in_this_scope, write_counts, lambda_defs);
                collect_writes_and_defs(b, scope, in_this_scope, write_counts, lambda_defs);
            }
            Base::If(c, t, e) => {
                collect_writes_and_defs(c, scope, in_this_scope, write_counts, lambda_defs);
                collect_writes_and_defs(t, scope, in_this_scope, write_counts, lambda_defs);
                collect_writes_and_defs(e, scope, in_this_scope, write_counts, lambda_defs);
            }
            Base::Match(scrutinee, arms) => {
                collect_writes_and_defs(scrutinee, scope, in_this_scope, write_counts, lambda_defs);
                for arm in arms {
                    count_pattern_writes(&arm.pattern.item, write_counts);
                    if let Some(guard) = &arm.guard {
                        collect_writes_and_defs(guard, scope, in_this_scope, write_counts, lambda_defs);
                    }
                    collect_writes_and_defs(&arm.body, scope, in_this_scope, write_counts, lambda_defs);
                }
            }
            Base::Restart { body, arms } => {
                collect_writes_and_defs(body, scope, false, write_counts, lambda_defs);
                for arm in arms {
                    count_pattern_writes(&arm.pattern.item, write_counts);
                    collect_writes_and_defs(&arm.body, scope, false, write_counts, lambda_defs);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_writes_and_defs(body, scope, false, write_counts, lambda_defs);
                for arm in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &arm.kind {
                        collect_writes_and_defs(eff, scope, false, write_counts, lambda_defs);
                    }
                    count_pattern_writes(&arm.pattern.item, write_counts);
                    if let Some(g) = &arm.guard {
                        collect_writes_and_defs(g, scope, false, write_counts, lambda_defs);
                    }
                    collect_writes_and_defs(&arm.body, scope, false, write_counts, lambda_defs);
                }
            }
            Base::Assign(pattern, expr)
            | Base::DeclareMut(pattern, expr)
            | Base::MutAssign(pattern, expr) => {
                count_pattern_writes(&pattern.item, write_counts);
                if in_this_scope {
                    if let Some(sym) = unwrap_typed_symbol(&pattern.item) {
                        if scope.is_local(sym) {
                            let mut inner_expr = expr.as_ref();
                            while let SST::Base(Base::TypeAscribe(inner, _)) = &inner_expr.item {
                                inner_expr = inner.as_ref();
                            }
                            if let SST::ScopedLambda(sl) = &inner_expr.item {
                                lambda_defs.push((sym, sl));
                            }
                        }
                    }
                }
                collect_writes_and_defs(expr, scope, in_this_scope, write_counts, lambda_defs);
            }
        },
        SST::ScopedLambda(sl) => {
            count_pattern_writes(&sl.arg.item, write_counts);
            for extra in &sl.extra_args {
                count_pattern_writes(&extra.item, write_counts);
            }
            collect_writes_and_defs(&sl.body, scope, false, write_counts, lambda_defs);
        }
        SST::ScopedModule(sm) => {
            collect_writes_and_defs(&sm.body, scope, false, write_counts, lambda_defs);
        }
        SST::ScopedHandle(sh) => {
            collect_writes_and_defs(&sh.body, scope, false, write_counts, lambda_defs);
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &arm.matcher {
                    collect_writes_and_defs(eff, scope, false, write_counts, lambda_defs);
                }
                count_pattern_writes(&arm.pattern.item, write_counts);
                if let Some(g) = &arm.guard {
                    collect_writes_and_defs(g, scope, false, write_counts, lambda_defs);
                }
                collect_writes_and_defs(&arm.body, scope, false, write_counts, lambda_defs);
            }
        }
        SST::ScopedRestart(sr) => {
            collect_writes_and_defs(&sr.body, scope, false, write_counts, lambda_defs);
            for arm in &sr.arms {
                count_pattern_writes(&arm.pattern.item, write_counts);
                collect_writes_and_defs(&arm.body, scope, false, write_counts, lambda_defs);
            }
        }
        SST::ScopedDefer(sd) => {
            collect_writes_and_defs(&sd.body, scope, false, write_counts, lambda_defs);
        }
    }
}

fn unwrap_typed_symbol(pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    match pat {
        Pattern::Symbol(sym) => Some(*sym),
        Pattern::Typed(inner, _) => unwrap_typed_symbol(&inner.item),
        _ => None,
    }
}

fn is_simple_irrefutable_pattern(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Symbol(_) | Pattern::Wildcard => true,
        Pattern::Typed(inner, _) => is_simple_irrefutable_pattern(&inner.item),
        _ => false,
    }
}

fn unwrap_flat_tuple_pattern(
    pat: &Pattern<UniqueSymbol>,
) -> Option<&[Spanned<Pattern<UniqueSymbol>>]> {
    match pat {
        Pattern::Tuple(elems)
            if (2..=8).contains(&elems.len())
                && elems.iter().all(|e| is_simple_irrefutable_pattern(&e.item)) =>
        {
            Some(elems.as_slice())
        }
        Pattern::Typed(inner, _) => unwrap_flat_tuple_pattern(&inner.item),
        _ => None,
    }
}

/// Returns `true` iff every occurrence of `target` inside `sst` is a direct
/// non-over-applied call `target (e0, ..., e_{k-1})` in the current scope
/// (never escaped as a first-class value, captured by a nested scope, or
/// called with a non-literal tuple).
fn all_self_refs_are_tuple_calls(
    sst: &Spanned<SST>,
    target: UniqueSymbol,
    k: usize,
    is_call_head: bool,
    found_self_call: &mut bool,
) -> bool {
    match &sst.item {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => !sl.scope.nonlocals.contains(&target),
        SST::ScopedModule(sm) => !sm.scope.nonlocals.contains(&target),
        SST::ScopedHandle(sh) => {
            !sh.body_scope.nonlocals.contains(&target)
                && !sh.dispatch_scope.nonlocals.contains(&target)
        }
        SST::ScopedRestart(sr) => {
            !sr.body_scope.nonlocals.contains(&target)
                && !sr.dispatch_scope.nonlocals.contains(&target)
        }
        SST::Base(base) => match base {
            Base::Symbol(sym) => *sym != target,
            Base::Wildcard
            | Base::Label(_, _)
            | Base::Lit(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => true,
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                    all_self_refs_are_tuple_calls(predicate, target, k, false, found_self_call)
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => all_self_refs_are_tuple_calls(&c.predicate, target, k, false, found_self_call),
                _ => true,
            },
            Base::Impl(decl) => decl.methods.iter().all(|(_, _, expr)| {
                all_self_refs_are_tuple_calls(expr, target, k, false, found_self_call)
            }),
            Base::Tuple(items) | Base::List(items) | Base::Block(items) => items
                .iter()
                .all(|i| all_self_refs_are_tuple_calls(i, target, k, false, found_self_call)),
            Base::Record(fields)
            | Base::NominalRecord(_, fields)
            | Base::NominalRecordDefaults(_, fields) => fields
                .iter()
                .all(|(_, v)| all_self_refs_are_tuple_calls(v, target, k, false, found_self_call)),
            Base::RecordUpdate(base, fields) | Base::NominalRecordUpdate(_, base, fields) => {
                all_self_refs_are_tuple_calls(base, target, k, false, found_self_call)
                    && fields.iter().all(|(_, v)| {
                        all_self_refs_are_tuple_calls(v, target, k, false, found_self_call)
                    })
            }
            Base::Field(rec, _)
            | Base::Module(rec, _)
            | Base::UnaryOp(_, rec)
            | Base::TypeAscribe(rec, _)
            | Base::Raise(rec)
            | Base::Warn(rec)
            | Base::Defer(rec)
            | Base::Assign(_, rec)
            | Base::DeclareMut(_, rec)
            | Base::MutAssign(_, rec) => {
                all_self_refs_are_tuple_calls(rec, target, k, false, found_self_call)
            }
            Base::Call(fun, arg) => {
                if !is_call_head {
                    if let (
                        SST::Base(Base::Symbol(sym)),
                        SST::Base(Base::Tuple(elems)),
                    ) = (&fun.item, &arg.item)
                    {
                        if *sym == target && elems.len() == k {
                            *found_self_call = true;
                            return elems.iter().all(|e| {
                                all_self_refs_are_tuple_calls(e, target, k, false, found_self_call)
                            });
                        }
                    }
                }
                all_self_refs_are_tuple_calls(fun, target, k, true, found_self_call)
                    && all_self_refs_are_tuple_calls(arg, target, k, false, found_self_call)
            }
            Base::BinOp(_, a, b) => {
                all_self_refs_are_tuple_calls(a, target, k, false, found_self_call)
                    && all_self_refs_are_tuple_calls(b, target, k, false, found_self_call)
            }
            Base::If(c, t, e) => {
                all_self_refs_are_tuple_calls(c, target, k, false, found_self_call)
                    && all_self_refs_are_tuple_calls(t, target, k, false, found_self_call)
                    && all_self_refs_are_tuple_calls(e, target, k, false, found_self_call)
            }
            Base::Match(scrutinee, arms) => {
                all_self_refs_are_tuple_calls(scrutinee, target, k, false, found_self_call)
                    && arms.iter().all(|a| {
                        a.guard.as_ref().is_none_or(|g| {
                            all_self_refs_are_tuple_calls(g, target, k, false, found_self_call)
                        }) && all_self_refs_are_tuple_calls(
                            &a.body,
                            target,
                            k,
                            false,
                            found_self_call,
                        )
                    })
            }
            Base::Restart { body, arms } => {
                all_self_refs_are_tuple_calls(body, target, k, false, found_self_call)
                    && arms.iter().all(|a| {
                        all_self_refs_are_tuple_calls(&a.body, target, k, false, found_self_call)
                    })
            }
            Base::Handle { body, arms, .. } => {
                all_self_refs_are_tuple_calls(body, target, k, false, found_self_call)
                    && arms.iter().all(|a| {
                        (match &a.kind {
                            crate::construct::tree::HandleArmKind::Effect(eff) => {
                                all_self_refs_are_tuple_calls(
                                    eff,
                                    target,
                                    k,
                                    false,
                                    found_self_call,
                                )
                            }
                            _ => true,
                        }) && a.guard.as_ref().is_none_or(|g| {
                            all_self_refs_are_tuple_calls(g, target, k, false, found_self_call)
                        }) && all_self_refs_are_tuple_calls(
                            &a.body,
                            target,
                            k,
                            false,
                            found_self_call,
                        )
                    })
            }
        },
    }
}

fn captures_in_nested_scopes(sst: &Spanned<SST>, target: UniqueSymbol) -> bool {
    match &sst.item {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => sl.scope.nonlocals.contains(&target),
        SST::ScopedModule(sm) => sm.scope.nonlocals.contains(&target),
        SST::ScopedHandle(sh) => {
            sh.body_scope.nonlocals.contains(&target)
                || sh.dispatch_scope.nonlocals.contains(&target)
        }
        SST::ScopedRestart(sr) => {
            sr.body_scope.nonlocals.contains(&target)
                || sr.dispatch_scope.nonlocals.contains(&target)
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
            | Base::TypeUse(_) => false,
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                    captures_in_nested_scopes(predicate, target)
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => captures_in_nested_scopes(&c.predicate, target),
                _ => false,
            },
            Base::Impl(decl) => decl
                .methods
                .iter()
                .any(|(_, _, expr)| captures_in_nested_scopes(expr, target)),
            Base::Tuple(items) | Base::List(items) | Base::Block(items) => {
                items.iter().any(|i| captures_in_nested_scopes(i, target))
            }
            Base::Record(fields)
            | Base::NominalRecord(_, fields)
            | Base::NominalRecordDefaults(_, fields) => fields
                .iter()
                .any(|(_, v)| captures_in_nested_scopes(v, target)),
            Base::RecordUpdate(base, fields) | Base::NominalRecordUpdate(_, base, fields) => {
                captures_in_nested_scopes(base, target)
                    || fields
                        .iter()
                        .any(|(_, v)| captures_in_nested_scopes(v, target))
            }
            Base::Field(rec, _)
            | Base::Module(rec, _)
            | Base::UnaryOp(_, rec)
            | Base::TypeAscribe(rec, _)
            | Base::Raise(rec)
            | Base::Warn(rec)
            | Base::Defer(rec) => captures_in_nested_scopes(rec, target),
            Base::Assign(_, e) | Base::DeclareMut(_, e) | Base::MutAssign(_, e) => {
                captures_in_nested_scopes(e, target)
            }
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                captures_in_nested_scopes(a, target) || captures_in_nested_scopes(b, target)
            }
            Base::If(c, t, e) => {
                captures_in_nested_scopes(c, target)
                    || captures_in_nested_scopes(t, target)
                    || captures_in_nested_scopes(e, target)
            }
            Base::Match(scrutinee, arms) => {
                captures_in_nested_scopes(scrutinee, target)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| captures_in_nested_scopes(g, target))
                            || captures_in_nested_scopes(&a.body, target)
                    })
            }
            Base::Restart { body, arms } => {
                captures_in_nested_scopes(body, target)
                    || arms.iter().any(|a| captures_in_nested_scopes(&a.body, target))
            }
            Base::Handle { body, arms, .. } => {
                captures_in_nested_scopes(body, target)
                    || arms.iter().any(|a| {
                        matches!(&a.kind, crate::construct::tree::HandleArmKind::Effect(eff) if captures_in_nested_scopes(eff, target))
                            || a.guard
                                .as_ref()
                                .is_some_and(|g| captures_in_nested_scopes(g, target))
                            || captures_in_nested_scopes(&a.body, target)
                    })
            }
        },
    }
}

fn collect_pattern_symbols(pat: &Pattern<UniqueSymbol>, out: &mut Vec<UniqueSymbol>) {
    match pat {
        Pattern::Symbol(sym) => out.push(*sym),
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            collect_pattern_symbols(&inner.item, out);
        }
        Pattern::As(alias, inner) => {
            out.push(alias.item);
            collect_pattern_symbols(&inner.item, out);
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                collect_pattern_symbols(&x.item, out);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_pattern_symbols(&x.item, out);
            }
            if let Some(r) = rest {
                collect_pattern_symbols(&r.item, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_symbols(&p.item, out);
            }
        }
        Pattern::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_pattern_symbols(&first.item, out);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn pattern_binds_any(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Symbol(_) | Pattern::As(_, _) => true,
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => pattern_binds_any(&inner.item),
        Pattern::Tuple(xs) => xs.iter().any(|x| pattern_binds_any(&x.item)),
        Pattern::List { head, rest } => {
            head.iter().any(|x| pattern_binds_any(&x.item))
                || rest.as_ref().is_some_and(|r| pattern_binds_any(&r.item))
        }
        Pattern::Record { fields, .. } => fields.iter().any(|(_, p)| pattern_binds_any(&p.item)),
        Pattern::Or(alts) => alts.iter().any(|a| pattern_binds_any(&a.item)),
        Pattern::Wildcard | Pattern::Lit(_) => false,
    }
}

fn pattern_is_refutable(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => false,
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => pattern_is_refutable(&inner.item),
        Pattern::Lit(_)
        | Pattern::Label(_, _)
        | Pattern::Tuple(_)
        | Pattern::List { .. }
        | Pattern::Record { .. }
        | Pattern::Or(_) => true,
    }
}

fn pattern_can_fail_after_binding(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => false,
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            pattern_can_fail_after_binding(&inner.item)
        }
        Pattern::As(_, inner) => pattern_is_refutable(&inner.item),
        Pattern::Or(alts) => alts.iter().any(|a| pattern_can_fail_after_binding(&a.item)),
        Pattern::Tuple(elems) => {
            let mut seen_binding = false;
            for elem in elems {
                if (seen_binding && pattern_is_refutable(&elem.item))
                    || pattern_can_fail_after_binding(&elem.item)
                {
                    return true;
                }
                if pattern_binds_any(&elem.item) {
                    seen_binding = true;
                }
            }
            false
        }
        Pattern::List { head, rest } => {
            let mut seen_binding = false;
            for elem in head {
                if (seen_binding && pattern_is_refutable(&elem.item))
                    || pattern_can_fail_after_binding(&elem.item)
                {
                    return true;
                }
                if pattern_binds_any(&elem.item) {
                    seen_binding = true;
                }
            }
            if let Some(r) = rest {
                if (seen_binding && pattern_is_refutable(&r.item))
                    || pattern_can_fail_after_binding(&r.item)
                {
                    return true;
                }
            }
            false
        }
        Pattern::Record { fields, .. } => {
            let mut seen_binding = false;
            for (_, p) in fields {
                if seen_binding || pattern_can_fail_after_binding(&p.item) {
                    return true;
                }
                if pattern_binds_any(&p.item) {
                    seen_binding = true;
                }
            }
            false
        }
    }
}

/// Returns `true` when `stmts` directly contains a `defer` registration inside
/// this lexical block (not nested inside an inner `Base::Block` or nested
/// closure/module/handler/restart frame).
fn block_has_direct_defer(stmts: &[Spanned<SST>]) -> bool {
    stmts.iter().any(|s| sst_has_direct_defer(&s.item))
}

fn sst_has_direct_defer(sst: &SST) -> bool {
    match sst {
        SST::ScopedDefer(_) => true,
        SST::ScopedLambda(_)
        | SST::ScopedModule(_)
        | SST::ScopedHandle(_)
        | SST::ScopedRestart(_) => false,
        SST::Base(base) => match base {
            Base::Defer(_) => true,
            Base::Block(_) => false,
            Base::Tuple(xs) | Base::List(xs) => xs.iter().any(|x| sst_has_direct_defer(&x.item)),
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                fs.iter().any(|(_, v)| sst_has_direct_defer(&v.item))
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                sst_has_direct_defer(&b.item)
                    || fs.iter().any(|(_, v)| sst_has_direct_defer(&v.item))
            }
            Base::Assign(_, e)
            | Base::DeclareMut(_, e)
            | Base::MutAssign(_, e)
            | Base::Field(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e) => sst_has_direct_defer(&e.item),
            Base::TypeUse(tu) => sst_has_direct_defer(&tu.0.item),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                sst_has_direct_defer(&a.item) || sst_has_direct_defer(&b.item)
            }
            Base::If(c, t, e) => {
                sst_has_direct_defer(&c.item)
                    || sst_has_direct_defer(&t.item)
                    || sst_has_direct_defer(&e.item)
            }
            Base::Match(s, arms) => {
                sst_has_direct_defer(&s.item)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| sst_has_direct_defer(&g.item))
                            || sst_has_direct_defer(&a.body.item)
                    })
            }
            Base::Module(_, _)
            | Base::Restart { .. }
            | Base::Handle { .. }
            | Base::Wildcard
            | Base::Lit(_)
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeDecl(_)
            | Base::Trait(_)
            | Base::Impl(_) => false,
        },
    }
}

/// Per-module exported type metadata for lexical opaque shadowing:
/// - `exported_types`: exported type names (`record`, `type` ADT, alias,
///   `contract`), strictly excluding traits and effect aliases.
/// - `unsealed_adt_ctors`: exported non-opaque, non-sealed ADT names mapped to
///   their variant constructor names.
#[derive(Debug, Clone, Default)]
pub(crate) struct ModuleTypeMeta {
    pub(crate) exported_types: BTreeSet<String>,
    pub(crate) unsealed_adt_ctors: BTreeMap<String, Vec<String>>,
}

/// Maps `(module_root_sym, nested_field_path)` to each module's exported type
/// metadata so inner `use` imports shadow enclosing `opaque` record and ADT
/// constructor names identically to `Unifier::infer_type_use`.
pub(crate) type ExternalAdtCtorMap = HashMap<(UniqueSymbol, Vec<String>), ModuleTypeMeta>;

/// Compile-time SST pre-pass lowering lexical `opaque record` and `opaque type`
/// sealing before uncurrying, recursion analysis, and Vaporization move analysis:
///
/// - Each lexical scope declaring at least one `opaque` record or ADT mints a
///   fresh local `scope_sym = __opaque-scope-new ()` initialized at scope entry.
/// - Nominal record constructions (`NominalRecord` / `NominalRecordUpdate`) and
///   ADT constructors (`Label`) belonging to an active lexical opaque type are
///   wrapped in `__seal-opaque-record` / `__seal-opaque-label` with
///   `(type_name, scope_sym)`.
/// - Any `inspect` (`Builtin::Inspect`) inside one or more active opaque scopes
///   is rewritten to `__inspect-scoped [s0, ..., sk]`, automatically capturing
///   enclosing `scope_sym`s into nested closures (`Scope::nonlocals`) so
///   `inspect` stays transparent inside the defining module (and submodules)
///   while rendering `#<Opaque TypeName>` everywhere outside.
fn lower_opaque_sealing(
    tree: &mut Spanned<SST>,
    root_scope: &mut Scope,
    external_adt_ctors: Option<&ExternalAdtCtorMap>,
) {
    if !sst_has_opaque_type_decl(&tree.item) {
        return;
    }
    let mut adt_ctors = external_adt_ctors.cloned().unwrap_or_default();
    collect_local_mod_adt_ctors(&tree.item, &mut adt_ctors);
    let mut next_sym = max_unique_symbol_in_sst(&tree.item, root_scope) + 1;
    let mut stack: Vec<ActiveOpaqueScope> = Vec::new();
    let _ = rewrite_opaque_scope_body(tree, root_scope, &adt_ctors, &mut stack, &mut next_sym);
}

fn extract_mod_path_from_sst(sst: &SST) -> Option<(UniqueSymbol, Vec<String>)> {
    let mut segs = Vec::new();
    let mut cur = sst;
    loop {
        match cur {
            SST::Base(Base::Symbol(sym)) => {
                segs.reverse();
                return Some((*sym, segs));
            }
            SST::Base(Base::Field(base, field)) => {
                segs.push(field.clone());
                cur = &base.item;
            }
            _ => return None,
        }
    }
}

fn record_reexported_type_use_adts(
    module_expr: &Spanned<SST>,
    imports: &[(String, String)],
    out: &ExternalAdtCtorMap,
    local_types: &mut BTreeSet<String>,
    local_adts: &mut BTreeMap<String, Vec<String>>,
) {
    let mod_meta = extract_mod_path_from_sst(&module_expr.item).and_then(|k| out.get(&k));
    for (orig_name, local_name) in imports {
        if let Some(meta) = mod_meta {
            if meta.exported_types.contains(orig_name) {
                local_types.insert(local_name.clone());
                if let Some(ctors) = meta.unsealed_adt_ctors.get(orig_name) {
                    local_adts.insert(local_name.clone(), ctors.clone());
                } else {
                    local_adts.remove(local_name);
                }
            }
        } else {
            local_adts.remove(local_name);
        }
    }
}

fn collect_scoped_module_adts(
    sm: &crate::construct::tree::ScopedModule<Spanned<SST>>,
    root_sym: UniqueSymbol,
    out: &mut ExternalAdtCtorMap,
) {
    let SST::Base(Base::Block(stmts)) = &sm.body.item else {
        collect_local_mod_adt_ctors(&sm.body.item, out);
        out.insert((root_sym, Vec::new()), ModuleTypeMeta::default());
        return;
    };
    let mut local_types: BTreeSet<String> = BTreeSet::new();
    let mut local_adts: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for stmt in stmts {
        collect_local_mod_adt_ctors(&stmt.item, out);
        match &stmt.item {
            SST::Base(Base::TypeDecl(td)) => {
                local_types.insert(td.name.clone());
                if !td.is_opaque {
                    if let crate::construct::tree::TypeDeclBody::Adt(variants) = &td.body {
                        local_adts.insert(
                            td.name.clone(),
                            variants.iter().map(|v| v.name.clone()).collect(),
                        );
                    } else {
                        local_adts.remove(&td.name);
                    }
                } else {
                    local_adts.remove(&td.name);
                }
            }
            SST::Base(Base::TypeUse(tu)) => {
                record_reexported_type_use_adts(
                    &tu.0,
                    &tu.1,
                    out,
                    &mut local_types,
                    &mut local_adts,
                );
            }
            // `Hoister::finish_use_destructure` lowers mixed/wildcard `use` statements
            // into a 2-statement `Base::Block([Base::TypeUse(..), Base::Assign(..)])`.
            SST::Base(Base::Block(inner))
                if inner.len() == 2 && matches!(inner[1].item, SST::Base(Base::Assign(_, _))) =>
            {
                if let SST::Base(Base::TypeUse(tu)) = &inner[0].item {
                    record_reexported_type_use_adts(
                        &tu.0,
                        &tu.1,
                        out,
                        &mut local_types,
                        &mut local_adts,
                    );
                }
            }
            _ => {}
        }
    }
    let mut own_meta = ModuleTypeMeta::default();
    match &sm.type_exports {
        Some(type_exports) => {
            for (exported_name, local_name) in type_exports.iter() {
                if local_types.contains(local_name) {
                    own_meta.exported_types.insert(exported_name.clone());
                }
                if let Some(ctors) = local_adts.get(local_name) {
                    own_meta
                        .unsealed_adt_ctors
                        .insert(exported_name.clone(), ctors.clone());
                }
            }
        }
        None => {
            own_meta.exported_types = local_types;
            own_meta.unsealed_adt_ctors = local_adts;
        }
    }
    out.insert((root_sym, Vec::new()), own_meta);
    for (export_name, export_sym) in &sm.exports {
        copy_mod_adt_subtree_at(
            *export_sym,
            &[],
            root_sym,
            core::slice::from_ref(export_name),
            out,
        );
    }
}

fn copy_mod_adt_subtree_at(
    src_root: UniqueSymbol,
    src_prefix: &[String],
    dst_root: UniqueSymbol,
    dst_prefix: &[String],
    out: &mut ExternalAdtCtorMap,
) {
    let additions: Vec<(Vec<String>, ModuleTypeMeta)> = out
        .iter()
        .filter_map(|((sym, path), meta)| {
            if *sym == src_root && path.starts_with(src_prefix) {
                let mut dst_path =
                    Vec::with_capacity(dst_prefix.len() + (path.len() - src_prefix.len()));
                dst_path.extend_from_slice(dst_prefix);
                dst_path.extend_from_slice(&path[src_prefix.len()..]);
                Some((dst_path, meta.clone()))
            } else {
                None
            }
        })
        .collect();
    for (dst_path, meta) in additions {
        out.insert((dst_root, dst_path), meta);
    }
}

fn collect_local_mod_adt_ctors(sst: &SST, out: &mut ExternalAdtCtorMap) {
    match sst {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
            collect_local_mod_adt_ctors(&sl.body.item, out);
        }
        SST::ScopedModule(sm) => {
            collect_local_mod_adt_ctors(&sm.body.item, out);
        }
        SST::ScopedHandle(sh) => {
            collect_local_mod_adt_ctors(&sh.body.item, out);
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(e) = &arm.matcher {
                    collect_local_mod_adt_ctors(&e.item, out);
                }
                if let Some(g) = &arm.guard {
                    collect_local_mod_adt_ctors(&g.item, out);
                }
                collect_local_mod_adt_ctors(&arm.body.item, out);
            }
        }
        SST::ScopedRestart(sr) => {
            collect_local_mod_adt_ctors(&sr.body.item, out);
            for arm in &sr.arms {
                collect_local_mod_adt_ctors(&arm.body.item, out);
            }
        }
        SST::Base(base) => match base {
            Base::Assign(pat, rhs) => {
                if let Pattern::Symbol(sym) = &pat.item {
                    if let SST::ScopedModule(sm) = &rhs.item {
                        collect_scoped_module_adts(sm, *sym, out);
                        return;
                    } else if let Some((src_root, src_prefix)) =
                        extract_mod_path_from_sst(&rhs.item)
                    {
                        copy_mod_adt_subtree_at(src_root, &src_prefix, *sym, &[], out);
                    }
                } else if let (
                    Pattern::Record { fields, .. },
                    Some((src_root, src_prefix)),
                ) = (&pat.item, extract_mod_path_from_sst(&rhs.item))
                {
                    for (field_name, field_pat) in fields {
                        if let Pattern::Symbol(sym) = &field_pat.item {
                            let mut sub_prefix = src_prefix.clone();
                            sub_prefix.push(field_name.clone());
                            copy_mod_adt_subtree_at(src_root, &sub_prefix, *sym, &[], out);
                        }
                    }
                }
                collect_local_mod_adt_ctors(&rhs.item, out);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_local_mod_adt_ctors(&x.item, out);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    collect_local_mod_adt_ctors(&v.item, out);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                collect_local_mod_adt_ctors(&b.item, out);
                for (_, v) in fs {
                    collect_local_mod_adt_ctors(&v.item, out);
                }
            }
            Base::DeclareMut(_, e)
            | Base::MutAssign(_, e)
            | Base::Field(e, _)
            | Base::Module(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e) => collect_local_mod_adt_ctors(&e.item, out),
            Base::TypeUse(tu) => collect_local_mod_adt_ctors(&tu.0.item, out),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                collect_local_mod_adt_ctors(&a.item, out);
                collect_local_mod_adt_ctors(&b.item, out);
            }
            Base::If(c, t, e) => {
                collect_local_mod_adt_ctors(&c.item, out);
                collect_local_mod_adt_ctors(&t.item, out);
                collect_local_mod_adt_ctors(&e.item, out);
            }
            Base::Match(s, arms) => {
                collect_local_mod_adt_ctors(&s.item, out);
                for a in arms {
                    if let Some(g) = &a.guard {
                        collect_local_mod_adt_ctors(&g.item, out);
                    }
                    collect_local_mod_adt_ctors(&a.body.item, out);
                }
            }
            Base::Impl(imp) => {
                for (_, _, m) in &imp.methods {
                    collect_local_mod_adt_ctors(&m.item, out);
                }
            }
            Base::Restart { body, arms } => {
                collect_local_mod_adt_ctors(&body.item, out);
                for a in arms {
                    collect_local_mod_adt_ctors(&a.body.item, out);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_local_mod_adt_ctors(&body.item, out);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(e) = &a.kind {
                        collect_local_mod_adt_ctors(&e.item, out);
                    }
                    if let Some(g) = &a.guard {
                        collect_local_mod_adt_ctors(&g.item, out);
                    }
                    collect_local_mod_adt_ctors(&a.body.item, out);
                }
            }
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                    collect_local_mod_adt_ctors(&predicate.item, out);
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    collect_local_mod_adt_ctors(&c.predicate.item, out);
                }
                _ => {}
            },
            Base::Wildcard
            | Base::Lit(_)
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::Trait(_) => {}
        },
    }
}

#[derive(Default)]
struct BlockOpaqueSeed {
    records: BTreeMap<String, Option<String>>,
    ctors: BTreeMap<String, Option<String>>,
    has_any_opaque: bool,
    has_any_type_or_use: bool,
}

struct ActiveOpaqueScope {
    scope_sym: Option<UniqueSymbol>,
    records: BTreeMap<String, Option<String>>,
    ctors: BTreeMap<String, Option<String>>,
}

pub(crate) fn sst_has_opaque_type_decl(sst: &SST) -> bool {
    match sst {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => sst_has_opaque_type_decl(&sl.body.item),
        SST::ScopedModule(sm) => sst_has_opaque_type_decl(&sm.body.item),
        SST::ScopedHandle(sh) => {
            sst_has_opaque_type_decl(&sh.body.item)
                || sh.arms.iter().any(|arm| {
                    matches!(&arm.matcher, HandleArmMatch::Effect(e) if sst_has_opaque_type_decl(&e.item))
                        || arm.guard.as_ref().is_some_and(|g| sst_has_opaque_type_decl(&g.item))
                        || sst_has_opaque_type_decl(&arm.body.item)
                })
        }
        SST::ScopedRestart(sr) => {
            sst_has_opaque_type_decl(&sr.body.item)
                || sr.arms.iter().any(|arm| sst_has_opaque_type_decl(&arm.body.item))
        }
        SST::Base(base) => match base {
            Base::TypeDecl(td) => {
                (td.is_opaque
                    && matches!(
                        td.body,
                        crate::construct::tree::TypeDeclBody::Record { .. }
                            | crate::construct::tree::TypeDeclBody::Adt(_)
                    ))
                    || match &td.body {
                        crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                            sst_has_opaque_type_decl(&predicate.item)
                        }
                        crate::construct::tree::TypeDeclBody::Record {
                            contract: Some(c), ..
                        } => sst_has_opaque_type_decl(&c.predicate.item),
                        _ => false,
                    }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                xs.iter().any(|x| sst_has_opaque_type_decl(&x.item))
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                fs.iter().any(|(_, v)| sst_has_opaque_type_decl(&v.item))
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                sst_has_opaque_type_decl(&b.item)
                    || fs.iter().any(|(_, v)| sst_has_opaque_type_decl(&v.item))
            }
            Base::Assign(_, e)
            | Base::DeclareMut(_, e)
            | Base::MutAssign(_, e)
            | Base::Field(e, _)
            | Base::Module(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e) => sst_has_opaque_type_decl(&e.item),
            Base::TypeUse(tu) => sst_has_opaque_type_decl(&tu.0.item),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                sst_has_opaque_type_decl(&a.item) || sst_has_opaque_type_decl(&b.item)
            }
            Base::If(c, t, e) => {
                sst_has_opaque_type_decl(&c.item)
                    || sst_has_opaque_type_decl(&t.item)
                    || sst_has_opaque_type_decl(&e.item)
            }
            Base::Match(s, arms) => {
                sst_has_opaque_type_decl(&s.item)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| sst_has_opaque_type_decl(&g.item))
                            || sst_has_opaque_type_decl(&a.body.item)
                    })
            }
            Base::Impl(imp) => imp
                .methods
                .iter()
                .any(|(_, _, m)| sst_has_opaque_type_decl(&m.item)),
            Base::Restart { body, arms } => {
                sst_has_opaque_type_decl(&body.item)
                    || arms.iter().any(|a| sst_has_opaque_type_decl(&a.body.item))
            }
            Base::Handle { body, arms, .. } => {
                sst_has_opaque_type_decl(&body.item)
                    || arms.iter().any(|a| {
                        matches!(&a.kind, crate::construct::tree::HandleArmKind::Effect(e) if sst_has_opaque_type_decl(&e.item))
                            || a.guard.as_ref().is_some_and(|g| sst_has_opaque_type_decl(&g.item))
                            || sst_has_opaque_type_decl(&a.body.item)
                    })
            }
            Base::Wildcard
            | Base::Lit(_)
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::Trait(_) => false,
        },
    }
}

fn max_sym_in_scope(scope: &Scope, max_id: &mut usize) {
    for &s in scope.locals.as_slice() {
        *max_id = (*max_id).max(s.0);
    }
    for &s in scope.nonlocals.as_slice() {
        *max_id = (*max_id).max(s.0);
    }
}

fn max_sym_in_pattern(pat: &Pattern<UniqueSymbol>, max_id: &mut usize) {
    match pat {
        Pattern::Symbol(s) => *max_id = (*max_id).max(s.0),
        Pattern::As(a, inner) => {
            *max_id = (*max_id).max(a.item.0);
            max_sym_in_pattern(&inner.item, max_id);
        }
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            max_sym_in_pattern(&inner.item, max_id);
        }
        Pattern::Tuple(xs) | Pattern::Or(xs) => {
            for x in xs {
                max_sym_in_pattern(&x.item, max_id);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                max_sym_in_pattern(&x.item, max_id);
            }
            if let Some(r) = rest {
                max_sym_in_pattern(&r.item, max_id);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                max_sym_in_pattern(&p.item, max_id);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn max_sym_in_sst_rec(sst: &SST, max_id: &mut usize) {
    match sst {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
            max_sym_in_scope(&sl.scope, max_id);
            max_sym_in_pattern(&sl.arg.item, max_id);
            for extra in &sl.extra_args {
                max_sym_in_pattern(&extra.item, max_id);
            }
            max_sym_in_sst_rec(&sl.body.item, max_id);
        }
        SST::ScopedModule(sm) => {
            max_sym_in_scope(&sm.scope, max_id);
            for &(_, s) in &sm.exports {
                *max_id = (*max_id).max(s.0);
            }
            max_sym_in_sst_rec(&sm.body.item, max_id);
        }
        SST::ScopedHandle(sh) => {
            max_sym_in_scope(&sh.body_scope, max_id);
            max_sym_in_scope(&sh.dispatch_scope, max_id);
            *max_id = (*max_id)
                .max(sh.raised_eff_sym.0)
                .max(sh.payload_sym.0)
                .max(sh.decline_sym.0);
            if let Some(c) = sh.cap_sym {
                *max_id = (*max_id).max(c.0);
            }
            max_sym_in_sst_rec(&sh.body.item, max_id);
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(e) = &arm.matcher {
                    max_sym_in_sst_rec(&e.item, max_id);
                }
                max_sym_in_pattern(&arm.pattern.item, max_id);
                if let Some(g) = &arm.guard {
                    max_sym_in_sst_rec(&g.item, max_id);
                }
                max_sym_in_sst_rec(&arm.body.item, max_id);
            }
        }
        SST::ScopedRestart(sr) => {
            max_sym_in_scope(&sr.body_scope, max_id);
            max_sym_in_scope(&sr.dispatch_scope, max_id);
            *max_id = (*max_id).max(sr.name_sym.0).max(sr.arg_sym.0);
            max_sym_in_sst_rec(&sr.body.item, max_id);
            for arm in &sr.arms {
                max_sym_in_pattern(&arm.pattern.item, max_id);
                max_sym_in_sst_rec(&arm.body.item, max_id);
            }
        }
        SST::Base(base) => match base {
            Base::Symbol(s) | Base::Effect(s, _) => {
                *max_id = (*max_id).max(s.0);
            }
            Base::Label(s, _) => {
                if *s != PORTABLE_CONST_LABEL_SYM {
                    *max_id = (*max_id).max(s.0);
                }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    max_sym_in_sst_rec(&x.item, max_id);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    max_sym_in_sst_rec(&v.item, max_id);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                max_sym_in_sst_rec(&b.item, max_id);
                for (_, v) in fs {
                    max_sym_in_sst_rec(&v.item, max_id);
                }
            }
            Base::Assign(pat, e) => {
                max_sym_in_pattern(&pat.item, max_id);
                max_sym_in_sst_rec(&e.item, max_id);
            }
            Base::DeclareMut(pat, e) | Base::MutAssign(pat, e) => {
                max_sym_in_pattern(&pat.item, max_id);
                max_sym_in_sst_rec(&e.item, max_id);
            }
            Base::Field(e, _)
            | Base::Module(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e) => max_sym_in_sst_rec(&e.item, max_id),
            Base::TypeUse(tu) => max_sym_in_sst_rec(&tu.0.item, max_id),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                max_sym_in_sst_rec(&a.item, max_id);
                max_sym_in_sst_rec(&b.item, max_id);
            }
            Base::If(c, t, e) => {
                max_sym_in_sst_rec(&c.item, max_id);
                max_sym_in_sst_rec(&t.item, max_id);
                max_sym_in_sst_rec(&e.item, max_id);
            }
            Base::Match(s, arms) => {
                max_sym_in_sst_rec(&s.item, max_id);
                for a in arms {
                    max_sym_in_pattern(&a.pattern.item, max_id);
                    if let Some(g) = &a.guard {
                        max_sym_in_sst_rec(&g.item, max_id);
                    }
                    max_sym_in_sst_rec(&a.body.item, max_id);
                }
            }
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Contract {
                    predicate,
                    check_sym,
                    ..
                } => {
                    *max_id = (*max_id).max(check_sym.0);
                    max_sym_in_sst_rec(&predicate.item, max_id);
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    *max_id = (*max_id).max(c.check_sym.0);
                    max_sym_in_sst_rec(&c.predicate.item, max_id);
                }
                _ => {}
            },
            Base::Impl(imp) => {
                for (_, _, m) in &imp.methods {
                    max_sym_in_sst_rec(&m.item, max_id);
                }
            }
            Base::Restart { body, arms } => {
                max_sym_in_sst_rec(&body.item, max_id);
                for a in arms {
                    max_sym_in_pattern(&a.pattern.item, max_id);
                    max_sym_in_sst_rec(&a.body.item, max_id);
                }
            }
            Base::Handle { body, arms, .. } => {
                max_sym_in_sst_rec(&body.item, max_id);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(e) = &a.kind {
                        max_sym_in_sst_rec(&e.item, max_id);
                    }
                    max_sym_in_pattern(&a.pattern.item, max_id);
                    if let Some(g) = &a.guard {
                        max_sym_in_sst_rec(&g.item, max_id);
                    }
                    max_sym_in_sst_rec(&a.body.item, max_id);
                }
            }
            Base::Wildcard
            | Base::Lit(_)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::Trait(_) => {}
        },
    }
}

fn max_unique_symbol_in_sst(sst: &SST, root_scope: &Scope) -> usize {
    let mut max_id = 0usize;
    max_sym_in_scope(root_scope, &mut max_id);
    max_sym_in_sst_rec(sst, &mut max_id);
    max_id
}

fn seed_block_initial_opaque_decls(stmts: &[Spanned<SST>]) -> BlockOpaqueSeed {
    let mut seed = BlockOpaqueSeed::default();
    let mut seen_names: BTreeSet<&str> = BTreeSet::new();
    for stmt in stmts {
        match &stmt.item {
            SST::Base(Base::TypeDecl(td)) => {
                seed.has_any_type_or_use = true;
                if td.is_opaque
                    && matches!(
                        td.body,
                        crate::construct::tree::TypeDeclBody::Record { .. }
                            | crate::construct::tree::TypeDeclBody::Adt(_)
                    )
                {
                    seed.has_any_opaque = true;
                }
                // Match `Unifier` Pass 1b: only the first declaration for each
                // type name in a block is pre-seeded at block entry; later
                // duplicates take effect sequentially when reached in Pass 2.
                if !seen_names.insert(td.name.as_str()) {
                    continue;
                }
                match &td.body {
                    crate::construct::tree::TypeDeclBody::Record { .. } => {
                        if td.is_opaque {
                            seed.records
                                .entry(td.name.clone())
                                .or_insert_with(|| Some(td.name.clone()));
                        } else {
                            seed.records.entry(td.name.clone()).or_insert(None);
                        }
                    }
                    crate::construct::tree::TypeDeclBody::Adt(variants) => {
                        seed.records.entry(td.name.clone()).or_insert(None);
                        for v in variants {
                            if td.is_opaque {
                                seed.ctors
                                    .entry(v.name.clone())
                                    .or_insert_with(|| Some(td.name.clone()));
                            } else {
                                seed.ctors.entry(v.name.clone()).or_insert(None);
                            }
                        }
                    }
                    _ => {
                        seed.records.entry(td.name.clone()).or_insert(None);
                    }
                }
            }
            SST::Base(Base::TypeUse(_)) => {
                seed.has_any_type_or_use = true;
            }
            // `Hoister::finish_use_destructure` lowers mixed/wildcard `use` statements
            // into a 2-statement `Base::Block([Base::TypeUse(..), Base::Assign(..)])`.
            SST::Base(Base::Block(inner))
                if inner.len() == 2
                    && matches!(inner[0].item, SST::Base(Base::TypeUse(_)))
                    && matches!(inner[1].item, SST::Base(Base::Assign(_, _))) =>
            {
                seed.has_any_type_or_use = true;
            }
            // `Base::Use` is always lowered by `Hoister` into `Base::TypeUse` /
            // `[Base::TypeUse, Base::Assign]` with resolved `(orig_name, local_name)`
            // pairs before bytecode compilation.
            _ => {}
        }
    }
    seed
}

fn apply_type_use_shadows_to_scope(
    module_expr: &Spanned<SST>,
    imports: &[(String, String)],
    adt_ctors: &ExternalAdtCtorMap,
    scope: &mut ActiveOpaqueScope,
) {
    let mod_meta = extract_mod_path_from_sst(&module_expr.item).and_then(|k| adt_ctors.get(&k));
    for (orig_name, local_name) in imports {
        if let Some(meta) = mod_meta {
            if meta.exported_types.contains(orig_name) {
                scope.records.insert(local_name.clone(), None);
            }
            if let Some(ctors) = meta.unsealed_adt_ctors.get(orig_name) {
                for ctor in ctors {
                    scope.ctors.insert(ctor.clone(), None);
                }
            }
        }
    }
}

fn apply_stmt_opaque_update(
    stmt: &SST,
    adt_ctors: &ExternalAdtCtorMap,
    scope: &mut ActiveOpaqueScope,
) {
    match stmt {
        SST::Base(Base::TypeDecl(td)) => match &td.body {
            crate::construct::tree::TypeDeclBody::Record { .. } => {
                if td.is_opaque {
                    scope.records.insert(td.name.clone(), Some(td.name.clone()));
                } else {
                    scope.records.insert(td.name.clone(), None);
                }
            }
            crate::construct::tree::TypeDeclBody::Adt(variants) => {
                scope.records.insert(td.name.clone(), None);
                for v in variants {
                    if td.is_opaque {
                        scope.ctors.insert(v.name.clone(), Some(td.name.clone()));
                    } else {
                        scope.ctors.insert(v.name.clone(), None);
                    }
                }
            }
            _ => {
                scope.records.insert(td.name.clone(), None);
            }
        },
        SST::Base(Base::TypeUse(tu)) => {
            apply_type_use_shadows_to_scope(&tu.0, &tu.1, adt_ctors, scope);
        }
        // `Hoister::finish_use_destructure` lowers mixed/wildcard `use` statements
        // into a 2-statement `Base::Block([Base::TypeUse(..), Base::Assign(..)])`.
        SST::Base(Base::Block(inner))
            if inner.len() == 2 && matches!(inner[1].item, SST::Base(Base::Assign(_, _))) =>
        {
            if let SST::Base(Base::TypeUse(tu)) = &inner[0].item {
                apply_type_use_shadows_to_scope(&tu.0, &tu.1, adt_ctors, scope);
            }
        }
        _ => {}
    }
}

fn lookup_opaque_record(
    stack: &[ActiveOpaqueScope],
    name: &str,
) -> Option<(String, UniqueSymbol)> {
    for entry in stack.iter().rev() {
        if let Some(opt_ty) = entry.records.get(name) {
            return opt_ty
                .as_ref()
                .and_then(|ty| entry.scope_sym.map(|sym| (ty.clone(), sym)));
        }
    }
    None
}

fn lookup_opaque_ctor(stack: &[ActiveOpaqueScope], ctor: &str) -> Option<(String, UniqueSymbol)> {
    for entry in stack.iter().rev() {
        if let Some(opt_ty) = entry.ctors.get(ctor) {
            return opt_ty
                .as_ref()
                .and_then(|ty| entry.scope_sym.map(|sym| (ty.clone(), sym)));
        }
    }
    None
}

fn active_opaque_scope_syms(stack: &[ActiveOpaqueScope]) -> Vec<UniqueSymbol> {
    stack.iter().filter_map(|e| e.scope_sym).collect()
}

fn wrap_seal_call(
    builtin: Builtin,
    type_name: String,
    scope_sym: UniqueSymbol,
    inner: Spanned<SST>,
) -> Spanned<SST> {
    let span = inner.span.clone();
    let c1 = Spanned::new(
        SST::Base(Base::call(
            Spanned::new(SST::Base(Base::Builtin(builtin)), span.clone()),
            Spanned::new(SST::Base(Base::Lit(Lit::String(type_name))), span.clone()),
        )),
        span.clone(),
    );
    let c2 = Spanned::new(
        SST::Base(Base::call(
            c1,
            Spanned::new(SST::Base(Base::Symbol(scope_sym)), span.clone()),
        )),
        span.clone(),
    );
    Spanned::new(SST::Base(Base::call(c2, inner)), span)
}

fn make_opaque_scope_init_stmt(sym: UniqueSymbol, span: &Span) -> Spanned<SST> {
    let init_rhs = Spanned::new(
        SST::Base(Base::call(
            Spanned::new(
                SST::Base(Base::Builtin(Builtin::OpaqueScopeNew)),
                span.clone(),
            ),
            Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
        )),
        span.clone(),
    );
    Spanned::new(
        SST::Base(Base::assign(
            Spanned::new(Pattern::Symbol(sym), span.clone()),
            init_rhs,
        )),
        span.clone(),
    )
}

fn rewrite_opaque_block(
    stmts: &mut Vec<Spanned<SST>>,
    span: &Span,
    current_scope: &mut Scope,
    adt_ctors: &ExternalAdtCtorMap,
    stack: &mut Vec<ActiveOpaqueScope>,
    next_sym: &mut usize,
    used_syms: &mut BTreeSet<UniqueSymbol>,
) {
    let seed = seed_block_initial_opaque_decls(stmts);

    let own_scope_sym = if seed.has_any_opaque {
        let sym = UniqueSymbol(*next_sym);
        *next_sym += 1;
        current_scope.locals.push(sym);
        Some(sym)
    } else {
        None
    };

    let pushed = seed.has_any_opaque
        || seed.has_any_type_or_use
        || !seed.records.is_empty()
        || !seed.ctors.is_empty();
    if pushed {
        stack.push(ActiveOpaqueScope {
            scope_sym: own_scope_sym,
            records: seed.records,
            ctors: seed.ctors,
        });
    }

    for stmt in stmts.iter_mut() {
        if pushed {
            if let Some(top) = stack.last_mut() {
                apply_stmt_opaque_update(&stmt.item, adt_ctors, top);
            }
        }
        rewrite_opaque_expr(stmt, current_scope, adt_ctors, stack, next_sym, used_syms);
    }

    if pushed {
        stack.pop();
    }

    if let Some(sym) = own_scope_sym {
        stmts.insert(0, make_opaque_scope_init_stmt(sym, span));
        used_syms.remove(&sym);
    }
}

fn rewrite_opaque_scope_body(
    body: &mut Spanned<SST>,
    scope: &mut Scope,
    adt_ctors: &ExternalAdtCtorMap,
    stack: &mut Vec<ActiveOpaqueScope>,
    next_sym: &mut usize,
) -> BTreeSet<UniqueSymbol> {
    let mut used_syms: BTreeSet<UniqueSymbol> = BTreeSet::new();
    rewrite_opaque_expr(body, scope, adt_ctors, stack, next_sym, &mut used_syms);
    used_syms
}

fn rewrite_opaque_expr(
    sst: &mut Spanned<SST>,
    current_scope: &mut Scope,
    adt_ctors: &ExternalAdtCtorMap,
    stack: &mut Vec<ActiveOpaqueScope>,
    next_sym: &mut usize,
    used_syms: &mut BTreeSet<UniqueSymbol>,
) {
    let span = sst.span.clone();
    match &mut sst.item {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
            let child_used = rewrite_opaque_scope_body(
                &mut sl.body,
                &mut sl.scope,
                adt_ctors,
                stack,
                next_sym,
            );
            for sym in child_used {
                sl.scope.nonlocals.push(sym);
                used_syms.insert(sym);
            }
        }
        SST::ScopedModule(sm) => {
            let child_used = rewrite_opaque_scope_body(
                &mut sm.body,
                &mut sm.scope,
                adt_ctors,
                stack,
                next_sym,
            );
            for sym in child_used {
                sm.scope.nonlocals.push(sym);
                used_syms.insert(sym);
            }
        }
        SST::ScopedHandle(sh) => {
            let body_used = rewrite_opaque_scope_body(
                &mut sh.body,
                &mut sh.body_scope,
                adt_ctors,
                stack,
                next_sym,
            );
            for sym in body_used {
                sh.body_scope.nonlocals.push(sym);
                used_syms.insert(sym);
            }
            let mut disp_used: BTreeSet<UniqueSymbol> = BTreeSet::new();
            for arm in &mut sh.arms {
                if let HandleArmMatch::Effect(eff) = &mut arm.matcher {
                    rewrite_opaque_expr(
                        eff,
                        &mut sh.dispatch_scope,
                        adt_ctors,
                        stack,
                        next_sym,
                        &mut disp_used,
                    );
                }
                if let Some(g) = &mut arm.guard {
                    rewrite_opaque_expr(
                        g,
                        &mut sh.dispatch_scope,
                        adt_ctors,
                        stack,
                        next_sym,
                        &mut disp_used,
                    );
                }
                rewrite_opaque_expr(
                    &mut arm.body,
                    &mut sh.dispatch_scope,
                    adt_ctors,
                    stack,
                    next_sym,
                    &mut disp_used,
                );
            }
            for sym in disp_used {
                sh.dispatch_scope.nonlocals.push(sym);
                used_syms.insert(sym);
            }
        }
        SST::ScopedRestart(sr) => {
            let body_used = rewrite_opaque_scope_body(
                &mut sr.body,
                &mut sr.body_scope,
                adt_ctors,
                stack,
                next_sym,
            );
            for sym in body_used {
                sr.body_scope.nonlocals.push(sym);
                used_syms.insert(sym);
            }
            let mut disp_used: BTreeSet<UniqueSymbol> = BTreeSet::new();
            for arm in &mut sr.arms {
                rewrite_opaque_expr(
                    &mut arm.body,
                    &mut sr.dispatch_scope,
                    adt_ctors,
                    stack,
                    next_sym,
                    &mut disp_used,
                );
            }
            for sym in disp_used {
                sr.dispatch_scope.nonlocals.push(sym);
                used_syms.insert(sym);
            }
        }
        SST::Base(base) => match base {
            Base::Builtin(Builtin::Inspect) => {
                let active = active_opaque_scope_syms(stack);
                if !active.is_empty() {
                    let list_items: Vec<Spanned<SST>> = active
                        .into_iter()
                        .map(|sym| {
                            used_syms.insert(sym);
                            Spanned::new(SST::Base(Base::Symbol(sym)), span.clone())
                        })
                        .collect();
                    *sst = Spanned::new(
                        SST::Base(Base::call(
                            Spanned::new(
                                SST::Base(Base::Builtin(Builtin::InspectScoped)),
                                span.clone(),
                            ),
                            Spanned::new(SST::Base(Base::List(list_items)), span.clone()),
                        )),
                        span,
                    );
                }
            }
            Base::Label(sym, ctor) => {
                if *sym != PORTABLE_CONST_LABEL_SYM {
                    if let Some((type_name, scope_sym)) = lookup_opaque_ctor(stack, ctor) {
                        used_syms.insert(scope_sym);
                        let orig = mem::replace(
                            sst,
                            Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
                        );
                        *sst =
                            wrap_seal_call(Builtin::SealOpaqueLabel, type_name, scope_sym, orig);
                    }
                }
            }
            Base::NominalRecord(name, fields) | Base::NominalRecordDefaults(name, fields) => {
                for (_, v) in fields.iter_mut() {
                    rewrite_opaque_expr(v, current_scope, adt_ctors, stack, next_sym, used_syms);
                }
                if let Some((type_name, scope_sym)) = lookup_opaque_record(stack, name) {
                    used_syms.insert(scope_sym);
                    let orig = mem::replace(
                        sst,
                        Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
                    );
                    *sst = wrap_seal_call(Builtin::SealOpaqueRecord, type_name, scope_sym, orig);
                }
            }
            Base::NominalRecordUpdate(name, base_expr, fields) => {
                rewrite_opaque_expr(
                    base_expr,
                    current_scope,
                    adt_ctors,
                    stack,
                    next_sym,
                    used_syms,
                );
                for (_, v) in fields.iter_mut() {
                    rewrite_opaque_expr(v, current_scope, adt_ctors, stack, next_sym, used_syms);
                }
                if let Some((type_name, scope_sym)) = lookup_opaque_record(stack, name) {
                    used_syms.insert(scope_sym);
                    let orig = mem::replace(
                        sst,
                        Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
                    );
                    *sst = wrap_seal_call(Builtin::SealOpaqueRecord, type_name, scope_sym, orig);
                }
            }
            Base::Block(xs) => {
                rewrite_opaque_block(
                    xs,
                    &span,
                    current_scope,
                    adt_ctors,
                    stack,
                    next_sym,
                    used_syms,
                );
            }
            Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    rewrite_opaque_expr(x, current_scope, adt_ctors, stack, next_sym, used_syms);
                }
            }
            Base::Record(fs) => {
                for (_, v) in fs {
                    rewrite_opaque_expr(v, current_scope, adt_ctors, stack, next_sym, used_syms);
                }
            }
            Base::RecordUpdate(b, fs) => {
                rewrite_opaque_expr(b, current_scope, adt_ctors, stack, next_sym, used_syms);
                for (_, v) in fs {
                    rewrite_opaque_expr(v, current_scope, adt_ctors, stack, next_sym, used_syms);
                }
            }
            Base::Assign(_, e)
            | Base::DeclareMut(_, e)
            | Base::MutAssign(_, e)
            | Base::Field(e, _)
            | Base::Module(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e) => {
                rewrite_opaque_expr(e, current_scope, adt_ctors, stack, next_sym, used_syms);
            }
            Base::TypeUse(tu) => {
                rewrite_opaque_expr(
                    &mut tu.0,
                    current_scope,
                    adt_ctors,
                    stack,
                    next_sym,
                    used_syms,
                );
            }
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                rewrite_opaque_expr(a, current_scope, adt_ctors, stack, next_sym, used_syms);
                rewrite_opaque_expr(b, current_scope, adt_ctors, stack, next_sym, used_syms);
            }
            Base::If(c, t, e) => {
                rewrite_opaque_expr(c, current_scope, adt_ctors, stack, next_sym, used_syms);
                rewrite_opaque_expr(t, current_scope, adt_ctors, stack, next_sym, used_syms);
                rewrite_opaque_expr(e, current_scope, adt_ctors, stack, next_sym, used_syms);
            }
            Base::Match(s, arms) => {
                rewrite_opaque_expr(s, current_scope, adt_ctors, stack, next_sym, used_syms);
                for a in arms {
                    if let Some(g) = &mut a.guard {
                        rewrite_opaque_expr(
                            g,
                            current_scope,
                            adt_ctors,
                            stack,
                            next_sym,
                            used_syms,
                        );
                    }
                    rewrite_opaque_expr(
                        &mut a.body,
                        current_scope,
                        adt_ctors,
                        stack,
                        next_sym,
                        used_syms,
                    );
                }
            }
            Base::Impl(imp) => {
                for (_, _, m) in &mut imp.methods {
                    rewrite_opaque_expr(m, current_scope, adt_ctors, stack, next_sym, used_syms);
                }
            }
            Base::Restart { body, arms } => {
                rewrite_opaque_expr(body, current_scope, adt_ctors, stack, next_sym, used_syms);
                for a in arms {
                    rewrite_opaque_expr(
                        &mut a.body,
                        current_scope,
                        adt_ctors,
                        stack,
                        next_sym,
                        used_syms,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                rewrite_opaque_expr(body, current_scope, adt_ctors, stack, next_sym, used_syms);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(e) = &mut a.kind {
                        rewrite_opaque_expr(
                            e,
                            current_scope,
                            adt_ctors,
                            stack,
                            next_sym,
                            used_syms,
                        );
                    }
                    if let Some(g) = &mut a.guard {
                        rewrite_opaque_expr(
                            g,
                            current_scope,
                            adt_ctors,
                            stack,
                            next_sym,
                            used_syms,
                        );
                    }
                    rewrite_opaque_expr(
                        &mut a.body,
                        current_scope,
                        adt_ctors,
                        stack,
                        next_sym,
                        used_syms,
                    );
                }
            }
            Base::TypeDecl(td) => match &mut td.body {
                crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                    rewrite_opaque_expr(
                        predicate,
                        current_scope,
                        adt_ctors,
                        stack,
                        next_sym,
                        used_syms,
                    );
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    rewrite_opaque_expr(
                        &mut c.predicate,
                        current_scope,
                        adt_ctors,
                        stack,
                        next_sym,
                        used_syms,
                    );
                }
                _ => {}
            },
            Base::Wildcard
            | Base::Lit(_)
            | Base::Symbol(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::Trait(_) => {}
        },
    }
}
