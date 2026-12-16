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
        effect::WARNING_EFFECT_ID,
        lambda::{Captured, Lambda},
        lit::Lit,
        number::split_number,
        opcode::Opcode,
        span::{Span, Spanned},
        data::Builtin,
        Data,
    },
    compat::*,
    compiler::{
        syntax::Syntax,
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
            ScopedModule, ScopedRestart, UnaryOp, SST,
        },
    },
};

/// Hashable deduplication key for O(1) constant-pool interning during bytecode
/// compilation (never stored on the resulting [`Lambda`]).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ConstKey {
    Unit,
    Bool(bool),
    Int(i64),
    FloatBits(u64),
    Rat(crate::common::rat::Rat),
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
/// verified bytecode. Note that this struct should not be controlled manually;
/// use the `gen` function instead.
pub struct Compiler {
    /// The previous compiler (when compiling nested scopes).
    enclosing: Option<Box<Compiler>>,
    /// The current bytecode emission target.
    lambda: Lambda,
    /// Compile-time O(1) interning table for scalar/string/symbol constants in
    /// `self.lambda.constants`.
    const_index: HashMap<ConstKey, usize>,
    /// Determined in hoisting.
    scope: Scope,
    /// If compiling a directly self-recursive lambda (`f = pat -> ... f ...`),
    /// references to this symbol emit `Opcode::LoadSelf` instead of capturing.
    self_symbol: Option<UniqueSymbol>,
    /// Single-definition self-recursive local bindings in the current scope
    /// eligible for `Opcode::LoadSelf`.
    load_self_candidates: HashSet<UniqueSymbol>,
    /// Static last-use Vaporization move plan for the current scope (ADR-0007).
    move_plan: MovePlan,
    /// Preorder count of `Base::Symbol` nodes visited in the current scope.
    sym_visit_count: usize,
    /// Span keys `(source_ptr, offset, len)` of `Lit::Decimal` literals that
    /// type-inference constrained to `Ty::Float` (all others lower to exact `Rat`).
    decimal_float_spans: Arc<HashSet<(usize, usize, usize)>>,
}

impl Compiler {
    pub fn compile(tree: Spanned<SST>, scope: Scope) -> Result<Arc<Lambda>, Syntax> {
        Self::compile_with_float_spans(tree, scope, Arc::new(HashSet::new()))
    }

    pub fn compile_with_float_spans(
        tree: Spanned<SST>,
        scope: Scope,
        decimal_float_spans: Arc<HashSet<(usize, usize, usize)>>,
    ) -> Result<Arc<Lambda>, Syntax> {
        let mut compiler = Compiler::base_with_floats(scope, decimal_float_spans);
        compiler.setup_scope_recursion(&tree);
        compiler.move_plan = analyze_scope_moves(&tree, &compiler.scope, &[]);
        compiler.walk(&tree)?;
        debug_assert_eq!(compiler.sym_visit_count, compiler.move_plan.total_sites);
        debug_assert_eq!(
            compiler.lambda.verify_detailed().err(),
            None,
            "compiled bytecode failed CFG stack-height verifier:\n{}",
            compiler.lambda
        );
        return Ok(Arc::new(compiler.lambda));
    }

    /// Construct a new `Compiler`.
    fn base_with_floats(
        scope: Scope,
        decimal_float_spans: Arc<HashSet<(usize, usize, usize)>>,
    ) -> Compiler {
        let mut lambda = Lambda::empty();
        lambda.decls = scope.locals.len();
        Compiler {
            enclosing: None,
            lambda,
            const_index: HashMap::new(),
            scope,
            self_symbol: None,
            load_self_candidates: HashSet::new(),
            move_plan: MovePlan::default(),
            sym_visit_count: 0,
            decimal_float_spans,
        }
    }

    /// Interns `data` into `self.lambda.constants` in O(1) amortized time for
    /// hashable scalars/strings/labels/builtins and appends unique child
    /// `Data::Lambda` values directly without O(K) deep bytecode comparisons.
    fn intern_const(&mut self, data: Data) -> usize {
        if let Some(key) = ConstKey::from_data(&data) {
            if let Some(&idx) = self.const_index.get(&key) {
                return idx;
            }
            let idx = self.lambda.constants.len();
            self.lambda.constants.push(data);
            self.const_index.insert(key, idx);
            idx
        } else if matches!(data, Data::Lambda(_)) {
            let idx = self.lambda.constants.len();
            self.lambda.constants.push(data);
            idx
        } else {
            self.lambda.index_data(data)
        }
    }

    /// Analyzes the current scope's `SST` for recursive closure cycles (ADR-0003):
    /// - Direct self-recursive bindings (`f = pat -> ... f ...`, never mutated
    ///   and not captured by nested child closures) use `Opcode::LoadSelf`
    ///   with zero heap capture cells.
    /// - Mutually recursive or nested-capture cyclic bindings (`even`/`odd`)
    ///   emit `Opcode::InitRecGroup` so sibling captures hold cycle-free
    ///   `Weak<RecGroup>` back-edges.
    fn setup_scope_recursion(&mut self, body: &Spanned<SST>) {
        let analysis = analyze_scope_cycles(body, &self.scope);
        self.load_self_candidates = analysis.load_self;
        if !analysis.rec_group_locals.is_empty() {
            self.lambda.emit(Opcode::InitRecGroup);
            self.lambda
                .emit_bytes(&mut split_number(analysis.rec_group_locals.len()));
            for local_idx in analysis.rec_group_locals {
                self.lambda.emit_bytes(&mut split_number(local_idx));
            }
        }
    }

    /// Replace the current compiler with a fresh one,
    /// keeping a reference to the old one in `self.enclosing`,
    /// and moving the FFI into the current compiler.
    fn enter_scope(&mut self, scope: Scope) {
        // let ffi = mem::replace(&mut self.ffi, FFI::new());
        let nested = Compiler::base_with_floats(scope, Arc::clone(&self.decimal_float_spans));
        let enclosing = mem::replace(self, nested);
        self.enclosing = Some(Box::new(enclosing));
    }

    /// Restore the enclosing compiler,
    /// returning the nested one for data (Lambda) extraction,
    /// and moving the FFI mappings back into the enclosing compiler.
    fn exit_scope(&mut self) -> Compiler {
        // let ffi = mem::replace(&mut self.ffi, FFI::new());
        let enclosing = mem::replace(&mut self.enclosing, None);
        let nested = match enclosing {
            Some(compiler) => mem::replace(self, *compiler),
            None => unreachable!("Can not go back past root copiler"),
        };
        // self.ffi = ffi;
        return nested;
    }

    /// Walks an SST to generate bytecode in non-tail position.
    #[inline]
    fn walk(&mut self, sst: &Spanned<SST>) -> Result<(), Syntax> {
        self.walk_expr(sst, false)
    }

    /// Walks an SST to generate bytecode, emitting static `TailCall` /
    /// `TailCallSelf` opcodes when `in_tail` is `true` inside a callable frame.
    fn walk_expr(&mut self, sst: &Spanned<SST>, in_tail: bool) -> Result<(), Syntax> {
        // the entire span of the current node
        self.lambda.emit_span(&sst.span);

        // push left, push right, push center (borrow `&sst.item` with zero AST cloning)
        match &sst.item {
            SST::Base(Base::Wildcard) => unreachable!("wildcards are rejected during hoisting"),
            SST::Base(Base::Lit(lit)) => Ok(self.lit_spanned(lit, &sst.span)),
            SST::Base(Base::Symbol(unique)) => Ok(self.symbol_from_walk(*unique)),
            SST::Base(Base::Block(block)) => self.block(block, in_tail),
            SST::Base(Base::Label(_, name)) => {
                let index = self.intern_const(Data::label(name.clone(), Data::Unit));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(index));
                Ok(())
            }
            SST::Base(Base::Tuple(tuple)) => self.tuple(tuple),
            SST::Base(Base::List(items)) => self.list(items),
            SST::Base(Base::Record(fields) | Base::NominalRecord(_, fields)) => self.record(fields),
            SST::Base(
                Base::RecordUpdate(base, fields) | Base::NominalRecordUpdate(_, base, fields),
            ) => self.record_update(base, fields, &sst.span),
            SST::Base(Base::Field(rec, name)) => self.field(rec, name, &sst.span),
            SST::Base(Base::Assign(pattern, expression)) => self.assign(pattern, expression),
            SST::Base(Base::DeclareMut(_, _) | Base::MutAssign(_, _)) => {
                unreachable!("mutable declarations and mutations are lowered to Assign during hoisting")
            }
            SST::ScopedLambda(ScopedLambda { arg, body, scope }) => {
                self.lambda(arg, body, scope.clone())
            }
            SST::ScopedModule(ScopedModule {
                body,
                scope,
                exports,
                ..
            }) => self.module(body, scope.clone(), exports, &sst.span),
            SST::ScopedHandle(handle) => self.handle(handle, &sst.span),
            SST::ScopedRestart(restart) => self.restart(restart, &sst.span),
            SST::ScopedDefer(defer_thunk) => {
                self.lambda(&defer_thunk.arg, &defer_thunk.body, defer_thunk.scope.clone())?;
                self.lambda.emit_span(&sst.span);
                self.lambda.emit(Opcode::Defer);
                self.lit(Lit::Unit);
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
            SST::Base(Base::TypeUse(_)) => {
                self.lit(Lit::Unit);
                Ok(())
            }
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
                self.lambda.emit_span(&sst.span);
                self.lambda.emit(Opcode::Raise);
                Ok(())
            }
            SST::Base(Base::Warn(expr)) => {
                self.walk(expr)?;
                self.lambda.emit_span(&sst.span);
                self.lambda.emit(Opcode::Warn);
                Ok(())
            }
            SST::Base(Base::Effect(symbol, name)) => {
                if sst.span.source().is_builtin_std() {
                    if let Some(reserved_id) =
                        crate::common::effect::builtin_std_effect_id(name)
                    {
                        let index = self
                            .lambda
                            .index_data(Data::effect(reserved_id, name.clone()));
                        self.lambda.emit(Opcode::Con);
                        self.lambda.emit_bytes(&mut split_number(index));
                    } else {
                        let index = self.intern_const(Data::string(name.clone()));
                        self.lambda.emit(Opcode::Con);
                        self.lambda.emit_bytes(&mut split_number(index));
                        self.lambda.emit(Opcode::Effect);
                    }
                } else {
                    let index = self.intern_const(Data::string(name.clone()));
                    self.lambda.emit(Opcode::Con);
                    self.lambda.emit_bytes(&mut split_number(index));
                    self.lambda.emit(Opcode::Effect);
                }
                self.resolve_assign(*symbol);
                self.lit(Lit::Unit);
                Ok(())
            }
            SST::Base(Base::Builtin(builtin)) => {
                let index = self.intern_const(Data::Builtin(*builtin));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(index));
                Ok(())
            }
            // Type declarations and ascriptions are statically verified in `Unifier`
            // and erased here with zero runtime overhead.
            SST::Base(Base::TypeDecl(_) | Base::EffectAlias(_, _)) => {
                self.lit(Lit::Unit);
                Ok(())
            }
            SST::Base(Base::Trait(_) | Base::Impl(_)) => {
                unreachable!("trait and impl declarations are elaborated before bytecode compilation")
            }
            SST::Base(Base::TypeAscribe(expr, _)) => self.walk_expr(expr, in_tail),
        }
    }

    // TODO: closures are just lambdas + records
    // refactor as such?

    /// Resolves a `Base::Symbol` visited via `walk`, emitting `Opcode::Move`
    /// when static last-use Vaporization proves the local slot is dead after
    /// this read.
    fn symbol_from_walk(&mut self, unique_symbol: UniqueSymbol) {
        let site = self.sym_visit_count;
        self.sym_visit_count += 1;

        if self.self_symbol == Some(unique_symbol) {
            self.lambda.emit(Opcode::LoadSelf);
            return;
        }

        if let Some(i) = self.scope.local_index(unique_symbol) {
            if self.move_plan.should_move(site) {
                self.lambda.emit(Opcode::Move);
            } else {
                self.lambda.emit(Opcode::Load);
            }
            self.lambda.emit_bytes(&mut split_number(i));
        } else if let Some(i) = self.scope.nonlocal_index(unique_symbol) {
            self.lambda.emit(Opcode::LoadCap);
            self.lambda.emit_bytes(&mut split_number(i));
        } else {
            unreachable!("Hoister guarantees every referenced symbol is local or captured")
        }
    }

    /// Resolves a synthetic symbol lookup (never increments `sym_visit_count`).
    fn symbol(&mut self, unique_symbol: UniqueSymbol) {
        if self.self_symbol == Some(unique_symbol) {
            self.lambda.emit(Opcode::LoadSelf);
            return;
        }

        let index = if let Some(i) = self.scope.local_index(unique_symbol) {
            self.lambda.emit(Opcode::Load);
            i
        } else if let Some(i) = self.scope.nonlocal_index(unique_symbol) {
            self.lambda.emit(Opcode::LoadCap);
            i
        } else {
            unreachable!("Hoister guarantees every referenced symbol is local or captured")
        };

        self.lambda.emit_bytes(&mut split_number(index));
    }

    /// Takes a `Data` leaf and produces bytecode to load the constant.
    fn lit(&mut self, lit: Lit) {
        self.lambda.emit(Opcode::Con);
        let mut split = split_number(self.intern_const(lit.to_data()));
        self.lambda.emit_bytes(&mut split);
    }

    /// Lowers a spanned literal, honoring Option B `VarKind::Fractional`
    /// resolution for `Lit::Decimal` (`Data::Float` when float-constrained,
    /// exact `Data::Rat` otherwise).
    fn lit_spanned(&mut self, lit: &Lit, span: &Span) {
        let data = match lit {
            Lit::Decimal(pair) => {
                if self.decimal_float_spans.contains(&span.key()) {
                    Data::Float(pair.1)
                } else {
                    Data::rat(pair.0)
                }
            }
            other => other.clone().to_data(),
        };
        self.lambda.emit(Opcode::Con);
        let mut split = split_number(self.intern_const(data));
        self.lambda.emit_bytes(&mut split);
    }

    /// A block is a series of expressions where the last is returned.
    /// Each sub-expression is walked, the last value is left on the stack.
    fn block(&mut self, children: &[Spanned<SST>], in_tail: bool) -> Result<(), Syntax> {
        if children.is_empty() {
            self.lit(Lit::Unit);
            return Ok(());
        }

        let last_idx = children.len() - 1;
        for (idx, child) in children.iter().enumerate() {
            let is_last = idx == last_idx;
            self.walk_expr(child, is_last && in_tail)?;
            if !is_last {
                self.lambda.emit(Opcode::Del);
            }
        }
        Ok(())
    }

    /// Generates a Tuple construction
    /// that loads all fields in the tuple
    /// then rips them off the stack into a vec.
    fn tuple(&mut self, tuple: &[Spanned<SST>]) -> Result<(), Syntax> {
        let length = tuple.len();

        for item in tuple.iter() {
            self.walk(item)?;
        }

        self.lambda.emit(Opcode::Tuple);
        self.lambda.emit_bytes(&mut split_number(length));
        Ok(())
    }

    fn list(&mut self, items: &[Spanned<SST>]) -> Result<(), Syntax> {
        let length = items.len();
        for item in items {
            self.walk(item)?;
        }
        self.lambda.emit(Opcode::List);
        self.lambda.emit_bytes(&mut split_number(length));
        Ok(())
    }

    fn record(&mut self, fields: &[(String, Spanned<SST>)]) -> Result<(), Syntax> {
        let count = fields.len();
        for (name, value) in fields {
            let key_index = self.intern_const(Data::string(name.clone()));
            self.lambda.emit(Opcode::Con);
            self.lambda.emit_bytes(&mut split_number(key_index));
            self.walk(value)?;
        }
        self.lambda.emit(Opcode::Record);
        self.lambda.emit_bytes(&mut split_number(count));
        Ok(())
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
        let count = fields.len();
        for (name, value) in fields {
            let key_index = self.intern_const(Data::string(name.clone()));
            self.lambda.emit(Opcode::Con);
            self.lambda.emit_bytes(&mut split_number(key_index));
            self.walk(value)?;
        }
        self.walk(base)?;
        self.lambda.emit_span(span);
        self.lambda.emit(Opcode::RecordUpdate);
        self.lambda.emit_bytes(&mut split_number(count));
        Ok(())
    }

    fn field(&mut self, record: &Spanned<SST>, name: &str, span: &Span) -> Result<(), Syntax> {
        self.walk(record)?;
        let key_index = self.intern_const(Data::string(name));
        self.lambda.emit(Opcode::Con);
        self.lambda.emit_bytes(&mut split_number(key_index));
        self.lambda.emit_span(span);
        self.lambda.emit(Opcode::Field);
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
        let mut captures = vec![];
        for nonlocal in scope.nonlocals.as_slice().iter() {
            let captured = if self.scope.is_local(*nonlocal) {
                let index = self.scope.local_index(*nonlocal).unwrap();
                self.lambda.emit(Opcode::Capture);
                self.lambda.emit_bytes(&mut split_number(index));
                Captured::Local(index)
            } else {
                Captured::Nonlocal(self.scope.nonlocal_index(*nonlocal).unwrap())
            };
            captures.push(captured);
        }

        self.enter_scope(scope);
        {
            self.lambda.captures = captures;
            // Discard unit arg passed to module thunk.
            self.lambda.emit(Opcode::Del);
            self.setup_scope_recursion(body);
            let export_syms: Vec<UniqueSymbol> = exports.iter().map(|(_, u)| *u).collect();
            self.move_plan = analyze_scope_moves(body, &self.scope, &export_syms);
            self.walk(body)?;
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            // Discard body's final value; module evaluates to its export record.
            self.lambda.emit(Opcode::Del);

            let export_count = exports.len();
            for (name, unique) in exports {
                let key_index = self.intern_const(Data::string(name.clone()));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(key_index));
                self.symbol(*unique);
            }
            self.lambda.emit(Opcode::Record);
            self.lambda.emit_bytes(&mut split_number(export_count));

            self.lambda.emit(Opcode::Return);
            self.lambda
                .emit_bytes(&mut split_number(self.scope.locals.len()));
        }
        let lambda = self.exit_scope().lambda;

        // Immediately call the module closure with `()`.
        self.lit(Lit::Unit);
        let is_zero_cap = lambda.captures.is_empty();
        let lambda_index = self.intern_const(Data::Lambda(Arc::new(lambda)));
        if is_zero_cap {
            self.lambda.emit(Opcode::Con);
        } else {
            self.lambda.emit(Opcode::Closure);
        }
        self.lambda.emit_bytes(&mut split_number(lambda_index));
        self.lambda.emit_span(span);
        self.lambda.emit(Opcode::Call);
        Ok(())
    }

    fn capture_nonlocals(&mut self, scope: &Scope) -> Vec<Captured> {
        let mut captures = Vec::with_capacity(scope.nonlocals.len());
        for nonlocal in scope.nonlocals.as_slice().iter() {
            let captured = if self.scope.is_local(*nonlocal) {
                let index = self.scope.local_index(*nonlocal).unwrap();
                self.lambda.emit(Opcode::Capture);
                self.lambda.emit_bytes(&mut split_number(index));
                Captured::Local(index)
            } else {
                Captured::Nonlocal(self.scope.nonlocal_index(*nonlocal).unwrap())
            };
            captures.push(captured);
        }
        captures
    }

    /// Compiles an in-language `handle <body> { | Eff pat -> arm_body }` block.
    ///
    /// Emits two closures onto the stack followed by `Opcode::Handler`:
    /// 1. `body_thunk = () -> <body>`, executed inside a child [`Fiber`].
    /// 2. `dispatch_fn = (raised_eff, payload, resume) -> ...`, which matches
    ///    the raised nominal `EffectId` and payload pattern, binds `resume` to
    ///    the one-shot delimited continuation, and directly tail-returns from
    ///    every arm so tail-resumptive handlers run in O(1) stack space. If no
    ///    arm matches, the fallthrough emits `resume (raised_eff payload)`,
    ///    transparently forwarding the effect to any enclosing `handle` block
    ///    or Rust host scheduler.
    fn handle(&mut self, handle: &ScopedHandle<Spanned<SST>>, span: &Span) -> Result<(), Syntax> {
        // 1. Compile body thunk: `() -> <body>`
        let body_captures = self.capture_nonlocals(&handle.body_scope);
        self.enter_scope(handle.body_scope.clone());
        {
            self.lambda.captures = body_captures;
            self.lambda.emit(Opcode::Del); // discard unit arg
            self.setup_scope_recursion(&handle.body);
            self.move_plan = analyze_scope_moves(&handle.body, &self.scope, &[]);
            self.walk_expr(&handle.body, true)?;
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            self.lambda.emit(Opcode::Return);
            self.lambda
                .emit_bytes(&mut split_number(self.scope.locals.len()));
        }
        let body_lambda = self.exit_scope().lambda;
        let body_idx = self.intern_const(Data::Lambda(Arc::new(body_lambda)));
        self.lambda.emit(Opcode::Closure);
        self.lambda.emit_bytes(&mut split_number(body_idx));

        // 2. Compile dispatch closure:
        //    `(raised_eff, payload, cap_record, internal_decline) -> ...`
        let dispatch_captures = self.capture_nonlocals(&handle.dispatch_scope);
        self.enter_scope(handle.dispatch_scope.clone());
        {
            self.lambda.captures = dispatch_captures;
            let mut arm_exprs: Vec<Spanned<SST>> = Vec::with_capacity(handle.arms.len() * 2);
            for a in &handle.arms {
                if let Some(g) = &a.guard {
                    arm_exprs.push(g.clone());
                }
                arm_exprs.push(a.body.clone());
            }
            self.setup_scope_recursion(&Spanned::new(SST::Base(Base::Block(arm_exprs)), span.clone()));
            self.move_plan = analyze_handle_dispatch_moves(&handle.arms, &self.scope);
            let locals_count = self.scope.locals.len();

            // Unpack the 4-tuple passed by `Fiber::dispatch_yield`
            self.lambda.emit(Opcode::UnTuple);
            self.lambda.emit_bytes(&mut split_number(0));
            self.resolve_assign(handle.raised_eff_sym);

            self.lambda.emit(Opcode::UnTuple);
            self.lambda.emit_bytes(&mut split_number(1));
            self.resolve_assign(handle.payload_sym);

            if let Some(cap_sym) = handle.cap_sym {
                self.lambda.emit(Opcode::UnTuple);
                self.lambda.emit_bytes(&mut split_number(2));
                self.resolve_assign(cap_sym);
            }

            self.lambda.emit(Opcode::UnTuple);
            self.lambda.emit_bytes(&mut split_number(3));
            self.resolve_assign(handle.decline_sym);

            self.lambda.emit(Opcode::Del);

            for arm in &handle.arms {
                let eff_mismatch = match &arm.matcher {
                    HandleArmMatch::Effect(eff_expr) => {
                        self.symbol(handle.raised_eff_sym);
                        self.walk(eff_expr)?;
                        self.lambda.emit(Opcode::Equal);
                        self.lambda.emit_jump(Opcode::JumpIfFalse)
                    }
                    HandleArmMatch::Raise => {
                        self.symbol(handle.raised_eff_sym);
                        self.lambda.emit(Opcode::IsCondition);
                        self.lambda.emit_jump(Opcode::JumpIfFalse)
                    }
                    HandleArmMatch::Warn => {
                        self.symbol(handle.raised_eff_sym);
                        let warn_idx = self
                            .lambda
                            .index_data(Data::effect(WARNING_EFFECT_ID, "Warning"));
                        self.lambda.emit(Opcode::Con);
                        self.lambda.emit_bytes(&mut split_number(warn_idx));
                        self.lambda.emit(Opcode::Equal);
                        self.lambda.emit_jump(Opcode::JumpIfFalse)
                    }
                };

                self.symbol(handle.payload_sym);
                let mut pat_fails = Vec::new();
                self.destructure_fallible(&arm.pattern, &mut pat_fails);

                let guard_fail = if let Some(guard_expr) = &arm.guard {
                    self.walk(guard_expr)?;
                    Some(self.lambda.emit_jump(Opcode::JumpIfFalse))
                } else {
                    None
                };

                // Matched. Evaluate arm body and tail-return directly.
                self.walk_expr(&arm.body, true)?;
                self.lambda.emit(Opcode::Return);
                self.lambda.emit_bytes(&mut split_number(locals_count));

                self.lambda.patch_jump(eff_mismatch);
                for patch in pat_fails {
                    self.lambda.patch_jump(patch);
                }
                if let Some(gf) = guard_fail {
                    self.lambda.patch_jump(gf);
                }
            }

            // Fallthrough: no arm matched -> invoke internal `decline ()` in tail position,
            // forwarding the original effect (with all live restarts intact) to
            // enclosing handlers / host and forwarding their ResumeSignal back.
            self.lit(Lit::Unit);
            self.symbol(handle.decline_sym);
            self.lambda.emit_span(span);
            self.lambda.emit(Opcode::Call);
            self.lambda.emit(Opcode::Return);
            self.lambda.emit_bytes(&mut split_number(locals_count));
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
        }
        let dispatch_lambda = self.exit_scope().lambda;
        let dispatch_idx = self.intern_const(Data::Lambda(Arc::new(dispatch_lambda)));
        self.lambda.emit(Opcode::Closure);
        self.lambda.emit_bytes(&mut split_number(dispatch_idx));

        self.lambda.emit_span(span);
        self.lambda.emit(Opcode::Handler);
        Ok(())
    }

    /// Compiles `restart <body> { | <name> <pat> -> <recovery> }`.
    ///
    /// Emits `body_thunk`, the offered restart names list, and the `(name, arg)`
    /// recovery dispatch closure onto the stack, followed by `Opcode::Restart`.
    fn restart(
        &mut self,
        restart: &ScopedRestart<Spanned<SST>>,
        span: &Span,
    ) -> Result<(), Syntax> {
        // 1. Body thunk: `() -> <body>`
        let body_captures = self.capture_nonlocals(&restart.body_scope);
        self.enter_scope(restart.body_scope.clone());
        {
            self.lambda.captures = body_captures;
            self.lambda.emit(Opcode::Del);
            self.setup_scope_recursion(&restart.body);
            self.move_plan = analyze_scope_moves(&restart.body, &self.scope, &[]);
            self.walk_expr(&restart.body, true)?;
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
            self.lambda.emit(Opcode::Return);
            self.lambda
                .emit_bytes(&mut split_number(self.scope.locals.len()));
        }
        let body_lambda = self.exit_scope().lambda;
        let body_idx = self.intern_const(Data::Lambda(Arc::new(body_lambda)));
        self.lambda.emit(Opcode::Closure);
        self.lambda.emit_bytes(&mut split_number(body_idx));

        // 2. Ordered, deduplicated restart names offered by this scope
        let mut names = Vec::new();
        for arm in &restart.arms {
            if !names.iter().any(|n| n == &arm.name) {
                names.push(arm.name.clone());
            }
        }
        let names_data = Data::list(names.into_iter().map(Data::string).collect());
        let names_idx = self.intern_const(names_data);
        self.lambda.emit(Opcode::Con);
        self.lambda.emit_bytes(&mut split_number(names_idx));

        // 3. Recovery dispatch closure: `(name, arg) -> ...`
        let dispatch_captures = self.capture_nonlocals(&restart.dispatch_scope);
        self.enter_scope(restart.dispatch_scope.clone());
        {
            self.lambda.captures = dispatch_captures;
            let arm_bodies: Vec<Spanned<SST>> = restart.arms.iter().map(|a| a.body.clone()).collect();
            self.setup_scope_recursion(&Spanned::new(SST::Base(Base::Block(arm_bodies)), span.clone()));
            self.move_plan = analyze_restart_dispatch_moves(&restart.arms, &self.scope);
            let locals_count = self.scope.locals.len();

            self.lambda.emit(Opcode::UnTuple);
            self.lambda.emit_bytes(&mut split_number(0));
            self.resolve_assign(restart.name_sym);
            self.lambda.emit(Opcode::UnTuple);
            self.lambda.emit_bytes(&mut split_number(1));
            self.resolve_assign(restart.arg_sym);
            self.lambda.emit(Opcode::Del);

            for arm in &restart.arms {
                self.symbol(restart.name_sym);
                let name_idx = self.intern_const(Data::string(arm.name.clone()));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(name_idx));
                self.lambda.emit(Opcode::Equal);
                let name_mismatch = self.lambda.emit_jump(Opcode::JumpIfFalse);

                self.symbol(restart.arg_sym);
                let mut pat_fails = Vec::new();
                self.destructure_fallible(&arm.pattern, &mut pat_fails);

                self.walk_expr(&arm.body, true)?;
                self.lambda.emit(Opcode::Return);
                self.lambda.emit_bytes(&mut split_number(locals_count));

                self.lambda.patch_jump(name_mismatch);
                for patch in pat_fails {
                    self.lambda.patch_jump(patch);
                }
            }

            self.symbol(restart.arg_sym);
            self.lambda.emit_span(span);
            self.lambda.emit(Opcode::MatchFail);
            self.lambda.emit(Opcode::Return);
            self.lambda.emit_bytes(&mut split_number(locals_count));
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);
        }
        let dispatch_lambda = self.exit_scope().lambda;
        let dispatch_idx = self.intern_const(Data::Lambda(Arc::new(dispatch_lambda)));
        self.lambda.emit(Opcode::Closure);
        self.lambda.emit_bytes(&mut split_number(dispatch_idx));

        self.lambda.emit_span(span);
        self.lambda.emit(Opcode::Restart);
        Ok(())
    }

    /// Resolves the assignment of a variable.
    fn resolve_assign(&mut self, unique_symbol: UniqueSymbol) {
        let index = if let Some(i) = self.scope.local_index(unique_symbol) {
            self.lambda.emit(Opcode::Save);
            i
        } else if let Some(i) = self.scope.nonlocal_index(unique_symbol) {
            self.lambda.emit(Opcode::SaveCap);
            i
        } else {
            unreachable!("Hoister guarantees every assigned symbol is local or captured")
        };

        self.lambda.emit_bytes(&mut split_number(index));
    }

    /// Destructures an irrefutable pattern into a series of unpack and assign
    /// instructions. Consumes the topmost stack value.
    fn destructure(&mut self, pattern: &Spanned<Pattern<UniqueSymbol>>, redeclare: bool) {
        self.lambda.emit_span(&pattern.span);

        match &pattern.item {
            Pattern::Wildcard => {
                self.lambda.emit(Opcode::Del);
            }
            Pattern::Symbol(unique_symbol) => {
                self.resolve_assign(*unique_symbol);
            }
            Pattern::Lit(expected) => {
                self.lit_spanned(expected, &pattern.span);
                self.lambda.emit(Opcode::UnData);
            }
            Pattern::Label(name, inner) => {
                let kind_index = self.intern_const(Data::kind(name.clone()));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(kind_index));
                self.lambda.emit(Opcode::UnLabel);
                self.destructure(inner, redeclare);
            }
            Pattern::Tuple(tuple) => {
                // Verify exact tuple arity so `(a, b) = (1, 2, 3)` raises
                // `Match-Fail` instead of silently discarding trailing elements.
                self.lambda.emit(Opcode::Copy);
                let fail = self.lambda.emit_try_tuple_len(tuple.len());
                self.lambda.emit(Opcode::Del);
                let ok = self.lambda.emit_jump(Opcode::Jump);
                self.lambda.patch_jump(fail);
                self.lambda.emit(Opcode::MatchFail);
                self.lambda.patch_jump(ok);

                for (index, sub_pattern) in tuple.iter().enumerate() {
                    self.lambda.emit(Opcode::UnTuple);
                    self.lambda.emit_bytes(&mut split_number(index));
                    self.destructure(sub_pattern, redeclare);
                }
                // Delete the tuple moved to the top of the stack.
                self.lambda.emit(Opcode::Del);
            }
            Pattern::List { head, rest } => {
                let head_len = head.len();
                let exact = rest.is_none();
                // Verify the scrutinee is a list with exact length (no `..rest`)
                // or at least `head_len` elements (with `..rest`) before unpacking.
                // `Del` MUST run before `Jump ok` so resuming `Match-Fail` with
                // a replacement list keeps the resumed value on the stack.
                self.lambda.emit(Opcode::Copy);
                let fail = self.lambda.emit_try_list_len(head_len, exact);
                self.lambda.emit(Opcode::Del);
                let ok = self.lambda.emit_jump(Opcode::Jump);
                self.lambda.patch_jump(fail);
                self.lambda.emit(Opcode::MatchFail);
                self.lambda.patch_jump(ok);

                for (index, sub_pattern) in head.iter().enumerate() {
                    self.lambda.emit(Opcode::UnList);
                    self.lambda.emit_bytes(&mut split_number(index));
                    self.destructure(sub_pattern, redeclare);
                }
                if let Some(rest_pat) = rest {
                    self.lambda.emit(Opcode::UnListSlice);
                    self.lambda.emit_bytes(&mut split_number(head_len));
                    self.destructure(rest_pat, redeclare);
                }
                self.lambda.emit(Opcode::Del);
            }
            Pattern::Record { fields, .. } => {
                for (name, sub_pattern) in fields {
                    let key_index = self.intern_const(Data::string(name.clone()));
                    self.lambda.emit(Opcode::Con);
                    self.lambda.emit_bytes(&mut split_number(key_index));
                    self.lambda.emit(Opcode::UnRecord);
                    self.destructure(sub_pattern, redeclare);
                }
                self.lambda.emit(Opcode::Del);
            }
            Pattern::Typed(inner, _) => self.destructure(inner, redeclare),
            Pattern::As(alias, inner) => {
                self.lambda.emit(Opcode::Copy);
                self.resolve_assign(alias.item);
                self.destructure(inner, redeclare);
            }
        }
    }

    /// Destructures a fallible `match`-arm pattern against the top-of-stack
    /// value. On match, consumes the tested value and falls through; on
    /// mismatch, consumes the tested value and appends a jump patch offset to
    /// `fail_jumps` targeting the caller's failure handler.
    fn destructure_fallible(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        fail_jumps: &mut Vec<usize>,
    ) {
        self.lambda.emit_span(&pattern.span);

        match &pattern.item {
            Pattern::Wildcard => {
                self.lambda.emit(Opcode::Del);
            }
            Pattern::Symbol(unique_symbol) => {
                self.resolve_assign(*unique_symbol);
            }
            Pattern::Lit(expected) => {
                self.lit_spanned(expected, &pattern.span);
                fail_jumps.push(self.lambda.emit_jump(Opcode::TryUnData));
            }
            Pattern::Label(name, inner) => {
                let kind_index = self.intern_const(Data::kind(name.clone()));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(kind_index));
                fail_jumps.push(self.lambda.emit_jump(Opcode::TryUnLabel));
                self.destructure_fallible(inner, fail_jumps);
            }
            Pattern::Tuple(elems) => {
                let len = elems.len();
                fail_jumps.push(self.lambda.emit_try_tuple_len(len));

                let mut inner_fails = Vec::new();
                for (index, sub_pattern) in elems.iter().enumerate() {
                    self.lambda.emit(Opcode::UnTuple);
                    self.lambda.emit_bytes(&mut split_number(index));
                    self.destructure_fallible(sub_pattern, &mut inner_fails);
                }
                // Matched every element: pop the parent tuple.
                self.lambda.emit(Opcode::Del);

                if !inner_fails.is_empty() {
                    let skip_cleanup = self.lambda.emit_jump(Opcode::Jump);
                    for patch in inner_fails {
                        self.lambda.patch_jump(patch);
                    }
                    // Cleanup trampoline: pop parent tuple before jumping to outer failure target.
                    self.lambda.emit(Opcode::Del);
                    fail_jumps.push(self.lambda.emit_jump(Opcode::Jump));
                    self.lambda.patch_jump(skip_cleanup);
                }
            }
            Pattern::List { head, rest } => {
                let head_len = head.len();
                let exact = rest.is_none();
                fail_jumps.push(self.lambda.emit_try_list_len(head_len, exact));

                let mut inner_fails = Vec::new();
                for (index, sub_pattern) in head.iter().enumerate() {
                    self.lambda.emit(Opcode::UnList);
                    self.lambda.emit_bytes(&mut split_number(index));
                    self.destructure_fallible(sub_pattern, &mut inner_fails);
                }
                if let Some(rest_pat) = rest {
                    self.lambda.emit(Opcode::UnListSlice);
                    self.lambda.emit_bytes(&mut split_number(head_len));
                    self.destructure_fallible(rest_pat, &mut inner_fails);
                }
                self.lambda.emit(Opcode::Del);

                if !inner_fails.is_empty() {
                    let skip_cleanup = self.lambda.emit_jump(Opcode::Jump);
                    for patch in inner_fails {
                        self.lambda.patch_jump(patch);
                    }
                    self.lambda.emit(Opcode::Del);
                    fail_jumps.push(self.lambda.emit_jump(Opcode::Jump));
                    self.lambda.patch_jump(skip_cleanup);
                }
            }
            Pattern::Record { fields, .. } => {
                let mut inner_fails = Vec::new();
                if fields.is_empty() {
                    // Verify top-of-stack is a Record before matching `{}`.
                    self.lambda.emit(Opcode::Copy);
                    let is_rec_idx = self
                        .lambda
                        .index_data(Data::Builtin(crate::common::data::Builtin::IsRecord));
                    self.lambda.emit(Opcode::Con);
                    self.lambda.emit_bytes(&mut split_number(is_rec_idx));
                    self.lambda.emit(Opcode::Call);
                    inner_fails.push(self.lambda.emit_jump(Opcode::JumpIfFalse));
                }
                for (name, sub_pattern) in fields {
                    let key_index = self.intern_const(Data::string(name.clone()));
                    self.lambda.emit(Opcode::Con);
                    self.lambda.emit_bytes(&mut split_number(key_index));
                    inner_fails.push(self.lambda.emit_jump(Opcode::TryRecordField));
                    self.destructure_fallible(sub_pattern, &mut inner_fails);
                }
                self.lambda.emit(Opcode::Del);

                if !inner_fails.is_empty() {
                    let skip_cleanup = self.lambda.emit_jump(Opcode::Jump);
                    for patch in inner_fails {
                        self.lambda.patch_jump(patch);
                    }
                    self.lambda.emit(Opcode::Del);
                    fail_jumps.push(self.lambda.emit_jump(Opcode::Jump));
                    self.lambda.patch_jump(skip_cleanup);
                }
            }
            Pattern::Typed(inner, _) => self.destructure_fallible(inner, fail_jumps),
            Pattern::As(alias, inner) => {
                self.lambda.emit(Opcode::Copy);
                self.resolve_assign(alias.item);
                self.destructure_fallible(inner, fail_jumps);
            }
        }
    }

    fn match_expr(
        &mut self,
        scrutinee: &Spanned<SST>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        match_span: &Span,
        in_tail: bool,
    ) -> Result<(), Syntax> {
        self.walk(scrutinee)?;

        let mut end_jumps = Vec::with_capacity(arms.len());

        for arm in arms {
            self.lambda.emit(Opcode::Copy);
            let mut fail_jumps = Vec::new();
            self.destructure_fallible(&arm.pattern, &mut fail_jumps);

            // Optional boolean guard (`| pat if cond -> body`): if False,
            // fall through to the next arm with the preserved scrutinee intact.
            if let Some(guard) = &arm.guard {
                self.walk(guard)?;
                self.lambda.emit_span(&guard.span);
                fail_jumps.push(self.lambda.emit_jump(Opcode::JumpIfFalse));
            }

            // Pattern (and optional guard) succeeded: drop the preserved
            // scrutinee and evaluate the arm body.
            self.lambda.emit(Opcode::Del);
            self.walk_expr(&arm.body, in_tail)?;
            end_jumps.push(self.lambda.emit_jump(Opcode::Jump));

            // Pattern failed: stack still holds `[..., scrutinee]` for the next arm.
            for patch in fail_jumps {
                self.lambda.patch_jump(patch);
            }
        }

        // Fallthrough: no arm matched.
        self.lambda.emit_span(match_span);
        self.lambda.emit(Opcode::MatchFail);

        for patch in end_jumps {
            self.lambda.patch_jump(patch);
        }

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
                if let SST::ScopedLambda(ScopedLambda { arg, body, scope }) = &unwrapped.item {
                    // Tier 1 cycle elimination: drop self from captures and
                    // emit `Opcode::LoadSelf`/`CallSelf`/`TailCallSelf` inside the lambda body.
                    let mut trimmed_scope = scope.clone();
                    trimmed_scope.nonlocals.remove(&target_sym);
                    self.lambda_with_self(arg, body, trimmed_scope, Some(target_sym))?;
                    self.destructure(pattern, false);
                    self.lit(Lit::Unit);
                    return Ok(());
                }
                self.walk(unwrapped)?;
                self.destructure(pattern, false);
                self.lit(Lit::Unit);
                return Ok(());
            }
        }

        // eval the expression
        self.walk(expression)?;
        self.destructure(pattern, false);
        self.lit(Lit::Unit);
        Ok(())
    }

    /// Recursively compiles a lambda declaration in a new scope.
    fn lambda(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        expression: &Spanned<SST>,
        scope: Scope,
    ) -> Result<(), Syntax> {
        self.lambda_with_self(pattern, expression, scope, None)
    }

    fn lambda_with_self(
        &mut self,
        pattern: &Spanned<Pattern<UniqueSymbol>>,
        expression: &Spanned<SST>,
        scope: Scope,
        self_symbol: Option<UniqueSymbol>,
    ) -> Result<(), Syntax> {
        let captures = self.capture_nonlocals(&scope);

        self.enter_scope(scope);
        {
            self.self_symbol = self_symbol;
            self.lambda.captures = captures;

            // Match the argument against the pattern, binding parameters
            self.destructure(pattern, true);

            // Analyze nested recursive closures and last-use move sites
            self.setup_scope_recursion(expression);
            self.move_plan = analyze_scope_moves(expression, &self.scope, &[]);

            // Walk the function body in tail position
            self.walk_expr(expression, true)?;
            debug_assert_eq!(self.sym_visit_count, self.move_plan.total_sites);

            // Return the result
            self.lambda.emit(Opcode::Return);
            self.lambda
                .emit_bytes(&mut split_number(self.scope.locals.len()));
        }
        let lambda = self.exit_scope().lambda;

        let is_zero_cap = lambda.captures.is_empty();
        let lambda_index = self.intern_const(Data::Lambda(Arc::new(lambda)));
        if is_zero_cap {
            self.lambda.emit(Opcode::Con);
        } else {
            self.lambda.emit(Opcode::Closure);
        }
        self.lambda.emit_bytes(&mut split_number(lambda_index));

        Ok(())
    }

    /// When a function is called, the top two items are taken off the stack,
    /// The topmost item is expected to be a function. Emits static
    /// `CallSelf` / `TailCallSelf` for direct self-recursion and `TailCall`
    /// for general tail calls.
    fn call(&mut self, fun: &Spanned<SST>, arg: &Spanned<SST>, in_tail: bool) -> Result<(), Syntax> {
        if let SST::Base(Base::Symbol(sym)) = &fun.item {
            if self.self_symbol == Some(*sym) {
                self.walk(arg)?;
                // Preserve exact preorder `Base::Symbol` site index parity with `vaporize.rs`.
                self.sym_visit_count += 1;
                self.lambda.emit_span(&Span::combine(&fun.span, &arg.span));
                if in_tail {
                    self.lambda.emit(Opcode::TailCallSelf);
                    self.lambda
                        .emit_bytes(&mut split_number(self.scope.locals.len()));
                } else {
                    self.lambda.emit(Opcode::CallSelf);
                }
                return Ok(());
            }
        }

        self.walk(arg)?;
        self.walk(fun)?;

        self.lambda.emit_span(&Span::combine(&fun.span, &arg.span));
        if in_tail {
            self.lambda.emit(Opcode::TailCall);
            self.lambda
                .emit_bytes(&mut split_number(self.scope.locals.len()));
        } else {
            self.lambda.emit(Opcode::Call);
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
        if op == BinOp::SmartMatch {
            self.walk(left)?;
            self.walk(right)?;
            self.lambda.emit_span(&span);
            self.lambda.emit(Opcode::Tuple);
            self.lambda.emit_bytes(&mut split_number(2));
            let idx = self.intern_const(Data::Builtin(Builtin::SmartMatch));
            self.lambda.emit(Opcode::Con);
            self.lambda.emit_bytes(&mut split_number(idx));
            if in_tail {
                self.lambda.emit(Opcode::TailCall);
                self.lambda
                    .emit_bytes(&mut split_number(self.scope.locals.len()));
            } else {
                self.lambda.emit(Opcode::Call);
            }
            return Ok(());
        }
        self.walk(left)?;
        self.walk(right)?;
        self.lambda.emit_span(&span);
        let opcode = match op {
            BinOp::Add => Opcode::Add,
            BinOp::Sub => Opcode::Sub,
            BinOp::Mul => Opcode::Mul,
            BinOp::Div => Opcode::Div,
            BinOp::Rem => Opcode::Rem,
            BinOp::Pow => Opcode::Pow,
            BinOp::Equal => Opcode::Equal,
            BinOp::NotEqual => Opcode::NotEqual,
            BinOp::Less => Opcode::Less,
            BinOp::Greater => Opcode::Greater,
            BinOp::LessEqual => Opcode::LessEqual,
            BinOp::GreaterEqual => Opcode::GreaterEqual,
            BinOp::SmartMatch => unreachable!(),
        };
        self.lambda.emit(opcode);
        Ok(())
    }

    fn unary_op(&mut self, op: UnaryOp, expr: &Spanned<SST>) -> Result<(), Syntax> {
        self.walk(expr)?;
        self.lambda.emit_span(&expr.span);
        match op {
            UnaryOp::Neg => self.lambda.emit(Opcode::Neg),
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
        self.walk(cond)?;
        self.lambda.emit_span(&cond.span);
        let jump_to_else = self.lambda.emit_jump(Opcode::JumpIfFalse);

        self.walk_expr(then_branch, in_tail)?;
        let jump_to_end = self.lambda.emit_jump(Opcode::Jump);

        self.lambda.patch_jump(jump_to_else);
        self.walk_expr(else_branch, in_tail)?;
        self.lambda.patch_jump(jump_to_end);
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
fn analyze_scope_cycles(body: &Spanned<SST>, scope: &Scope) -> ScopeRecursion {
    let mut write_counts: HashMap<UniqueSymbol, usize> = HashMap::new();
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
            Base::Record(fields) | Base::NominalRecord(_, fields) => {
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
            Base::Record(fields) | Base::NominalRecord(_, fields) => fields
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
