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

use std::{mem, rc::Rc};

// TODO: hoist and resolve types
use crate::{
    common::{
        lambda::{Captured, Lambda},
        lit::Lit,
        number::split_number,
        opcode::Opcode,
        span::{Span, Spanned},
        Data,
    },
    compiler::syntax::Syntax,
    construct::{
        scope::Scope,
        symbol::UniqueSymbol,
        tree::{
            Base, BinOp, MatchArm, Pattern, ScopedHandle, ScopedLambda, ScopedModule, UnaryOp, SST,
        },
    },
};

/// Compiler is a bytecode generator that walks an SST and produces
/// (unoptimized) Bytecode. There are plans to add a bytecode optimizer in the
/// future. Note that this struct should not be controlled manually,
/// use the `gen` function instead.
pub struct Compiler {
    /// The previous compiler (when compiling nested scopes).
    enclosing: Option<Box<Compiler>>,
    /// The current bytecode emission target.
    lambda: Lambda,
    /// Names of symbols,
    // symbol_table: Vec<String>,
    /// The foreign functional interface used to bind values
    // ffi:       FFI,
    /// The FFI functions that have been bound in this scope.
    // ffi_names: Vec<String>,
    // determined in hoisting
    scope: Scope,
}

impl Compiler {
    pub fn compile(tree: Spanned<SST>, scope: Scope) -> Result<Rc<Lambda>, Syntax> {
        // let ffi = ffi_core();
        let mut compiler = Compiler::base(scope);
        compiler.walk(&tree)?;
        return Ok(Rc::new(compiler.lambda));
    }

    /// Construct a new `Compiler`.
    fn base(scope: Scope) -> Compiler {
        let mut lambda = Lambda::empty();
        lambda.decls = scope.locals.len();
        Compiler {
            enclosing: None,
            lambda,
            // ffi,
            // ffi_names: vec![],
            scope,
        }
    }

    /// Replace the current compiler with a fresh one,
    /// keeping a reference to the old one in `self.enclosing`,
    /// and moving the FFI into the current compiler.
    fn enter_scope(&mut self, scope: Scope) {
        // let ffi = mem::replace(&mut self.ffi, FFI::new());
        let nested = Compiler::base(scope);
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

    /// Walks an SST to generate bytecode.
    /// At this stage, the SST should've been verified, pruned, typechecked,
    /// etc. A malformed SST will cause a panic, as SSTs should be correct
    /// at this stage, and for them to be incorrect is an error in the
    /// compiler itself.
    fn walk(&mut self, sst: &Spanned<SST>) -> Result<(), Syntax> {
        // TODO: move this to a better spot
        self.lambda.decls = self.scope.locals.len();

        // the entire span of the current node
        self.lambda.emit_span(&sst.span);

        // push left, push right, push center
        return match sst.item.clone() {
            SST::Base(Base::Wildcard) => unreachable!("wildcards are rejected during hoisting"),
            SST::Base(Base::Lit(lit)) => Ok(self.lit(lit)),
            SST::Base(Base::Symbol(unique)) => Ok(self.symbol(unique)),
            SST::Base(Base::Block(block)) => self.block(block),
            SST::Base(Base::Label(_, name)) => {
                let index = self
                    .lambda
                    .index_data(Data::Label(name, Box::new(Data::Unit)));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(index));
                Ok(())
            }
            SST::Base(Base::Tuple(tuple)) => self.tuple(tuple),
            SST::Base(Base::List(items)) => self.list(items),
            SST::Base(Base::Record(fields)) => self.record(fields),
            SST::Base(Base::Field(rec, name)) => self.field(*rec, name, &sst.span),
            SST::Base(Base::Assign(pattern, expression)) => self.assign(pattern, *expression),
            SST::ScopedLambda(ScopedLambda { arg, body, scope }) => self.lambda(arg, *body, scope),
            SST::ScopedModule(ScopedModule {
                body,
                scope,
                exports,
            }) => self.module(*body, scope, exports, &sst.span),
            SST::ScopedHandle(handle) => self.handle(handle, &sst.span),
            SST::Base(Base::Call(fun, arg)) => self.call(*fun, *arg),
            SST::Base(Base::BinOp(op, left, right)) => self.binop(op, *left, *right),
            SST::Base(Base::UnaryOp(op, expr)) => self.unary_op(op, *expr),
            SST::Base(Base::If(cond, then_branch, else_branch)) => {
                self.if_expr(*cond, *then_branch, *else_branch)
            }
            SST::Base(Base::Match(scrutinee, arms)) => {
                self.match_expr(*scrutinee, arms, &sst.span)
            }
            SST::Base(Base::Module(_)) => {
                unreachable!("modules are lowered to ScopedModule during hoisting")
            }
            SST::Base(Base::Use(_)) => {
                unreachable!("use imports are lowered to assignments during hoisting")
            }
            SST::Base(Base::Handle { .. }) => {
                unreachable!("handle blocks are lowered to ScopedHandle during hoisting")
            }
            SST::Base(Base::Effect(symbol, name)) => {
                let index = self.lambda.index_data(Data::String(name));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(index));
                self.lambda.emit(Opcode::Effect);
                self.resolve_assign(symbol);
                self.lit(Lit::Unit);
                Ok(())
            }
        };
    }

    // TODO: closures are just lambdas + records
    // refactor as such?

    /// Resovles a symbol lookup, e.g. something like `x`.
    fn symbol(&mut self, unique_symbol: UniqueSymbol) {
        let index = if let Some(i) = self.scope.local_index(unique_symbol) {
            self.lambda.emit(Opcode::Load);
            i
        } else if let Some(i) = self.scope.nonlocal_index(unique_symbol) {
            self.lambda.emit(Opcode::LoadCap);
            i
        } else {
            // unreachable?
            todo!()
        };

        self.lambda.emit_bytes(&mut split_number(index));
    }

    /// Takes a `Data` leaf and and produces some code to load the constant
    fn lit(&mut self, lit: Lit) {
        self.lambda.emit(Opcode::Con);
        let mut split = split_number(self.lambda.index_data(lit.to_data()));
        self.lambda.emit_bytes(&mut split);
    }

    /// A block is a series of expressions where the last is returned.
    /// Each sup-expression is walked, the last value is left on the stack.
    fn block(&mut self, children: Vec<Spanned<SST>>) -> Result<(), Syntax> {
        if children.is_empty() {
            self.lit(Lit::Unit);
            return Ok(());
        }

        for child in children {
            self.walk(&child)?;
            self.lambda.emit(Opcode::Del);
        }

        // remove the last delete instruction
        self.lambda.demit();
        Ok(())
    }

    /// Generates a print expression
    /// Note that currently printing is a baked-in language feature,
    /// but the second the FFI becomes a thing
    /// it'll no longer be one.
    #[allow(dead_code)]
    fn print(&mut self, expression: Spanned<SST>) -> Result<(), Syntax> {
        self.walk(&expression)?;
        self.lambda.emit(Opcode::Print);
        Ok(())
    }

    /// Generates a Label construction
    /// that loads the variant, then wraps some data
    #[allow(dead_code)]
    fn label(&mut self, _name: UniqueSymbol, _expression: Spanned<SST>) -> Result<(), Syntax> {
        todo!()
        // self.walk(&expression)?;
        // self.lit(Lit::Kind(name.0));
        // self.lambda.emit(Opcode::Label);
        // Ok(())
    }

    /// Generates a Tuple construction
    /// that loads all fields in the tuple
    /// then rips them off the stack into a vec.
    fn tuple(&mut self, tuple: Vec<Spanned<SST>>) -> Result<(), Syntax> {
        let length = tuple.len();

        for item in tuple.into_iter() {
            self.walk(&item)?;
        }

        self.lambda.emit(Opcode::Tuple);
        self.lambda.emit_bytes(&mut split_number(length));
        Ok(())
    }

    fn list(&mut self, items: Vec<Spanned<SST>>) -> Result<(), Syntax> {
        let length = items.len();
        for item in items {
            self.walk(&item)?;
        }
        self.lambda.emit(Opcode::List);
        self.lambda.emit_bytes(&mut split_number(length));
        Ok(())
    }

    fn record(&mut self, fields: Vec<(String, Spanned<SST>)>) -> Result<(), Syntax> {
        let count = fields.len();
        for (name, value) in fields {
            let key_index = self.lambda.index_data(Data::String(name));
            self.lambda.emit(Opcode::Con);
            self.lambda.emit_bytes(&mut split_number(key_index));
            self.walk(&value)?;
        }
        self.lambda.emit(Opcode::Record);
        self.lambda.emit_bytes(&mut split_number(count));
        Ok(())
    }

    fn field(&mut self, record: Spanned<SST>, name: String, span: &Span) -> Result<(), Syntax> {
        self.walk(&record)?;
        let key_index = self.lambda.index_data(Data::String(name));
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
        body: Spanned<SST>,
        scope: Scope,
        exports: Vec<(String, UniqueSymbol)>,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut captures = vec![];
        for nonlocal in scope.nonlocals.items().iter() {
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
            self.walk(&body)?;
            // Discard body's final value; module evaluates to its export record.
            self.lambda.emit(Opcode::Del);

            let export_count = exports.len();
            for (name, unique) in exports {
                let key_index = self.lambda.index_data(Data::String(name));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(key_index));
                self.symbol(unique);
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
        let lambda_index = self.lambda.index_data(Data::Lambda(Rc::new(lambda)));
        self.lambda.emit(Opcode::Closure);
        self.lambda.emit_bytes(&mut split_number(lambda_index));
        self.lambda.emit_span(span);
        self.lambda.emit(Opcode::Call);
        Ok(())
    }

    fn capture_nonlocals(&mut self, scope: &Scope) -> Vec<Captured> {
        let mut captures = Vec::with_capacity(scope.nonlocals.len());
        for nonlocal in scope.nonlocals.items().iter() {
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
    fn handle(&mut self, handle: ScopedHandle<Spanned<SST>>, span: &Span) -> Result<(), Syntax> {
        // 1. Compile body thunk: `() -> <body>`
        let body_captures = self.capture_nonlocals(&handle.body_scope);
        self.enter_scope(handle.body_scope);
        {
            self.lambda.captures = body_captures;
            self.lambda.emit(Opcode::Del); // discard unit arg
            self.walk(&handle.body)?;
            self.lambda.emit(Opcode::Return);
            self.lambda
                .emit_bytes(&mut split_number(self.scope.locals.len()));
        }
        let body_lambda = self.exit_scope().lambda;
        let body_idx = self.lambda.index_data(Data::Lambda(Rc::new(body_lambda)));
        self.lambda.emit(Opcode::Closure);
        self.lambda.emit_bytes(&mut split_number(body_idx));

        // 2. Compile dispatch closure: `(raised_eff, payload, resume) -> ...`
        let dispatch_captures = self.capture_nonlocals(&handle.dispatch_scope);
        self.enter_scope(handle.dispatch_scope);
        {
            self.lambda.captures = dispatch_captures;
            let locals_count = self.scope.locals.len();

            // Unpack parameter tuple `(raised_eff, payload, resume)`
            self.lambda.emit(Opcode::UnTuple);
            self.lambda.emit_bytes(&mut split_number(0));
            self.resolve_assign(handle.raised_eff_sym);
            self.lambda.emit(Opcode::UnTuple);
            self.lambda.emit_bytes(&mut split_number(1));
            self.resolve_assign(handle.payload_sym);
            self.lambda.emit(Opcode::UnTuple);
            self.lambda.emit_bytes(&mut split_number(2));
            self.resolve_assign(handle.resume_sym);
            self.lambda.emit(Opcode::Del);

            for arm in handle.arms {
                // Compare raised nominal `EffectId` against the arm's effect value
                self.symbol(handle.raised_eff_sym);
                self.walk(&arm.effect)?;
                self.lambda.emit(Opcode::Equal);
                let eff_mismatch = self.lambda.emit_jump(Opcode::JumpIfFalse);

                // Fallibly match the raised payload against the arm's pattern
                self.symbol(handle.payload_sym);
                let mut pat_fails = Vec::new();
                self.destructure_fallible(arm.pattern, &mut pat_fails);

                // Matched! Evaluate arm body and tail-return directly.
                self.walk(&arm.body)?;
                self.lambda.emit(Opcode::Return);
                self.lambda.emit_bytes(&mut split_number(locals_count));

                self.lambda.patch_jump(eff_mismatch);
                for patch in pat_fails {
                    self.lambda.patch_jump(patch);
                }
            }

            // Fallthrough: no arm matched -> re-raise in enclosing scope and
            // tail-resume the inner continuation with the outer handler's reply.
            self.symbol(handle.payload_sym);
            self.symbol(handle.raised_eff_sym);
            self.lambda.emit_span(span);
            self.lambda.emit(Opcode::Call);
            self.symbol(handle.resume_sym);
            self.lambda.emit_span(span);
            self.lambda.emit(Opcode::Call);
            self.lambda.emit(Opcode::Return);
            self.lambda.emit_bytes(&mut split_number(locals_count));
        }
        let dispatch_lambda = self.exit_scope().lambda;
        let dispatch_idx = self.lambda.index_data(Data::Lambda(Rc::new(dispatch_lambda)));
        self.lambda.emit(Opcode::Closure);
        self.lambda.emit_bytes(&mut split_number(dispatch_idx));

        self.lambda.emit_span(span);
        self.lambda.emit(Opcode::Handler);
        Ok(())
    }

    // TODO: remove FFI!

    // // TODO: make a macro to map KikkoScript's data model to Rust's
    // /// Makes a Rust function callable from KikkoScript,
    // /// by keeping a reference to that function.
    // fn ffi(
    //     &mut self,
    //     name: String,
    //     expression: Spanned<SST>,
    //     span: Span,
    // ) -> Result<(), Syntax> {
    //     self.walk(&expression)?;

    //     let function =
    //         self.ffi.get(&name).map_err(|s| Syntax::error(&s, &span))?;

    //     let index = match self.ffi_names.iter().position(|n| n == &name) {
    //         Some(p) => p,
    //         None => {
    //             // TODO: switch ffi to symbol, just use unique symbol?
    //             // TODO: keeping track of state
    //             // in two different places is a code smell imo
    //             // Reason: don't want to include strings in lambda
    //             // optimal solutions:
    //             // have an earlier step that normalizes AST,
    //             // determines scope of all names/symbols,
    //             // and replaces all names/symbols with indicies
    //             // before codgen.
    //             self.ffi_names.push(name);
    //             todo!("add FFI function")
    //             // self.lambda.add_ffi(function)
    //         },
    //     };

    //     self.lambda.emit_span(&span);
    //     self.lambda.emit(Opcode::FFICall);
    //     self.lambda.emit_bytes(&mut split_number(index));
    //     Ok(())
    // }

    /// Resolves the assignment of a variable
    /// returns true if the variable was declared.
    fn resolve_assign(&mut self, unique_symbol: UniqueSymbol) {
        let index = if let Some(i) = self.scope.local_index(unique_symbol) {
            self.lambda.emit(Opcode::Save);
            i
        } else if let Some(i) = self.scope.nonlocal_index(unique_symbol) {
            self.lambda.emit(Opcode::SaveCap);
            i
        } else {
            // unreachable?
            todo!()
        };

        self.lambda.emit_bytes(&mut split_number(index));
    }

    /// Destructures an irrefutable pattern into a series of unpack and assign
    /// instructions. Consumes the topmost stack value.
    fn destructure(&mut self, pattern: Spanned<Pattern<UniqueSymbol>>, redeclare: bool) {
        self.lambda.emit_span(&pattern.span);

        match pattern.item {
            Pattern::Wildcard => {
                self.lambda.emit(Opcode::Del);
            }
            Pattern::Symbol(unique_symbol) => {
                self.resolve_assign(unique_symbol);
            }
            Pattern::Lit(expected) => {
                self.lit(expected);
                self.lambda.emit(Opcode::UnData);
            }
            Pattern::Label(name, pattern) => {
                let kind_index = self.lambda.index_data(Data::Kind(name));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(kind_index));
                self.lambda.emit(Opcode::UnLabel);
                self.destructure(*pattern, redeclare);
            }
            Pattern::Tuple(tuple) => {
                for (index, sub_pattern) in tuple.into_iter().enumerate() {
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
                self.lambda.emit(Opcode::Copy);
                let fail = self.lambda.emit_try_list_len(head_len, exact);
                let ok = self.lambda.emit_jump(Opcode::Jump);
                self.lambda.patch_jump(fail);
                self.lambda.emit(Opcode::MatchFail);
                self.lambda.patch_jump(ok);
                self.lambda.emit(Opcode::Del);

                for (index, sub_pattern) in head.into_iter().enumerate() {
                    self.lambda.emit(Opcode::UnList);
                    self.lambda.emit_bytes(&mut split_number(index));
                    self.destructure(sub_pattern, redeclare);
                }
                if let Some(rest_pat) = rest {
                    self.lambda.emit(Opcode::UnListSlice);
                    self.lambda.emit_bytes(&mut split_number(head_len));
                    self.destructure(*rest_pat, redeclare);
                }
                self.lambda.emit(Opcode::Del);
            }
            Pattern::Record(fields) => {
                for (name, sub_pattern) in fields {
                    let key_index = self.lambda.index_data(Data::String(name));
                    self.lambda.emit(Opcode::Con);
                    self.lambda.emit_bytes(&mut split_number(key_index));
                    self.lambda.emit(Opcode::UnRecord);
                    self.destructure(sub_pattern, redeclare);
                }
                self.lambda.emit(Opcode::Del);
            }
            Pattern::Chain(_) => todo!("handle pattern chains"),
        }
    }

    /// Destructures a fallible `match`-arm pattern against the top-of-stack
    /// value. On match, consumes the tested value and falls through; on
    /// mismatch, consumes the tested value and appends a jump patch offset to
    /// `fail_jumps` targeting the caller's failure handler.
    fn destructure_fallible(
        &mut self,
        pattern: Spanned<Pattern<UniqueSymbol>>,
        fail_jumps: &mut Vec<usize>,
    ) {
        self.lambda.emit_span(&pattern.span);

        match pattern.item {
            Pattern::Wildcard => {
                self.lambda.emit(Opcode::Del);
            }
            Pattern::Symbol(unique_symbol) => {
                self.resolve_assign(unique_symbol);
            }
            Pattern::Lit(expected) => {
                self.lit(expected);
                fail_jumps.push(self.lambda.emit_jump(Opcode::TryUnData));
            }
            Pattern::Label(name, inner) => {
                let kind_index = self.lambda.index_data(Data::Kind(name));
                self.lambda.emit(Opcode::Con);
                self.lambda.emit_bytes(&mut split_number(kind_index));
                fail_jumps.push(self.lambda.emit_jump(Opcode::TryUnLabel));
                self.destructure_fallible(*inner, fail_jumps);
            }
            Pattern::Tuple(elems) => {
                let len = elems.len();
                fail_jumps.push(self.lambda.emit_try_tuple_len(len));

                let mut inner_fails = Vec::new();
                for (index, sub_pattern) in elems.into_iter().enumerate() {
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
                for (index, sub_pattern) in head.into_iter().enumerate() {
                    self.lambda.emit(Opcode::UnList);
                    self.lambda.emit_bytes(&mut split_number(index));
                    self.destructure_fallible(sub_pattern, &mut inner_fails);
                }
                if let Some(rest_pat) = rest {
                    self.lambda.emit(Opcode::UnListSlice);
                    self.lambda.emit_bytes(&mut split_number(head_len));
                    self.destructure_fallible(*rest_pat, &mut inner_fails);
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
            Pattern::Record(fields) => {
                let mut inner_fails = Vec::new();
                for (name, sub_pattern) in fields {
                    let key_index = self.lambda.index_data(Data::String(name));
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
            Pattern::Chain(_) => todo!("handle pattern chains"),
        }
    }

    fn match_expr(
        &mut self,
        scrutinee: Spanned<SST>,
        arms: Vec<MatchArm<Spanned<SST>, UniqueSymbol>>,
        match_span: &Span,
    ) -> Result<(), Syntax> {
        self.walk(&scrutinee)?;

        let mut end_jumps = Vec::with_capacity(arms.len());

        for arm in arms {
            self.lambda.emit(Opcode::Copy);
            let mut fail_jumps = Vec::new();
            self.destructure_fallible(arm.pattern, &mut fail_jumps);

            // Pattern succeeded: drop the preserved scrutinee and evaluate the arm body.
            self.lambda.emit(Opcode::Del);
            self.walk(&arm.body)?;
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
        pattern: Spanned<Pattern<UniqueSymbol>>,
        expression: Spanned<SST>,
    ) -> Result<(), Syntax> {
        // eval the expression
        self.walk(&expression)?;
        self.destructure(pattern, false);
        self.lit(Lit::Unit);
        Ok(())
    }

    /// Recursively compiles a lambda declaration in a new scope.
    fn lambda(
        &mut self,
        pattern: Spanned<Pattern<UniqueSymbol>>,
        expression: Spanned<SST>,
        scope: Scope,
    ) -> Result<(), Syntax> {
        // build a list of captures at the boundary
        let mut captures = vec![];
        for nonlocal in scope.nonlocals.items().iter() {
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

        // just so the parallel is visually apparent
        self.enter_scope(scope);
        {
            // push locals and captures into lambda
            self.lambda.captures = captures;

            // match the argument against the pattern, binding variables
            self.destructure(pattern, true);

            // enter a new scope and walk the function body
            self.walk(&expression)?;

            // return the result
            self.lambda.emit(Opcode::Return);
            self.lambda
                .emit_bytes(&mut split_number(self.scope.locals.len()));
        }
        let lambda = self.exit_scope().lambda;

        // push the lambda object onto the callee's stack.
        // todo!("insert lambda as data");
        let lambda_index = self.lambda.index_data(Data::Lambda(Rc::new(lambda)));
        self.lambda.emit(Opcode::Closure);
        self.lambda.emit_bytes(&mut split_number(lambda_index));

        Ok(())
    }

    /// When a function is called, the top two items are taken off the stack,
    /// The topmost item is expected to be a function.
    fn call(&mut self, fun: Spanned<SST>, arg: Spanned<SST>) -> Result<(), Syntax> {
        self.walk(&arg)?;
        self.walk(&fun)?;

        self.lambda.emit_span(&Span::combine(&fun.span, &arg.span));
        self.lambda.emit(Opcode::Call);
        Ok(())
    }

    fn binop(
        &mut self,
        op: BinOp,
        left: Spanned<SST>,
        right: Spanned<SST>,
    ) -> Result<(), Syntax> {
        let span = Span::combine(&left.span, &right.span);
        self.walk(&left)?;
        self.walk(&right)?;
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
        };
        self.lambda.emit(opcode);
        Ok(())
    }

    fn unary_op(&mut self, op: UnaryOp, expr: Spanned<SST>) -> Result<(), Syntax> {
        let span = expr.span.clone();
        self.walk(&expr)?;
        self.lambda.emit_span(&span);
        match op {
            UnaryOp::Neg => self.lambda.emit(Opcode::Neg),
        }
        Ok(())
    }

    fn if_expr(
        &mut self,
        cond: Spanned<SST>,
        then_branch: Spanned<SST>,
        else_branch: Spanned<SST>,
    ) -> Result<(), Syntax> {
        let cond_span = cond.span.clone();
        self.walk(&cond)?;
        self.lambda.emit_span(&cond_span);
        let jump_to_else = self.lambda.emit_jump(Opcode::JumpIfFalse);

        self.walk(&then_branch)?;
        let jump_to_end = self.lambda.emit_jump(Opcode::Jump);

        self.lambda.patch_jump(jump_to_else);
        self.walk(&else_branch)?;
        self.lambda.patch_jump(jump_to_end);
        Ok(())
    }
}

// TODO: tests
