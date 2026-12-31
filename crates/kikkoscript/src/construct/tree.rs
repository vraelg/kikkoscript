//! Core syntax trees (`AST`, `CST`, `SST`) and structural [`Pattern`]s.
//!
//! KikkoScript keeps its intermediate representations deliberately uniform by
//! parameterizing [`Base<T, S>`] over both the child tree type `T` and the
//! symbol representation `S`:
//!
//! - **`AST`** (`SharedSymbol`): parsed tree including surface [`Sugar`] forms.
//! - **`CST`** (`SharedSymbol`): desugared tree where forms, pipes, and groups
//!   have been lowered to core lambda-calculus and pattern-matching primitives.
//! - **`SST`** (`UniqueSymbol`): lexically scoped tree where every variable
//!   reference has a unique identifier and each lambda carries its [`Scope`].
//!
//! Patterns mirror expressions: a pattern is first parsed as an [`AST`] and
//! then validated into a [`Pattern`] by [`Pattern::try_from_spanned`].

use crate::{
    common::{
        Builtin,
        Lit,
        Span, Spanned,
    },
    compat::*,
    construct::{
        scope::Scope,
        symbol::{SharedSymbol, UniqueSymbol},
        token::ResIden,
    },
};

/// Tail of a surface effect-row annotation (`can ()`, `can Ask`,
/// `can (Ask, ..e)`, or `can e`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeEffectTail {
    /// Exact closed effect row (`can ()`, `can Ask`, `can (Ask, Write)`).
    Closed,
    /// Open polymorphic effect row with a named row variable (`can (Ask, ..e)`, `can e`).
    OpenVar(SharedSymbol),
}

/// Surface effect-row annotation on a function type (`A -> B / <Ask | e>`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeEffectRow {
    pub tags: Vec<String>,
    pub tail: TypeEffectTail,
}

/// Surface type annotation syntax (`Int`, `[a]`, `{ x: Int, .. }`,
/// `Int -> String`, `() -> Int / {}`, `() -> Int / <Ask | e>`).
///
/// Erased completely at bytecode generation (`Compiler`) for zero runtime cost
/// and verified statically by [`Unifier`](crate::compiler::Unifier).
#[derive(Debug, Clone, PartialEq)]
pub enum TypeExpr {
    Unit,
    Int,
    Float,
    Bool,
    String,
    Wildcard,
    Var(SharedSymbol),
    Tuple(Vec<Spanned<TypeExpr>>),
    List(Box<Spanned<TypeExpr>>),
    Record {
        fields: Vec<(String, Spanned<TypeExpr>)>,
        open: bool,
    },
    Function {
        arg: Box<Spanned<TypeExpr>>,
        ret: Box<Spanned<TypeExpr>>,
        effects: Option<TypeEffectRow>,
    },
    /// Named (built-in or user-declared) type constructor application,
    /// e.g. `Json`, `Tree[Int]`, `Either[Int, String]`.
    Named(String, Vec<Spanned<TypeExpr>>),
    /// Uninhabited bottom type (`Never`).
    Never,
    /// Singleton boolean literal type (`true`, `false`).
    LitBool(bool),
    /// Singleton integer literal type (`0`, `-1`, `42`).
    LitInt(i64),
    /// Singleton string literal type (`"a"`, `"GET"`).
    LitString(String),
    /// Singleton keyword literal type (`:prod`, `:dev`).
    LitKeyword(String),
    /// Set-theoretic negation type (`not "a"`, `not 0`, `not Int`).
    Neg(Box<Spanned<TypeExpr>>),
    /// Explicit set-theoretic union type annotation (`Int | String`).
    Union(Vec<Spanned<TypeExpr>>),
    /// Explicit set-theoretic intersection type annotation (`String & not "a"`,
    /// or combined from adjacent stacked `name :: ...` overload declarations).
    Intersection(Vec<Spanned<TypeExpr>>),
    /// Synthesized Castagna multi-dispatch umbrella (`name :: <&>`) above
    /// pattern-matching function equations. Rejected fail-closed anywhere else.
    InferIntersection,
    /// Qualified trait and/or record-field constraint annotation
    /// (`Describe[a] => a -> String`, `r has { val :: a } => r -> r`,
    /// `(Describe[a], r has { val :: a }) => r -> String`).
    Constrained {
        constraints: Vec<TraitConstraint>,
        has_fields: Vec<HasFieldsConstraint>,
        ty: Box<Spanned<TypeExpr>>,
    },
}

/// A structural record-field constraint (`r has { val :: a }` or `r has {}`)
/// appearing on the LHS of `=>` in a qualified type annotation.
#[derive(Debug, Clone, PartialEq)]
pub struct HasFieldsConstraint {
    pub var: SharedSymbol,
    pub fields: Vec<(String, Spanned<TypeExpr>)>,
    pub span: Span,
}

/// A single static trait constraint (`Describe[a]`, `Render[a] can e`,
/// or multi-parameter `Accepts[pat, val] can e`) appearing in a constrained
/// `impl` header (`where` / `=>`) or qualified type annotation.
#[derive(Debug, Clone, PartialEq)]
pub struct TraitConstraint {
    pub trait_name: String,
    pub type_vars: Vec<SharedSymbol>,
    pub effect: Option<TypeEffectRow>,
    pub span: Span,
}

/// A single constructor arm inside `type Name a ... = | Ctor Payload`.
#[derive(Debug, Clone, PartialEq)]
pub struct VariantDef {
    pub name: String,
    pub payload: Option<Spanned<TypeExpr>>,
    pub span: Span,
}

/// Optional `where` boundary contract attached to a declared `record`.
#[derive(Debug, Clone, PartialEq)]
pub struct RecordContract<T, S> {
    pub predicate: Box<T>,
    pub check_sym: S,
    pub check_field_name: String,
}

/// Body of a `[opaque] type Name a ... = ...` or `[opaque] record Name a ... = { ... }` declaration.
#[derive(Debug, Clone, PartialEq)]
pub enum TypeDeclBody<T, S> {
    /// Closed nominal algebraic data type (`| Ctor1 T | Ctor2`).
    Adt(Vec<VariantDef>),
    /// Type alias (`type Point = { x :: Int, y :: Int }`).
    Alias(Spanned<TypeExpr>),
    /// Nickel-style boundary contract (`type Port = Int where n -> ...` or
    /// `type Zip = String where /^[0-9]**5$/`), statically verified and lowered
    /// at type boundaries to a recoverable `Contract-Failed` condition with
    /// a `use-value` restart.
    Contract {
        base: Spanned<TypeExpr>,
        predicate: Box<T>,
        check_sym: S,
        check_field_name: String,
    },
    /// Declared nominal record (`[opaque] record Server-Cfg [a ...] = { host :: String, port :: Int = 80 } [where ...]`).
    Record {
        fields: Vec<(String, Spanned<TypeExpr>)>,
        defaults: Vec<(String, T)>,
        contract: Option<Box<RecordContract<T, S>>>,
    },
}

/// Surface & IR representation of a named type declaration (`type Tree a = ...`,
/// `opaque type User-Id = | User-Id Int`, or `type Port = Int where ...`).
#[derive(Debug, Clone, PartialEq)]
pub struct TypeDecl<T, S> {
    pub name: String,
    pub params: Vec<SharedSymbol>,
    pub is_opaque: bool,
    pub body: TypeDeclBody<T, S>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Pattern<S> {
    /// Discard pattern `_` — matches any value without binding a local.
    Wildcard,
    /// Variable binding pattern `x`.
    Symbol(S),
    /// Exact literal value pattern (`0`, `"hi"`, `True`, `()`).
    Lit(Lit),
    /// Nominal label pattern (`Banana color`, `Some (a, b)`, or bare `None`
    /// which desugars to `Label("None", Lit(Unit))`).
    Label(String, Box<Spanned<Self>>),
    /// Fixed-length tuple destructuring pattern `(a, b)`.
    Tuple(Vec<Spanned<Self>>),
    /// List destructuring pattern (`[]`, `[a, b]`, `[head, ..tail]`).
    List {
        head: Vec<Spanned<Self>>,
        rest: Option<Box<Spanned<Self>>>,
    },
    /// Record destructuring pattern (`Server-Cfg { host = h, port }`,
    /// `Server-Cfg { host, .. }`, or internal unnamed module-import
    /// destructuring `{ a, b }`).
    Record {
        name: Option<String>,
        fields: Vec<(String, Spanned<Self>)>,
        /// `true` when `, ..` was explicitly written to ignore omitted fields.
        open: bool,
    },
    /// Optional inline type annotation on a pattern (`x :: Int`, `(a :: Int, b :: Int)`).
    Typed(Box<Spanned<Self>>, Box<Spanned<TypeExpr>>),
    /// Whole-pattern alias binding (`Cfg { host, port, .. } as cfg`, `[h, ..t] as xs`).
    As(Spanned<S>, Box<Spanned<Self>>),
    /// Disjunctive or-pattern (`1 | 2 | 3`, `Ok x | Err x`) in refutable positions.
    Or(Vec<Spanned<Self>>),
}

/// Owned decomposition of [`Pattern`] mirroring its variants so callers can
/// move fields out by value while [`Pattern`] implements iterative [`Drop`].
#[derive(Debug)]
pub enum PatternParts<S> {
    Wildcard,
    Symbol(S),
    Lit(Lit),
    Label(String, Box<Spanned<Pattern<S>>>),
    Tuple(Vec<Spanned<Pattern<S>>>),
    List {
        head: Vec<Spanned<Pattern<S>>>,
        rest: Option<Box<Spanned<Pattern<S>>>>,
    },
    Record {
        name: Option<String>,
        fields: Vec<(String, Spanned<Pattern<S>>)>,
        open: bool,
    },
    Typed(Box<Spanned<Pattern<S>>>, Box<Spanned<TypeExpr>>),
    As(Spanned<S>, Box<Spanned<Pattern<S>>>),
    Or(Vec<Spanned<Pattern<S>>>),
}

impl<S: Copy> Pattern<S> {
    #[inline]
    pub fn into_parts(mut self) -> PatternParts<S> {
        match &mut self {
            Pattern::Wildcard => PatternParts::Wildcard,
            Pattern::Symbol(s) => PatternParts::Symbol(*s),
            Pattern::Lit(l) => PatternParts::Lit(core::mem::replace(l, Lit::Unit)),
            Pattern::Label(n, inner) => {
                let span = inner.span.clone();
                PatternParts::Label(
                    core::mem::take(n),
                    core::mem::replace(inner, Box::new(Spanned::new(Pattern::Wildcard, span))),
                )
            }
            Pattern::Tuple(xs) => PatternParts::Tuple(core::mem::take(xs)),
            Pattern::List { head, rest } => PatternParts::List {
                head: core::mem::take(head),
                rest: rest.take(),
            },
            Pattern::Record { name, fields, open } => PatternParts::Record {
                name: name.take(),
                fields: core::mem::take(fields),
                open: *open,
            },
            Pattern::Typed(p, ty) => {
                let pspan = p.span.clone();
                let tspan = ty.span.clone();
                PatternParts::Typed(
                    core::mem::replace(p, Box::new(Spanned::new(Pattern::Wildcard, pspan))),
                    core::mem::replace(ty, Box::new(Spanned::new(TypeExpr::Wildcard, tspan))),
                )
            }
            Pattern::As(a, p) => {
                let pspan = p.span.clone();
                PatternParts::As(
                    Spanned::new(a.item, a.span.clone()),
                    core::mem::replace(p, Box::new(Spanned::new(Pattern::Wildcard, pspan))),
                )
            }
            Pattern::Or(alts) => PatternParts::Or(core::mem::take(alts)),
        }
    }
}

impl<S> Pattern<S> {
    /// Checks whether `self` contains any [`Pattern::Or`] node, scanning up to
    /// depth 16 without heap allocation before falling back to an explicit stack.
    pub fn contains_or(&self) -> bool {
        fn check_shallow<S>(pat: &Pattern<S>, depth: usize) -> Option<bool> {
            match pat {
                Pattern::Or(_) => Some(true),
                Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => Some(false),
                _ if depth == 0 => None,
                Pattern::Label(_, inner) | Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                    check_shallow(&inner.item, depth - 1)
                }
                Pattern::Tuple(xs) => {
                    for x in xs {
                        if check_shallow(&x.item, depth - 1)? {
                            return Some(true);
                        }
                    }
                    Some(false)
                }
                Pattern::List { head, rest } => {
                    for x in head {
                        if check_shallow(&x.item, depth - 1)? {
                            return Some(true);
                        }
                    }
                    if let Some(r) = rest {
                        if check_shallow(&r.item, depth - 1)? {
                            return Some(true);
                        }
                    }
                    Some(false)
                }
                Pattern::Record { fields, .. } => {
                    for (_, p) in fields {
                        if check_shallow(&p.item, depth - 1)? {
                            return Some(true);
                        }
                    }
                    Some(false)
                }
            }
        }
        if let Some(found) = check_shallow(self, 16) {
            return found;
        }
        let mut stack: Vec<&Pattern<S>> = vec![self];
        while let Some(cur) = stack.pop() {
            match cur {
                Pattern::Or(_) => return true,
                Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => {}
                Pattern::Label(_, inner) | Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                    stack.push(&inner.item);
                }
                Pattern::Tuple(xs) => {
                    for x in xs {
                        stack.push(&x.item);
                    }
                }
                Pattern::List { head, rest } => {
                    for x in head {
                        stack.push(&x.item);
                    }
                    if let Some(r) = rest {
                        stack.push(&r.item);
                    }
                }
                Pattern::Record { fields, .. } => {
                    for (_, p) in fields {
                        stack.push(&p.item);
                    }
                }
            }
        }
        false
    }

    #[inline]
    fn is_drop_leaf(&self) -> bool {
        matches!(self, Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_))
    }

    fn drain_children(&mut self, stack: &mut Vec<Pattern<S>>) {
        match self {
            Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => {}
            Pattern::Label(_, inner) | Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                let child = core::mem::replace(&mut inner.item, Pattern::Wildcard);
                if !child.is_drop_leaf() {
                    stack.push(child);
                }
            }
            Pattern::Tuple(xs) | Pattern::Or(xs) => {
                for x in core::mem::take(xs) {
                    if !x.item.is_drop_leaf() {
                        stack.push(x.item);
                    }
                }
            }
            Pattern::List { head, rest } => {
                for x in core::mem::take(head) {
                    if !x.item.is_drop_leaf() {
                        stack.push(x.item);
                    }
                }
                if let Some(r) = rest.take() {
                    if !r.item.is_drop_leaf() {
                        stack.push(r.item);
                    }
                }
            }
            Pattern::Record { fields, .. } => {
                for (_, p) in core::mem::take(fields) {
                    if !p.item.is_drop_leaf() {
                        stack.push(p.item);
                    }
                }
            }
        }
    }
}

impl<S> Drop for Pattern<S> {
    fn drop(&mut self) {
        if self.is_drop_leaf() {
            return;
        }
        let mut stack: Vec<Pattern<S>> = Vec::new();
        self.drain_children(&mut stack);
        while let Some(mut cur) = stack.pop() {
            if !cur.is_drop_leaf() {
                cur.drain_children(&mut stack);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm<T, S> {
    pub pattern: Spanned<Pattern<S>>,
    /// Optional boolean guard expression (`| pat if cond -> body`).
    pub guard: Option<T>,
    pub body: T,
}

/// Which kind of signal a `handle` / `handler` arm intercepts.
#[derive(Debug, Clone, PartialEq)]
pub enum HandleArmKind<T> {
    /// Generative algebraic effect arm (`| Ask-Config 'host' [if guard] -> body`).
    Effect(T),
    /// Condition arm (`| raise Invalid-Port { raw } [if guard] -> body` or `| raise _ -> body`).
    Raise,
    /// Advisory warning arm (`| warn Deprecated msg [if guard] -> body` or `| warn _ -> body`).
    Warn,
}

/// A single arm inside `handle <expr> with [k] { | <arm> -> <body> }` or `handler [k] { ... }`.
#[derive(Debug, Clone, PartialEq)]
pub struct HandleArm<T, S> {
    pub kind: HandleArmKind<T>,
    pub pattern: Spanned<Pattern<S>>,
    /// Optional boolean guard (`| ... if cond -> body`) with explicit `k` in scope.
    pub guard: Option<T>,
    pub body: T,
}

/// A single recovery arm inside `restart <expr> with { | <Title-Kebab> [<pattern>] -> <body> }`.
#[derive(Debug, Clone, PartialEq)]
pub struct RestartArm<T, S> {
    pub name: String,
    pub pattern: Spanned<Pattern<S>>,
    pub body: T,
}

/// A single method signature inside `trait Name a = { method: Type, ... }`.
#[derive(Debug, Clone, PartialEq)]
pub struct TraitMethodSig<S> {
    pub name: String,
    pub sym: Spanned<S>,
    pub ty: Spanned<TypeExpr>,
}

/// A static single- or multi-parameter trait declaration
/// (`trait Describe[a] = do ... end`, `trait Render[a] can e = do ... end`,
/// or `trait Accepts[pat, val] can e = do ... end`).
#[derive(Debug, Clone, PartialEq)]
pub struct TraitDecl<S> {
    pub name: String,
    pub sym: Spanned<S>,
    pub params: Vec<(SharedSymbol, String)>,
    pub effect_param: Option<(SharedSymbol, String)>,
    pub methods: Vec<TraitMethodSig<S>>,
}

/// A static trait implementation (`impl Trait for Target [can Eff] [where Constraints] do ... end`),
/// elaborated at compile time into a pure lexical record-of-functions dictionary.
#[derive(Debug, Clone, PartialEq)]
pub struct ImplDecl<T, S> {
    pub constraints: Vec<TraitConstraint>,
    pub trait_name: String,
    pub trait_span: Span,
    pub target: Spanned<TypeExpr>,
    /// `true` when the `impl` target was written with bracketed multi-parameter
    /// syntax (`impl Into for [List[a], Set[a]]`), `false` for a single target
    /// type (`impl To-String for (a, b)`).
    pub target_is_multi: bool,
    pub effect: Option<TypeEffectRow>,
    /// Hidden lexical symbol holding this impl's compiled dictionary record (or
    /// dictionary constructor closure when `constraints` is non-empty).
    pub dict_sym: S,
    /// Export field name (`__impl_<Trait>_<n>`) for module record lookup.
    pub dict_field_name: String,
    pub methods: Vec<(String, Span, T)>,
}

/// What bindings a `use` import brings into the current lexical scope.
#[derive(Debug, Clone, PartialEq)]
pub enum UseItems<S> {
    /// `use path` or `use path as alias` — bind the target module directly.
    Whole(Spanned<S>),
    /// `use path.{..}` — import every exported binding of a statically known module.
    Wildcard,
    /// `use path.{a, b as alias}` or `use path.a` — import specific fields
    /// `(source_field_name, local_binding_symbol)`.
    Named(Vec<(String, Spanned<S>)>),
}

/// A module/record import declaration such as `use db`, `use db as database`,
/// `use math.{pi, square as sq}`, `use math.square`, `use math.{..}`, or
/// `@pub use db.{ fetch-user, User }`.
#[derive(Debug, Clone, PartialEq)]
pub struct UseImport<S> {
    pub is_pub: bool,
    pub root_name: String,
    pub root: Spanned<S>,
    pub path: Vec<Spanned<String>>,
    pub items: UseItems<S>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Concat,
    SeqConcat,
    Mul,
    Div,
    Mod,
    Rem,
    Pow,
    Equal,
    NotEqual,
    Less,
    Greater,
    LessEqual,
    GreaterEqual,
    SmartMatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Pos,
}

/// Default export visibility for a `mod` block or file module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ModuleVisibility {
    /// Inline `module do ... end`: private by default (requiring `@pub { ... }` or
    /// `@pub use ...`), while preserving eager outer-lexical capture for
    /// value-level functors.
    InlinePrivate,
    /// Compiler-internal open unit (`prelude.kk` snapshot compilation): exports
    /// all top-level bindings unless `@pub` is specified.
    InternalOpen,
    /// Local file module (`src/` sibling or `lib`): bindings are private unless
    /// explicitly exported via `@pub`, while enclosing sibling `#mod` bindings
    /// remain visible.
    PrivateByDefault,
    /// Isolated external dependency file module (`[dependencies]` / `[dev-dependencies]`):
    /// bindings are private unless explicitly exported via `@pub`, and enclosing
    /// sibling `#mod` bindings from outer scopes are hidden.
    PrivateIsolated,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Base<T, S> {
    Wildcard,
    Symbol(S),
    /// Capitalized nominal tag carrying both its interned symbol (so `Hoister`
    /// can resolve `effect Write` or shadowed local bindings) and its tag name
    /// (when used unbound as a structural `Data::Label`).
    Label(S, String),
    Lit(Lit),
    Tuple(Vec<T>),
    List(Vec<T>),
    Record(Vec<(String, T)>),
    /// Declared nominal record construction (`Server-Cfg { host = "a", port = 80 }`).
    NominalRecord(String, Vec<(String, T)>),
    /// Declared nominal record construction with explicit default fill (`Server-Cfg { host = "a", .. }` or `Write-Opts { .. }`).
    NominalRecordDefaults(String, Vec<(String, T)>),
    /// Functional record update (`{ ..base, k1 = v1, ... }`, copy-on-write,
    /// vaporized in-place when `base` is at its static last use).
    RecordUpdate(Box<T>, Vec<(String, T)>),
    /// Declared nominal record update (`Server-Cfg { ..base, port = 443 }`).
    NominalRecordUpdate(String, Box<T>, Vec<(String, T)>),
    Field(Box<T>, String),
    /// `module do ... end` (`InlinePrivate`) or a compiled file module
    /// (`PrivateByDefault`, exporting only items declared via `@pub`).
    Module(Box<T>, ModuleVisibility),
    Use(Box<UseImport<S>>),
    /// Explicit module export directive: `@pub { Name, local as exported, ... }`.
    #[allow(clippy::box_collection)] // Keeps `SST` compact (<= 64 bytes).
    Pub(Box<Vec<(Spanned<String>, Spanned<String>)>>),
    /// Lowered compile-time type/record/opaque/contract import emitted by `Hoister`
    /// for `use m.{ User, Conn-Token as Token }` so `Unifier` brings exported types
    /// into scope with zero runtime cost.
    TypeUse(Box<(T, Vec<(String, String)>)>),

    Block(Vec<T>),
    Call(Box<T>, Box<T>), // fun, arg
    /// Immutable lexical binding (`pattern = expr`), always creating a fresh
    /// local binding in the current scope.
    Assign(Box<Spanned<Pattern<S>>>, Box<T>),
    /// Explicitly mutable lexical binding (`mut pattern = expr`).
    DeclareMut(Box<Spanned<Pattern<S>>>, Box<T>),
    /// Explicit mutation (`pattern := expr`) of an existing `mut` binding.
    MutAssign(Box<Spanned<Pattern<S>>>, Box<T>),
    BinOp(BinOp, Box<T>, Box<T>),
    UnaryOp(UnaryOp, Box<T>),
    If(Box<T>, Box<T>, Box<T>), // cond, then, else
    Match(Box<T>, Vec<MatchArm<T, S>>),
    Effect(S, String),
    /// Structural effect group / alias (`effect Net-IO = (Tcp-Open, Tcp-Write)`),
    /// expanded statically at type resolution time with zero runtime cost.
    EffectAlias(String, Box<TypeEffectRow>),
    /// First-class built-in pure VM primitive (e.g. `map-assoc`, `set-union`).
    Builtin(Builtin),
    /// Named algebraic data type, type alias, opaque type, or boundary contract declaration.
    TypeDecl(Box<TypeDecl<T, S>>),
    /// Static single-parameter trait declaration (`trait Describe a = { ... }`).
    Trait(Box<TraitDecl<S>>),
    /// Static trait implementation (`impl [C =>] Trait Target = { method = fn, ... }`),
    /// elaborated into a pure lexical record-of-functions dictionary at compile time.
    Impl(Box<ImplDecl<T, S>>),
    /// Optional inline type ascription (`expr: Type`), verified by `Unifier`
    /// and erased cleanly during bytecode generation.
    TypeAscribe(Box<T>, Box<Spanned<TypeExpr>>),
    /// `raise <expr>` — signal a serious/fatal condition.
    Raise(Box<T>),
    /// `warn <expr>` — signal a non-fatal advisory warning.
    Warn(Box<T>),
    /// `defer <expr>` — register a lexically scoped cleanup expression that
    /// runs LIFO on normal exit, runtime error, or aborted continuation /
    /// restart drop.
    Defer(Box<T>),
    /// `restart <body> with { | <Title-Kebab> [<pat>] -> <recovery> }` — install
    /// named nominal recovery protocols on the live stack.
    Restart {
        body: Box<T>,
        arms: Vec<RestartArm<T, S>>,
    },
    /// `handle <body> with [k] { | <arm> [if <guard>] -> <arm_body> }` — install
    /// a scoped effect/condition handler with optional explicit capability record `k`.
    Handle {
        body: Box<T>,
        arms: Vec<HandleArm<T, S>>,
        cap_binding: Option<Box<Spanned<S>>>,
    },
}

impl<T, S> Base<T, S> {
    pub fn call(fun: T, arg: T) -> Self {
        Base::Call(Box::new(fun), Box::new(arg))
    }

    pub fn assign(pat: Spanned<Pattern<S>>, expr: T) -> Self {
        Base::Assign(Box::new(pat), Box::new(expr))
    }

    pub fn declare_mut(pat: Spanned<Pattern<S>>, expr: T) -> Self {
        Base::DeclareMut(Box::new(pat), Box::new(expr))
    }

    pub fn mut_assign(pat: Spanned<Pattern<S>>, expr: T) -> Self {
        Base::MutAssign(Box::new(pat), Box::new(expr))
    }

    pub fn binop(op: BinOp, left: T, right: T) -> Self {
        Base::BinOp(op, Box::new(left), Box::new(right))
    }

    pub fn unary_op(op: UnaryOp, expr: T) -> Self {
        Base::UnaryOp(op, Box::new(expr))
    }

    pub fn if_expr(cond: T, then_branch: T, else_branch: T) -> Self {
        Base::If(Box::new(cond), Box::new(then_branch), Box::new(else_branch))
    }

    pub fn match_expr(scrutinee: T, arms: Vec<MatchArm<T, S>>) -> Self {
        Base::Match(Box::new(scrutinee), arms)
    }

    pub fn module(module: T) -> Self {
        Base::Module(Box::new(module), ModuleVisibility::InlinePrivate)
    }

    pub fn file_module(module: T) -> Self {
        Base::Module(Box::new(module), ModuleVisibility::PrivateByDefault)
    }

    pub fn isolated_file_module(module: T) -> Self {
        Base::Module(Box::new(module), ModuleVisibility::PrivateIsolated)
    }

    pub fn field(record: T, name: String) -> Self {
        Base::Field(Box::new(record), name)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Sugar<T> {
    Group(Box<T>),
    Form(Vec<T>),
    Keyword(ResIden),
    Spread(Option<Box<T>>), // `..rest` or unnamed `..` inside list patterns/literals
    As(Box<T>, Box<T>),    // `pattern as name` whole-pattern alias
    OpenRecord(Vec<(String, T)>), // `{ x :: Int, .. }`
    NominalOpenRecord(String, Vec<(String, T)>), // `Cfg { host, .. }`
    Arrow(Box<T>, Box<T>), // `A -> B` in type position when LHS is not a value pattern
    TypeUnion(Vec<T>), // `A | B | ...` in type annotation position
    PatternOr(Vec<T>), // `P1 | P2 | ...` in refutable pattern position
    TypeIntersection(Vec<T>), // `A & B & ...` in type annotation position
    TypeNot(Box<T>), // `not A` in type annotation position
    TypeApp(String, Vec<T>), // `Option[a]`, `Result[a, e]`, `List[a]` in type position
    TypeConstrained(Box<T>, Box<T>), // `Trait[a] => Ty` or `r has { f :: T } => Ty` in type annotation position
    TypeHasFields(Box<T>, Box<T>), // `r has { f :: T }` in type constraint position
    EffectRow(TypeEffectRow),  // `can ()`, `can Ask`, `can (Ask, ..e)` in type position
    Is(Box<T>, Box<T>),    // expr, type
    Comp(Box<T>, Box<T>),  // arg, function
}

impl<T> Sugar<T> {
    pub fn is(expr: T, ty: T) -> Self {
        Sugar::Is(Box::new(expr), Box::new(ty))
    }

    pub fn comp(arg: T, fun: T) -> Self {
        Sugar::Comp(Box::new(arg), Box::new(fun))
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Lambda<T> {
    pub arg: Spanned<Pattern<SharedSymbol>>,
    pub body: Box<T>,
}

impl<T> Lambda<T> {
    pub fn new(arg: Spanned<Pattern<SharedSymbol>>, body: T) -> Self {
        Lambda {
            arg,
            body: Box::new(body),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
#[allow(clippy::upper_case_acronyms)]
pub enum AST {
    Base(Base<Spanned<AST>, SharedSymbol>),
    Sugar(Sugar<Spanned<AST>>),
    Lambda(Lambda<Spanned<AST>>),
}

/// Owned decomposed view of [`AST`] returned by [`AST::into_parts`], enabling
/// by-value destructuring alongside an iterative `Drop` implementation on [`AST`].
pub enum AstParts {
    Base(Base<Spanned<AST>, SharedSymbol>),
    Sugar(Sugar<Spanned<AST>>),
    Lambda(Lambda<Spanned<AST>>),
}

impl AST {
    /// Moves the inner variant out of an owned [`AST`], replacing `self` with a
    /// zero-allocation leaf so dropping `self` performs O(1) work.
    #[inline]
    pub fn into_parts(mut self) -> AstParts {
        match &mut self {
            AST::Base(b) => AstParts::Base(core::mem::replace(b, Base::Wildcard)),
            AST::Sugar(s) => AstParts::Sugar(core::mem::replace(s, Sugar::Spread(None))),
            AST::Lambda(l) => {
                let empty_span = l.arg.span.clone();
                let dummy = Lambda::new(
                    Spanned::new(Pattern::Wildcard, empty_span.clone()),
                    Spanned::new(AST::Base(Base::Wildcard), empty_span),
                );
                AstParts::Lambda(core::mem::replace(l, dummy))
            }
        }
    }

    /// Unwraps nested `Sugar::Group` wrappers iteratively.
    #[inline]
    pub fn peel_groups(mut ast: Spanned<AST>) -> Spanned<AST> {
        loop {
            if matches!(ast.item, AST::Sugar(Sugar::Group(_))) {
                match ast.item.into_parts() {
                    AstParts::Sugar(Sugar::Group(inner)) => ast = *inner,
                    _ => unreachable!(),
                }
            } else {
                return ast;
            }
        }
    }

    /// Unwraps a top-level `Base::Block` into its statement list or wraps a
    /// non-block expression as a single-element vector.
    #[inline]
    pub fn into_block_stmts(ast: Spanned<AST>) -> Vec<Spanned<AST>> {
        if matches!(ast.item, AST::Base(Base::Block(_))) {
            match ast.item.into_parts() {
                AstParts::Base(Base::Block(stmts)) => stmts,
                _ => unreachable!(),
            }
        } else {
            vec![ast]
        }
    }

    #[inline]
    fn is_drop_leaf(&self) -> bool {
        matches!(
            self,
            AST::Base(
                Base::Wildcard
                    | Base::Symbol(_)
                    | Base::Label(_, _)
                    | Base::Lit(_)
                    | Base::Use(_)
                    | Base::Pub(_)
                    | Base::Effect(_, _)
                    | Base::EffectAlias(_, _)
                    | Base::Builtin(_)
                    | Base::Trait(_)
            ) | AST::Sugar(
                Sugar::Keyword(_)
                    | Sugar::Spread(None)
                    | Sugar::EffectRow(_)
            )
        )
    }

    fn drain_children(&mut self, stack: &mut Vec<AST>) {
        match self {
            AST::Base(b) => drain_base_children(b, stack),
            AST::Sugar(s) => match core::mem::replace(s, Sugar::Spread(None)) {
                Sugar::Keyword(_)
                | Sugar::Spread(None)
                | Sugar::EffectRow(_) => {}
                Sugar::Group(e) | Sugar::TypeNot(e) | Sugar::Spread(Some(e)) => {
                    stack.push(e.item);
                }
                Sugar::Form(xs)
                | Sugar::TypeUnion(xs)
                | Sugar::PatternOr(xs)
                | Sugar::TypeIntersection(xs)
                | Sugar::TypeApp(_, xs) => {
                    for x in xs {
                        stack.push(x.item);
                    }
                }
                Sugar::OpenRecord(fs) | Sugar::NominalOpenRecord(_, fs) => {
                    for (_, v) in fs {
                        stack.push(v.item);
                    }
                }
                Sugar::As(a, b)
                | Sugar::Arrow(a, b)
                | Sugar::TypeConstrained(a, b)
                | Sugar::TypeHasFields(a, b)
                | Sugar::Is(a, b)
                | Sugar::Comp(a, b) => {
                    stack.push(a.item);
                    stack.push(b.item);
                }
            },
            AST::Lambda(l) => {
                let body = core::mem::replace(&mut l.body.item, AST::Base(Base::Wildcard));
                if !body.is_drop_leaf() {
                    stack.push(body);
                }
            }
        }
    }
}

fn drain_base_children<T, S>(base: &mut Base<Spanned<T>, S>, stack: &mut Vec<T>) {
    match core::mem::replace(base, Base::Wildcard) {
        Base::Wildcard
        | Base::Symbol(_)
        | Base::Label(_, _)
        | Base::Lit(_)
        | Base::Use(_)
        | Base::Pub(_)
        | Base::Effect(_, _)
        | Base::EffectAlias(_, _)
        | Base::Builtin(_)
        | Base::Trait(_) => {}
        Base::Tuple(xs) | Base::List(xs) | Base::Block(xs) => {
            for x in xs {
                stack.push(x.item);
            }
        }
        Base::Record(fs) | Base::NominalRecord(_, fs) | Base::NominalRecordDefaults(_, fs) => {
            for (_, v) in fs {
                stack.push(v.item);
            }
        }
        Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
            stack.push(b.item);
            for (_, v) in fs {
                stack.push(v.item);
            }
        }
        Base::Field(e, _)
        | Base::Module(e, _)
        | Base::Assign(_, e)
        | Base::DeclareMut(_, e)
        | Base::MutAssign(_, e)
        | Base::UnaryOp(_, e)
        | Base::TypeAscribe(e, _)
        | Base::Raise(e)
        | Base::Warn(e)
        | Base::Defer(e) => {
            stack.push(e.item);
        }
        Base::TypeUse(pair) => {
            stack.push(pair.0.item);
        }
        Base::Call(a, b) | Base::BinOp(_, a, b) => {
            stack.push(a.item);
            stack.push(b.item);
        }
        Base::If(c, t, e) => {
            stack.push(c.item);
            stack.push(t.item);
            stack.push(e.item);
        }
        Base::Match(scrut, arms) => {
            stack.push(scrut.item);
            for arm in arms {
                if let Some(g) = arm.guard {
                    stack.push(g.item);
                }
                stack.push(arm.body.item);
            }
        }
        Base::TypeDecl(td) => match td.body {
            TypeDeclBody::Contract { predicate, .. } => {
                stack.push(predicate.item);
            }
            TypeDeclBody::Record {
                defaults,
                contract,
                ..
            } => {
                for (_, d) in defaults {
                    stack.push(d.item);
                }
                if let Some(c) = contract {
                    stack.push(c.predicate.item);
                }
            }
            _ => {}
        },
        Base::Impl(imp) => {
            for (_, _, m) in imp.methods {
                stack.push(m.item);
            }
        }
        Base::Restart { body, arms } => {
            stack.push(body.item);
            for arm in arms {
                stack.push(arm.body.item);
            }
        }
        Base::Handle { body, arms, .. } => {
            stack.push(body.item);
            for arm in arms {
                if let HandleArmKind::Effect(e) = arm.kind {
                    stack.push(e.item);
                }
                if let Some(g) = arm.guard {
                    stack.push(g.item);
                }
                stack.push(arm.body.item);
            }
        }
    }
}

impl Drop for AST {
    fn drop(&mut self) {
        if self.is_drop_leaf() {
            return;
        }
        let mut stack: Vec<AST> = Vec::new();
        self.drain_children(&mut stack);
        while let Some(mut cur) = stack.pop() {
            if !cur.is_drop_leaf() {
                cur.drain_children(&mut stack);
            }
        }
    }
}

const MAX_PATTERN_DEPTH: usize = 64;

impl Pattern<SharedSymbol> {
    /// Converts a spanned [`AST`] expression into a spanned [`Pattern`],
    /// using `resolve_name` to support shorthand record-pattern punning
    /// (`{ target, amount }` -> `{ target: target, amount: amount }`).
    ///
    /// Patterns mirror the expressions that construct values:
    /// - `_` becomes [`Pattern::Wildcard`].
    /// - Bare labels like `None` match unit-tagged labels (`Label("None", Lit(Unit))`).
    /// - Applied labels like `Banana color` or `Some (a, b)` destructure
    ///   `Data::Label(name, inner)` and recursively match `inner`.
    /// - Negative numeric literals like `-1` or `-2.5` fold directly into
    ///   [`Pattern::Lit`] so they can appear in `match` arms.
    pub fn try_from_spanned_with<'a>(
        ast: Spanned<AST>,
        resolve_name: &dyn Fn(SharedSymbol) -> Option<&'a str>,
    ) -> Result<Spanned<Pattern<SharedSymbol>>, (String, Span)> {
        Pattern::try_from_spanned_depth(ast, resolve_name, 0)
    }

    fn try_from_spanned_depth<'a>(
        ast: Spanned<AST>,
        resolve_name: &dyn Fn(SharedSymbol) -> Option<&'a str>,
        depth: usize,
    ) -> Result<Spanned<Pattern<SharedSymbol>>, (String, Span)> {
        if depth >= MAX_PATTERN_DEPTH {
            return Err((
                format!(
                    "Maximum pattern nesting depth ({}) exceeded",
                    MAX_PATTERN_DEPTH
                ),
                ast.span,
            ));
        }
        let mut ast = AST::peel_groups(ast);
        // Iteratively peel `List([single])` / `Sugar::Form([Label, ...])` without
        // native stack recursion or O(N^2) tail re-wrapping.
        let mut list_prefix_spans: Vec<Span> = Vec::new();
        while matches!(&ast.item, AST::Base(Base::List(xs)) if xs.len() == 1 && !matches!(xs[0].item, AST::Sugar(Sugar::Spread(_))))
        {
            if depth + list_prefix_spans.len() + 1 >= MAX_PATTERN_DEPTH {
                return Err((
                    format!(
                        "Maximum pattern nesting depth ({}) exceeded",
                        MAX_PATTERN_DEPTH
                    ),
                    ast.span,
                ));
            }
            let sp = ast.span;
            let single = match ast.item.into_parts() {
                AstParts::Base(Base::List(mut xs)) => xs.pop().unwrap(),
                _ => unreachable!(),
            };
            list_prefix_spans.push(sp);
            ast = AST::peel_groups(single);
        }
        let eff_depth = depth + list_prefix_spans.len();
        let Spanned { item, span } = ast;
        let pattern = match item.into_parts() {
            AstParts::Base(Base::Wildcard) => Pattern::Wildcard,
            AstParts::Base(Base::Symbol(s)) => Pattern::Symbol(s),
            AstParts::Base(Base::Lit(d)) => Pattern::Lit(d),
            AstParts::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => match inner.item.into_parts() {
                AstParts::Base(Base::Lit(Lit::Integer(n))) => {
                    let neg = n
                        .checked_neg()
                        .ok_or_else(|| ("Integer literal overflow in pattern".into(), span.clone()))?;
                    Pattern::Lit(Lit::Integer(neg))
                }
                AstParts::Base(Base::Lit(Lit::Float(f))) => Pattern::Lit(Lit::Float(-f)),
                AstParts::Base(Base::Lit(Lit::Rat(r))) => {
                    let neg = r
                        .checked_neg()
                        .ok_or_else(|| ("Rational literal overflow in pattern".into(), span.clone()))?;
                    Pattern::Lit(Lit::rat(neg))
                }
                AstParts::Base(Base::Lit(Lit::Decimal(pair))) => {
                    let (r, f) = *pair;
                    let neg = r
                        .checked_neg()
                        .ok_or_else(|| ("Decimal literal overflow in pattern".into(), span.clone()))?;
                    Pattern::Lit(Lit::decimal(neg, -f))
                }
                _ => {
                    return Err((
                        "Only numeric literals can be negated inside a pattern".into(),
                        span,
                    ))
                }
            },
            AstParts::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => match inner.item.into_parts() {
                AstParts::Base(Base::Lit(
                    lit @ (Lit::Integer(_) | Lit::Float(_) | Lit::Rat(_) | Lit::Decimal(_)),
                )) => Pattern::Lit(lit),
                _ => {
                    return Err((
                        "Unary `+` inside a pattern is only valid on numeric literals".into(),
                        span,
                    ))
                }
            },
            AstParts::Base(Base::Label(_, name)) => Pattern::Label(
                name,
                Box::new(Spanned::new(Pattern::Lit(Lit::Unit), span.clone())),
            ),
            AstParts::Base(Base::Tuple(t)) => {
                let mut patterns = Vec::with_capacity(t.len());
                for elem in t {
                    patterns.push(Pattern::try_from_spanned_depth(
                        elem,
                        resolve_name,
                        eff_depth + 1,
                    )?);
                }
                Pattern::Tuple(patterns)
            }
            AstParts::Base(Base::List(elems)) => {
                let mut head = Vec::new();
                let mut rest = None;
                let total = elems.len();
                for (idx, elem) in elems.into_iter().enumerate() {
                    if let AST::Sugar(Sugar::Spread(_)) = elem.item {
                        if idx + 1 != total {
                            return Err((
                                "Spread pattern `..rest` must be the last element of a list pattern"
                                    .into(),
                                elem.span,
                            ));
                        }
                        let inner_opt = match elem.item.into_parts() {
                            AstParts::Sugar(Sugar::Spread(opt)) => opt,
                            _ => unreachable!(),
                        };
                        let rest_pat = match inner_opt {
                            Some(inner) => Pattern::try_from_spanned_depth(
                                *inner,
                                resolve_name,
                                eff_depth + 1,
                            )?,
                            None => Spanned::new(Pattern::Wildcard, elem.span),
                        };
                        rest = Some(Box::new(rest_pat));
                    } else {
                        head.push(Pattern::try_from_spanned_depth(
                            elem,
                            resolve_name,
                            eff_depth + 1,
                        )?);
                    }
                }
                Pattern::List { head, rest }
            }
            parts @ (AstParts::Base(Base::Record(_) | Base::NominalRecord(_, _))
            | AstParts::Sugar(Sugar::OpenRecord(_) | Sugar::NominalOpenRecord(_, _))) => {
                let (name, fields, open) = match parts {
                    AstParts::Base(Base::Record(f)) => (None, f, false),
                    AstParts::Base(Base::NominalRecord(n, f)) => (Some(n), f, false),
                    AstParts::Sugar(Sugar::OpenRecord(f)) => (None, f, true),
                    AstParts::Sugar(Sugar::NominalOpenRecord(n, f)) => (Some(n), f, true),
                    _ => unreachable!(),
                };
                let mut pats = Vec::with_capacity(fields.len());
                for (fname, val) in fields {
                    pats.push((
                        fname,
                        Pattern::try_from_spanned_depth(val, resolve_name, eff_depth + 1)?,
                    ));
                }
                Pattern::Record {
                    name,
                    fields: pats,
                    open,
                }
            }
            AstParts::Base(Base::RecordUpdate(_, _) | Base::NominalRecordUpdate(_, _, _)) => {
                return Err((
                    "Record spread `..base` is only valid in expressions; use `Name { field, .. }` to ignore remaining fields in patterns"
                        .into(),
                    span,
                ));
            }
            AstParts::Base(Base::Call(inner, _))
                if matches!(
                    &inner.item,
                    AST::Base(Base::Call(f, _))
                        if matches!(
                            &f.item,
                            AST::Base(Base::Builtin(crate::common::Builtin::RecordMerge))
                        )
                ) =>
            {
                return Err((
                    "Record spread composition `{ ..a, ..b }` is only valid in expressions, not patterns"
                        .into(),
                    span,
                ));
            }
            AstParts::Base(Base::Block(exprs)) if !exprs.is_empty() => {
                // Shorthand record-pattern punning: `{ target, amount }` or `{ target }`.
                // Blocks are never otherwise valid patterns, so bare identifiers inside
                // `{ ... }` in pattern position unambiguously desugar to `{ k = k }`.
                let mut pats = Vec::new();
                for expr in exprs {
                    let items = if matches!(expr.item, AST::Base(Base::Tuple(_))) {
                        match expr.item.into_parts() {
                            AstParts::Base(Base::Tuple(elems)) => elems,
                            _ => unreachable!(),
                        }
                    } else {
                        vec![expr]
                    };
                    for item in items {
                        match item.item {
                            AST::Base(Base::Symbol(sym)) => {
                                let name = resolve_name(sym).ok_or_else(|| {
                                    (
                                        "Cannot resolve punned record pattern field name".into(),
                                        item.span.clone(),
                                    )
                                })?;
                                pats.push((
                                    name.to_string(),
                                    Spanned::new(Pattern::Symbol(sym), item.span),
                                ));
                            }
                            _ => {
                                return Err((
                                    "Unexpected construct inside record pattern; use `{ field }` or `{ field = pat }`"
                                        .into(),
                                    item.span,
                                ))
                            }
                        }
                    }
                }
                Pattern::Record {
                    name: None,
                    fields: pats,
                    open: true,
                }
            }
            AstParts::Sugar(Sugar::Form(form)) => {
                // Label application pattern: `Banana color`, `Some (a, b)`, `Some Ok x`.
                // Iteratively peel label prefixes in O(N) with O(1) stack frames.
                if form.len() >= 2 && matches!(form[0].item, AST::Base(Base::Label(_, _))) {
                    let mut label_chain: Vec<(String, Span)> = Vec::new();
                    let mut iter = form.into_iter().peekable();
                    while iter.len() >= 2
                        && iter
                            .peek()
                            .is_some_and(|t| matches!(t.item, AST::Base(Base::Label(_, _))))
                    {
                        if eff_depth + label_chain.len() >= MAX_PATTERN_DEPTH {
                            let err_span =
                                iter.peek().map_or_else(|| span.clone(), |t| t.span.clone());
                            return Err((
                                format!(
                                    "Maximum pattern nesting depth ({}) exceeded",
                                    MAX_PATTERN_DEPTH
                                ),
                                err_span,
                            ));
                        }
                        let head = iter.next().expect("checked iter.len() >= 2");
                        let head_span = head.span;
                        let name = match head.item.into_parts() {
                            AstParts::Base(Base::Label(_, name)) => name,
                            _ => unreachable!("checked peek is Base::Label"),
                        };
                        label_chain.push((name, head_span));
                    }
                    let tail: Vec<Spanned<AST>> = iter.collect();
                    if tail.len() != 1 {
                        return Err((
                            "Chained patterns like `a b` are only valid as curried lambda parameters (`a b -> ...`); use tuples `(a, b)` in match/binding patterns"
                                .into(),
                            span,
                        ));
                    }
                    let tail_ast = tail.into_iter().next().unwrap();
                    if label_chain.len() == 1
                        && matches!(
                            &tail_ast.item,
                            AST::Base(Base::Call(outer_fn, empty_arg))
                                if matches!(
                                    &outer_fn.item,
                                    AST::Base(Base::Call(merge_fn, _))
                                        if matches!(
                                            &merge_fn.item,
                                            AST::Base(Base::Builtin(crate::common::Builtin::MapMerge))
                                        )
                                ) && matches!(
                                    &empty_arg.item,
                                    AST::Base(Base::Call(empty_fn, _))
                                        if matches!(
                                            &empty_fn.item,
                                            AST::Base(Base::Builtin(crate::common::Builtin::MapEmpty))
                                        )
                                )
                        )
                    {
                        let rec_name = &label_chain[0].0;
                        return Err((
                            format!(
                                "Nominal record `{0}` does not support `..rest` sub-record capture; use `{0} {{ field, .. }}` to ignore remaining fields, or use an open `{{ :key val }}` map with `map-dissoc` / `std.map.select`",
                                rec_name
                            ),
                            tail_ast.span,
                        ));
                    }
                    let mut inner = Pattern::try_from_spanned_depth(
                        tail_ast,
                        resolve_name,
                        eff_depth + label_chain.len(),
                    )?;
                    let mut iter_rev = label_chain.into_iter().rev();
                    let mut last_name = String::new();
                    let mut first = true;
                    // Build nested `Pattern::Label` right-to-left, keeping outermost `Pattern` unspanned
                    // so the caller's outer `span` wraps it.
                    let chain_len = iter_rev.len();
                    for (step, (name, head_span)) in iter_rev.by_ref().enumerate() {
                        if step + 1 == chain_len {
                            last_name = name;
                            first = false;
                        } else {
                            let combined = Span::combine(&head_span, &inner.span);
                            inner = Spanned::new(Pattern::Label(name, Box::new(inner)), combined);
                        }
                    }
                    debug_assert!(!first);
                    Pattern::Label(last_name, Box::new(inner))
                } else {
                    return Err((
                        "Chained patterns like `a b` are only valid as curried lambda parameters (`a b -> ...`); use tuples `(a, b)` in match/binding patterns"
                            .into(),
                        span,
                    ));
                }
            }
            AstParts::Sugar(Sugar::Group(e)) => {
                return Pattern::try_from_spanned_depth(*e, resolve_name, eff_depth);
            }
            AstParts::Sugar(Sugar::Is(lhs, rhs)) => {
                let pat = Pattern::try_from_spanned_depth(*lhs, resolve_name, eff_depth + 1)?;
                let ty = TypeExpr::try_from_ast(*rhs)?;
                Pattern::Typed(Box::new(pat), Box::new(ty))
            }
            AstParts::Sugar(Sugar::As(pat_ast, alias_ast)) => {
                let alias_sym = match alias_ast.item {
                    AST::Base(Base::Symbol(sym)) => sym,
                    _ => {
                        return Err((
                            "Expected a variable name after `as` in pattern alias (e.g. `Db-Cfg { host, .. } as cfg`)"
                                .into(),
                            alias_ast.span,
                        ))
                    }
                };
                let inner =
                    Pattern::try_from_spanned_depth(*pat_ast, resolve_name, eff_depth + 1)?;
                Pattern::As(Spanned::new(alias_sym, alias_ast.span), Box::new(inner))
            }
            AstParts::Sugar(Sugar::PatternOr(raw_alts)) => {
                let mut flat_alts: Vec<Spanned<Pattern<SharedSymbol>>> =
                    Vec::with_capacity(raw_alts.len());
                for alt_ast in raw_alts {
                    let converted =
                        Pattern::try_from_spanned_depth(alt_ast, resolve_name, eff_depth + 1)?;
                    if matches!(converted.item, Pattern::Or(_)) {
                        if let PatternParts::Or(nested) = converted.item.into_parts() {
                            flat_alts.extend(nested);
                        }
                    } else {
                        flat_alts.push(converted);
                    }
                }
                if flat_alts.len() == 1 {
                    let single = flat_alts.pop().unwrap();
                    return Ok(Spanned::new(single.item, span));
                }
                Pattern::Or(flat_alts)
            }
            _ => return Err(("Unexpected construct inside pattern".into(), span)),
        };

        let mut out = Spanned::new(pattern, span);
        while let Some(lsp) = list_prefix_spans.pop() {
            out = Spanned::new(
                Pattern::List {
                    head: vec![out],
                    rest: None,
                },
                lsp,
            );
        }
        Ok(out)
    }
}

impl TraitConstraint {
    pub fn eq_ignore_spans(&self, other: &Self) -> bool {
        self.trait_name == other.trait_name
            && self.type_vars == other.type_vars
            && self.effect == other.effect
    }
}

impl HasFieldsConstraint {
    pub fn eq_ignore_spans(&self, other: &Self) -> bool {
        self.var == other.var
            && self.fields.len() == other.fields.len()
            && self
                .fields
                .iter()
                .zip(other.fields.iter())
                .all(|((k1, t1), (k2, t2))| k1 == k2 && t1.item.eq_ignore_spans(&t2.item))
    }
}

impl TypeExpr {
    /// Unwraps any leading `Constrained` layers and returns the inner `TypeExpr`.
    pub fn peel_constrained(&self) -> &TypeExpr {
        let mut cur = self;
        while let TypeExpr::Constrained { ty, .. } = cur {
            cur = &ty.item;
        }
        cur
    }

    fn has_top_level_fn_arm(&self) -> bool {
        match self.peel_constrained() {
            TypeExpr::Function { .. } => true,
            TypeExpr::Intersection(arms) => arms.iter().any(|a| a.item.has_top_level_fn_arm()),
            _ => false,
        }
    }

    /// Returns `true` when this type expression (after unwrapping `Constrained`)
    /// is a top-level `TypeExpr::Intersection` containing at least one function
    /// arm (`A -> B`), which is disallowed on top-level function declarations in
    /// favor of adjacent stacked `name :: ...` signatures or `name :: <&>`.
    pub fn is_top_level_fn_intersection(&self) -> bool {
        match self.peel_constrained() {
            TypeExpr::Intersection(arms) => arms.iter().any(|a| a.item.has_top_level_fn_arm()),
            _ => false,
        }
    }

    /// Structural equality on [`TypeExpr`] ignoring source spans.
    /// Wildcards `_` and `InferIntersection` are never considered equal to anything.
    pub fn eq_ignore_spans(&self, other: &Self) -> bool {
        match (self, other) {
            (TypeExpr::Unit, TypeExpr::Unit)
            | (TypeExpr::Int, TypeExpr::Int)
            | (TypeExpr::Float, TypeExpr::Float)
            | (TypeExpr::Bool, TypeExpr::Bool)
            | (TypeExpr::String, TypeExpr::String)
            | (TypeExpr::Never, TypeExpr::Never) => true,
            (TypeExpr::Var(a), TypeExpr::Var(b)) => a == b,
            (TypeExpr::LitBool(a), TypeExpr::LitBool(b)) => a == b,
            (TypeExpr::LitInt(a), TypeExpr::LitInt(b)) => a == b,
            (TypeExpr::LitString(a), TypeExpr::LitString(b)) => a == b,
            (TypeExpr::LitKeyword(a), TypeExpr::LitKeyword(b)) => a == b,
            (TypeExpr::List(a), TypeExpr::List(b))
            | (TypeExpr::Neg(a), TypeExpr::Neg(b)) => a.item.eq_ignore_spans(&b.item),
            (TypeExpr::Tuple(a), TypeExpr::Tuple(b))
            | (TypeExpr::Union(a), TypeExpr::Union(b))
            | (TypeExpr::Intersection(a), TypeExpr::Intersection(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|(x, y)| x.item.eq_ignore_spans(&y.item))
            }
            (
                TypeExpr::Record {
                    fields: f1,
                    open: o1,
                },
                TypeExpr::Record {
                    fields: f2,
                    open: o2,
                },
            ) => {
                o1 == o2
                    && f1.len() == f2.len()
                    && f1
                        .iter()
                        .zip(f2.iter())
                        .all(|((k1, t1), (k2, t2))| k1 == k2 && t1.item.eq_ignore_spans(&t2.item))
            }
            (
                TypeExpr::Function {
                    arg: a1,
                    ret: r1,
                    effects: e1,
                },
                TypeExpr::Function {
                    arg: a2,
                    ret: r2,
                    effects: e2,
                },
            ) => {
                e1 == e2
                    && a1.item.eq_ignore_spans(&a2.item)
                    && r1.item.eq_ignore_spans(&r2.item)
            }
            (TypeExpr::Named(n1, args1), TypeExpr::Named(n2, args2)) => {
                n1 == n2
                    && args1.len() == args2.len()
                    && args1
                        .iter()
                        .zip(args2.iter())
                        .all(|(x, y)| x.item.eq_ignore_spans(&y.item))
            }
            (
                TypeExpr::Constrained {
                    constraints: c1,
                    has_fields: h1,
                    ty: t1,
                },
                TypeExpr::Constrained {
                    constraints: c2,
                    has_fields: h2,
                    ty: t2,
                },
            ) => {
                c1.len() == c2.len()
                    && h1.len() == h2.len()
                    && c1
                        .iter()
                        .zip(c2.iter())
                        .all(|(x, y)| x.eq_ignore_spans(y))
                    && h1
                        .iter()
                        .zip(h2.iter())
                        .all(|(x, y)| x.eq_ignore_spans(y))
                    && t1.item.eq_ignore_spans(&t2.item)
            }
            _ => false,
        }
    }

    /// Parses a surface [`AST`] node in type position (the RHS of `:`) into a
    /// structured [`TypeExpr`] using an explicit heap stack so arbitrarily
    /// nested type expressions (`Tuple`, `Record`, `OpenRecord`, `TypeNot`,
    /// `Arrow`, `Lambda`, `Named`, `TypeConstrained`, `BinOp(Div)`, `TypeUnion`,
    /// `TypeIntersection`, `List`, `Group`) use O(1) native call stack.
    pub fn try_from_ast(root: Spanned<AST>) -> Result<Spanned<TypeExpr>, (String, Span)> {
        enum Frame {
            Named {
                name: String,
                span: Span,
                rem: Vec<Spanned<AST>>,
                done: Vec<Spanned<TypeExpr>>,
            },
            Tuple {
                span: Span,
                rem: Vec<Spanned<AST>>,
                done: Vec<Spanned<TypeExpr>>,
            },
            List {
                span: Span,
            },
            Record {
                span: Span,
                open: bool,
                cur_name: String,
                rem: Vec<(String, Spanned<AST>)>,
                done: Vec<(String, Spanned<TypeExpr>)>,
            },
            FnArg {
                span: Span,
                ret_ast: Spanned<AST>,
                effects: Option<TypeEffectRow>,
            },
            FnRet {
                span: Span,
                arg: Spanned<TypeExpr>,
                effects: Option<TypeEffectRow>,
            },
            Union {
                span: Span,
                rem: Vec<Spanned<AST>>,
                done: Vec<Spanned<TypeExpr>>,
            },
            Intersection {
                span: Span,
                rem: Vec<Spanned<AST>>,
                done: Vec<Spanned<TypeExpr>>,
            },
            Neg {
                span: Span,
            },
            Constrained {
                span: Span,
                constraints: Vec<TraitConstraint>,
                has_fields: Vec<HasFieldsConstraint>,
            },
            DivEffects {
                span: Span,
                effs: TypeEffectRow,
            },
        }

        let mut stack: Vec<Frame> = Vec::new();
        let mut cur_ast: Option<Spanned<AST>> = Some(root);
        let mut ready: Option<Spanned<TypeExpr>> = None;

        loop {
            if let Some(ast) = cur_ast.take() {
                let Spanned { item, span } = ast;
                match item.into_parts() {
                    AstParts::Sugar(Sugar::Group(inner)) => {
                        cur_ast = Some(*inner);
                    }
                    AstParts::Base(Base::Lit(Lit::Unit)) => {
                        ready = Some(Spanned::new(TypeExpr::Unit, span));
                    }
                    AstParts::Base(Base::Lit(Lit::Boolean(b))) => {
                        ready = Some(Spanned::new(TypeExpr::LitBool(b), span));
                    }
                    AstParts::Base(Base::Lit(Lit::Integer(n))) => {
                        ready = Some(Spanned::new(TypeExpr::LitInt(n), span));
                    }
                    AstParts::Base(Base::Lit(Lit::String(s))) => {
                        ready = Some(Spanned::new(TypeExpr::LitString(s), span));
                    }
                    AstParts::Base(Base::Lit(Lit::Keyword(k))) => {
                        ready = Some(Spanned::new(TypeExpr::LitKeyword(k), span));
                    }
                    AstParts::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => {
                        match inner.item.into_parts() {
                            AstParts::Base(Base::Lit(Lit::Integer(n))) => {
                                let Some(neg) = n.checked_neg() else {
                                    return Err((
                                        "Negative integer singleton type overflows i64".into(),
                                        span,
                                    ));
                                };
                                ready = Some(Spanned::new(TypeExpr::LitInt(neg), span));
                            }
                            _ => {
                                return Err((
                                    "Unary `-` in type annotations is only valid on integer literal singletons (e.g. `-1`)"
                                        .into(),
                                    span,
                                ))
                            }
                        }
                    }
                    AstParts::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => {
                        match inner.item.into_parts() {
                            AstParts::Base(Base::Lit(Lit::Integer(n))) => {
                                ready = Some(Spanned::new(TypeExpr::LitInt(n), span));
                            }
                            _ => {
                                return Err((
                                    "Unary `+` in type annotations is only valid on integer literal singletons (e.g. `+1`)"
                                        .into(),
                                    span,
                                ))
                            }
                        }
                    }
                    AstParts::Base(Base::Wildcard) => {
                        ready = Some(Spanned::new(TypeExpr::Wildcard, span));
                    }
                    AstParts::Base(Base::Symbol(sym)) => {
                        ready = Some(Spanned::new(TypeExpr::Var(sym), span));
                    }
                    AstParts::Base(Base::Label(_, name)) => {
                        let ty = match name.as_str() {
                            "Int" => TypeExpr::Int,
                            "Float" => TypeExpr::Float,
                            "Bool" => TypeExpr::Bool,
                            "String" => TypeExpr::String,
                            "Never" => TypeExpr::Never,
                            _ => TypeExpr::Named(name, Vec::new()),
                        };
                        ready = Some(Spanned::new(ty, span));
                    }
                    AstParts::Sugar(Sugar::TypeApp(name, mut args)) => {
                        if args.is_empty() {
                            return Err((
                                format!("Expected at least one type argument inside `[...]` for `{}`", name),
                                span,
                            ));
                        }
                        if name == "List" && args.len() == 1 {
                            stack.push(Frame::List { span });
                            cur_ast = Some(args.pop().unwrap());
                        } else {
                            args.reverse();
                            let first = args.pop().unwrap();
                            let done = Vec::with_capacity(args.len() + 1);
                            stack.push(Frame::Named {
                                name,
                                span,
                                rem: args,
                                done,
                            });
                            cur_ast = Some(first);
                        }
                    }
                    AstParts::Sugar(Sugar::Form(mut items)) => {
                        if items.is_empty() {
                            return Err(("Empty type application".into(), span));
                        }
                        items.reverse();
                        let head = items.pop().unwrap();
                        match head.item.into_parts() {
                            AstParts::Base(Base::Label(_, name)) => {
                                return Err((
                                    format!(
                                        "Type arguments for `{}` must be enclosed in brackets (e.g. `{}[a]`)",
                                        name, name
                                    ),
                                    span,
                                ))
                            }
                            _ => {
                                return Err((
                                    "Type arguments must be enclosed in brackets (e.g. `Option[Int]`, `Result[a, e]`)"
                                        .into(),
                                    head.span,
                                ))
                            }
                        }
                    }
                    AstParts::Base(Base::Tuple(mut elems)) => {
                        if elems.is_empty() {
                            ready = Some(Spanned::new(TypeExpr::Tuple(Vec::new()), span));
                        } else {
                            elems.reverse();
                            let first = elems.pop().unwrap();
                            let done = Vec::with_capacity(elems.len() + 1);
                            stack.push(Frame::Tuple {
                                span,
                                rem: elems,
                                done,
                            });
                            cur_ast = Some(first);
                        }
                    }
                    AstParts::Base(Base::List(_)) => {
                        return Err((
                            "List types are written `List[T]`".into(),
                            span,
                        ));
                    }
                    AstParts::Base(Base::Record(mut fields)) => {
                        if fields.is_empty() {
                            ready = Some(Spanned::new(
                                TypeExpr::Record {
                                    fields: Vec::new(),
                                    open: false,
                                },
                                span,
                            ));
                        } else {
                            fields.reverse();
                            let (cur_name, first_val) = fields.pop().unwrap();
                            let done = Vec::with_capacity(fields.len() + 1);
                            stack.push(Frame::Record {
                                span,
                                open: false,
                                cur_name,
                                rem: fields,
                                done,
                            });
                            cur_ast = Some(first_val);
                        }
                    }
                    AstParts::Sugar(Sugar::As(_, _)) => {
                        return Err((
                            "Pattern alias `as` is only valid in destructuring patterns, not in type annotations"
                                .into(),
                            span,
                        ))
                    }
                    AstParts::Sugar(Sugar::OpenRecord(mut fields)) => {
                        if fields.is_empty() {
                            ready = Some(Spanned::new(
                                TypeExpr::Record {
                                    fields: Vec::new(),
                                    open: true,
                                },
                                span,
                            ));
                        } else {
                            fields.reverse();
                            let (cur_name, first_val) = fields.pop().unwrap();
                            let done = Vec::with_capacity(fields.len() + 1);
                            stack.push(Frame::Record {
                                span,
                                open: true,
                                cur_name,
                                rem: fields,
                                done,
                            });
                            cur_ast = Some(first_val);
                        }
                    }
                    AstParts::Lambda(Lambda { arg, body }) => {
                        let arg_ty = TypeExpr::try_from_pattern(arg)?;
                        // Support both `(() -> Int / Condition)` and `((() -> Int) / Condition)`.
                        let body_span = body.span;
                        match body.item.into_parts() {
                            AstParts::Base(Base::BinOp(BinOp::Div, ret_ast, eff_ast)) => {
                                let effs = parse_effect_list(*eff_ast)?;
                                stack.push(Frame::FnRet {
                                    span,
                                    arg: arg_ty,
                                    effects: Some(effs),
                                });
                                cur_ast = Some(*ret_ast);
                            }
                            other => {
                                let ret_ast = Spanned::new(
                                    match other {
                                        AstParts::Base(b) => AST::Base(b),
                                        AstParts::Sugar(s) => AST::Sugar(s),
                                        AstParts::Lambda(l) => AST::Lambda(l),
                                    },
                                    body_span,
                                );
                                stack.push(Frame::FnRet {
                                    span,
                                    arg: arg_ty,
                                    effects: None,
                                });
                                cur_ast = Some(ret_ast);
                            }
                        }
                    }
                    AstParts::Sugar(Sugar::Arrow(lhs, body)) => {
                        let body_span = body.span;
                        let (ret_ast, effects) = match body.item.into_parts() {
                            AstParts::Base(Base::BinOp(BinOp::Div, ret_ast, eff_ast)) => {
                                let effs = parse_effect_list(*eff_ast)?;
                                (*ret_ast, Some(effs))
                            }
                            other => (
                                Spanned::new(
                                    match other {
                                        AstParts::Base(b) => AST::Base(b),
                                        AstParts::Sugar(s) => AST::Sugar(s),
                                        AstParts::Lambda(l) => AST::Lambda(l),
                                    },
                                    body_span,
                                ),
                                None,
                            ),
                        };
                        stack.push(Frame::FnArg {
                            span,
                            ret_ast,
                            effects,
                        });
                        cur_ast = Some(*lhs);
                    }
                    AstParts::Sugar(Sugar::TypeUnion(members)) => {
                        let mut work: Vec<Spanned<AST>> = Vec::with_capacity(members.len());
                        for m in members.into_iter().rev() {
                            work.push(m);
                        }
                        let mut rem_flat: Vec<Spanned<AST>> = Vec::with_capacity(work.len());
                        while let Some(node) = work.pop() {
                            if matches!(node.item, AST::Sugar(Sugar::TypeUnion(_))) {
                                if let AstParts::Sugar(Sugar::TypeUnion(sub)) = node.item.into_parts() {
                                    for s in sub.into_iter().rev() {
                                        work.push(s);
                                    }
                                }
                            } else {
                                rem_flat.push(node);
                            }
                        }
                        if rem_flat.is_empty() {
                            ready = Some(Spanned::new(TypeExpr::Union(Vec::new()), span));
                        } else {
                            rem_flat.reverse();
                            let first = rem_flat.pop().unwrap();
                            let done = Vec::with_capacity(rem_flat.len() + 1);
                            stack.push(Frame::Union {
                                span,
                                rem: rem_flat,
                                done,
                            });
                            cur_ast = Some(first);
                        }
                    }
                    AstParts::Sugar(Sugar::TypeIntersection(members)) => {
                        let mut work: Vec<Spanned<AST>> = Vec::with_capacity(members.len());
                        for m in members.into_iter().rev() {
                            work.push(m);
                        }
                        let mut rem_flat: Vec<Spanned<AST>> = Vec::with_capacity(work.len());
                        while let Some(node) = work.pop() {
                            if matches!(node.item, AST::Sugar(Sugar::TypeIntersection(_))) {
                                if let AstParts::Sugar(Sugar::TypeIntersection(sub)) =
                                    node.item.into_parts()
                                {
                                    for s in sub.into_iter().rev() {
                                        work.push(s);
                                    }
                                }
                            } else {
                                rem_flat.push(node);
                            }
                        }
                        if rem_flat.is_empty() {
                            ready = Some(Spanned::new(TypeExpr::Intersection(Vec::new()), span));
                        } else {
                            rem_flat.reverse();
                            let first = rem_flat.pop().unwrap();
                            let done = Vec::with_capacity(rem_flat.len() + 1);
                            stack.push(Frame::Intersection {
                                span,
                                rem: rem_flat,
                                done,
                            });
                            cur_ast = Some(first);
                        }
                    }
                    AstParts::Sugar(Sugar::TypeNot(inner)) => {
                        stack.push(Frame::Neg { span });
                        cur_ast = Some(*inner);
                    }
                    AstParts::Sugar(Sugar::TypeConstrained(lhs, rhs)) => {
                        let (constraints, has_fields) = parse_type_constraints(*lhs)?;
                        stack.push(Frame::Constrained {
                            span,
                            constraints,
                            has_fields,
                        });
                        cur_ast = Some(*rhs);
                    }
                    AstParts::Sugar(Sugar::TypeHasFields(_, _)) => {
                        return Err((
                            "Record field constraint `r has { ... }` must appear before `=>` (e.g. `r has { field :: T } => r -> ...`)"
                                .into(),
                            span,
                        ))
                    }
                    AstParts::Base(Base::BinOp(BinOp::Div, lhs, eff_ast)) => {
                        let effs = parse_effect_list(*eff_ast)?;
                        stack.push(Frame::DivEffects { span, effs });
                        cur_ast = Some(*lhs);
                    }
                    _ => {
                        return Err((
                            "Invalid type annotation (expected Int, Float, Bool, String, Keyword, (), List[T], (A, B), { k :: T }, or A -> B)"
                                .into(),
                            span,
                        ))
                    }
                }
            } else if let Some(val) = ready.take() {
                let Some(frame) = stack.pop() else {
                    return Ok(val);
                };
                match frame {
                    Frame::Named {
                        name,
                        span,
                        mut rem,
                        mut done,
                    } => {
                        done.push(val);
                        if let Some(next) = rem.pop() {
                            stack.push(Frame::Named {
                                name,
                                span,
                                rem,
                                done,
                            });
                            cur_ast = Some(next);
                        } else {
                            ready = Some(Spanned::new(TypeExpr::Named(name, done), span));
                        }
                    }
                    Frame::Tuple {
                        span,
                        mut rem,
                        mut done,
                    } => {
                        done.push(val);
                        if let Some(next) = rem.pop() {
                            stack.push(Frame::Tuple { span, rem, done });
                            cur_ast = Some(next);
                        } else {
                            ready = Some(Spanned::new(TypeExpr::Tuple(done), span));
                        }
                    }
                    Frame::List { span } => {
                        ready = Some(Spanned::new(TypeExpr::List(Box::new(val)), span));
                    }
                    Frame::Record {
                        span,
                        open,
                        cur_name,
                        mut rem,
                        mut done,
                    } => {
                        done.push((cur_name, val));
                        if let Some((next_name, next_ast)) = rem.pop() {
                            stack.push(Frame::Record {
                                span,
                                open,
                                cur_name: next_name,
                                rem,
                                done,
                            });
                            cur_ast = Some(next_ast);
                        } else {
                            ready = Some(Spanned::new(
                                TypeExpr::Record { fields: done, open },
                                span,
                            ));
                        }
                    }
                    Frame::FnArg {
                        span,
                        ret_ast,
                        effects,
                    } => {
                        stack.push(Frame::FnRet {
                            span,
                            arg: val,
                            effects,
                        });
                        cur_ast = Some(ret_ast);
                    }
                    Frame::FnRet { span, arg, effects } => {
                        ready = Some(Spanned::new(
                            TypeExpr::Function {
                                arg: Box::new(arg),
                                ret: Box::new(val),
                                effects,
                            },
                            span,
                        ));
                    }
                    Frame::Union {
                        span,
                        mut rem,
                        mut done,
                    } => {
                        done.push(val);
                        if let Some(next) = rem.pop() {
                            stack.push(Frame::Union { span, rem, done });
                            cur_ast = Some(next);
                        } else {
                            ready = Some(Spanned::new(TypeExpr::Union(done), span));
                        }
                    }
                    Frame::Intersection {
                        span,
                        mut rem,
                        mut done,
                    } => {
                        done.push(val);
                        if let Some(next) = rem.pop() {
                            stack.push(Frame::Intersection { span, rem, done });
                            cur_ast = Some(next);
                        } else {
                            ready = Some(Spanned::new(TypeExpr::Intersection(done), span));
                        }
                    }
                    Frame::Neg { span } => {
                        ready = Some(Spanned::new(TypeExpr::Neg(Box::new(val)), span));
                    }
                    Frame::Constrained {
                        span,
                        constraints,
                        has_fields,
                    } => {
                        ready = Some(Spanned::new(
                            TypeExpr::Constrained {
                                constraints,
                                has_fields,
                                ty: Box::new(val),
                            },
                            span,
                        ));
                    }
                    Frame::DivEffects { span, effs } => match val.item {
                        TypeExpr::Function {
                            effects: Some(_), ..
                        } => {
                            return Err((
                                "Duplicate effect clause `can ...` on the same function type (combine effects in one tuple, e.g. `can (Eff1, Eff2)`)"
                                    .into(),
                                span,
                            ))
                        }
                        TypeExpr::Function {
                            arg,
                            ret,
                            effects: None,
                        } => {
                            ready = Some(Spanned::new(
                                TypeExpr::Function {
                                    arg,
                                    ret,
                                    effects: Some(effs),
                                },
                                span,
                            ));
                        }
                        _ => {
                            return Err((
                                "Effect clause `can ...` may only annotate a function type (e.g. `Int -> Port can Condition`)"
                                    .into(),
                                span,
                            ))
                        }
                    },
                }
            } else {
                unreachable!("either cur_ast or ready is always Some");
            }
        }
    }

    fn try_from_pattern(
        root: Spanned<Pattern<SharedSymbol>>,
    ) -> Result<Spanned<TypeExpr>, (String, Span)> {
        enum PatFrame {
            Tuple {
                span: Span,
                rem: Vec<Spanned<Pattern<SharedSymbol>>>,
                done: Vec<Spanned<TypeExpr>>,
            },
            Record {
                span: Span,
                cur_name: String,
                rem: Vec<(String, Spanned<Pattern<SharedSymbol>>)>,
                done: Vec<(String, Spanned<TypeExpr>)>,
            },
        }

        let mut stack: Vec<PatFrame> = Vec::new();
        let mut cur_pat: Option<Spanned<Pattern<SharedSymbol>>> = Some(root);
        let mut ready: Option<Spanned<TypeExpr>> = None;

        loop {
            if let Some(pat) = cur_pat.take() {
                let Spanned { item, span } = pat;
                match item.into_parts() {
                    PatternParts::Lit(Lit::Unit) => ready = Some(Spanned::new(TypeExpr::Unit, span)),
                    PatternParts::Lit(Lit::Boolean(b)) => {
                        ready = Some(Spanned::new(TypeExpr::LitBool(b), span));
                    }
                    PatternParts::Lit(Lit::Integer(n)) => {
                        ready = Some(Spanned::new(TypeExpr::LitInt(n), span));
                    }
                    PatternParts::Lit(Lit::String(s)) => {
                        ready = Some(Spanned::new(TypeExpr::LitString(s), span));
                    }
                    PatternParts::Lit(Lit::Keyword(k)) => {
                        ready = Some(Spanned::new(TypeExpr::LitKeyword(k), span));
                    }
                    PatternParts::Wildcard => ready = Some(Spanned::new(TypeExpr::Wildcard, span)),
                    PatternParts::Symbol(sym) => ready = Some(Spanned::new(TypeExpr::Var(sym), span)),
                    PatternParts::Label(name, inner) => {
                        if matches!(inner.item, Pattern::Lit(Lit::Unit)) {
                            let ty = match name.as_str() {
                                "Int" => TypeExpr::Int,
                                "Float" => TypeExpr::Float,
                                "Bool" => TypeExpr::Bool,
                                "String" => TypeExpr::String,
                                "Never" => TypeExpr::Never,
                                _ => TypeExpr::Named(name, Vec::new()),
                            };
                            ready = Some(Spanned::new(ty, span));
                        } else {
                            return Err((
                                format!(
                                    "Type arguments for `{}` must be enclosed in brackets (e.g. `{}[a]`)",
                                    name, name
                                ),
                                span,
                            ));
                        }
                    }
                    PatternParts::Tuple(mut elems) => {
                        if elems.is_empty() {
                            ready = Some(Spanned::new(TypeExpr::Tuple(Vec::new()), span));
                        } else {
                            elems.reverse();
                            let first = elems.pop().unwrap();
                            let done = Vec::with_capacity(elems.len() + 1);
                            stack.push(PatFrame::Tuple {
                                span,
                                rem: elems,
                                done,
                            });
                            cur_pat = Some(first);
                        }
                    }
                    PatternParts::Record { mut fields, .. } => {
                        if fields.is_empty() {
                            ready = Some(Spanned::new(
                                TypeExpr::Record {
                                    fields: Vec::new(),
                                    open: false,
                                },
                                span,
                            ));
                        } else {
                            fields.reverse();
                            let (cur_name, first) = fields.pop().unwrap();
                            let done = Vec::with_capacity(fields.len() + 1);
                            stack.push(PatFrame::Record {
                                span,
                                cur_name,
                                rem: fields,
                                done,
                            });
                            cur_pat = Some(first);
                        }
                    }
                    _ => {
                        return Err((
                            "Invalid parameter type inside function type annotation".into(),
                            span,
                        ))
                    }
                }
            } else if let Some(val) = ready.take() {
                let Some(frame) = stack.pop() else {
                    return Ok(val);
                };
                match frame {
                    PatFrame::Tuple {
                        span,
                        mut rem,
                        mut done,
                    } => {
                        done.push(val);
                        if let Some(next) = rem.pop() {
                            stack.push(PatFrame::Tuple { span, rem, done });
                            cur_pat = Some(next);
                        } else {
                            ready = Some(Spanned::new(TypeExpr::Tuple(done), span));
                        }
                    }
                    PatFrame::Record {
                        span,
                        cur_name,
                        mut rem,
                        mut done,
                    } => {
                        done.push((cur_name, val));
                        if let Some((next_name, next_pat)) = rem.pop() {
                            stack.push(PatFrame::Record {
                                span,
                                cur_name: next_name,
                                rem,
                                done,
                            });
                            cur_pat = Some(next_pat);
                        } else {
                            ready = Some(Spanned::new(
                                TypeExpr::Record {
                                    fields: done,
                                    open: false,
                                },
                                span,
                            ));
                        }
                    }
                }
            } else {
                unreachable!("either cur_pat or ready is always Some");
            }
        }
    }
}

/// Parses one or more trait constraints on the LHS of `=>` or RHS of `where`,
/// e.g. `To-String[a]`, `Accepts[pat, val] can e`, or `(To-String[a], Eq[b])`.
pub fn parse_trait_constraints(ast: Spanned<AST>) -> Result<Vec<TraitConstraint>, (String, Span)> {
    fn parse_one(node: Spanned<AST>) -> Result<TraitConstraint, (String, Span)> {
        let node = AST::peel_groups(node);
        let span = node.span.clone();
        match node.item.into_parts() {
            AstParts::Base(Base::BinOp(BinOp::Div, left, rhs))
                if matches!(rhs.item, AST::Sugar(Sugar::EffectRow(_))) =>
            {
                let eff_row = match rhs.item.into_parts() {
                    AstParts::Sugar(Sugar::EffectRow(r)) => r,
                    _ => unreachable!(),
                };
                let mut c = parse_one(*left)?;
                if c.effect.is_some() {
                    return Err((
                        "Duplicate effect clause on trait constraint".into(),
                        span,
                    ));
                }
                c.effect = Some(eff_row);
                c.span = span;
                Ok(c)
            }
            AstParts::Sugar(Sugar::TypeApp(trait_name, args)) if !args.is_empty() => {
                let mut type_vars = Vec::with_capacity(args.len());
                for arg in args {
                    match arg.item {
                        AST::Base(Base::Symbol(sym)) => type_vars.push(sym),
                        _ => {
                            return Err((
                                "Trait constraint arguments must be lowercase type variables (e.g. `To-String[a]` or `Accepts[pat, val]`)"
                                    .into(),
                                arg.span,
                            ))
                        }
                    }
                }
                Ok(TraitConstraint {
                    trait_name,
                    type_vars,
                    effect: None,
                    span,
                })
            }
            _ => Err((
                "Expected a trait constraint like `To-String[a]` or `(To-String[a], Eq[b])`"
                    .into(),
                span,
            )),
        }
    }

    let ast = AST::peel_groups(ast);
    if matches!(ast.item, AST::Base(Base::Tuple(_))) {
        let elems = match ast.item.into_parts() {
            AstParts::Base(Base::Tuple(elems)) => elems,
            _ => unreachable!(),
        };
        let mut out = Vec::with_capacity(elems.len());
        for elem in elems {
            out.push(parse_one(elem)?);
        }
        if out.is_empty() {
            return Err((
                "Expected at least one trait constraint before `=>`".into(),
                ast.span,
            ));
        }
        Ok(out)
    } else {
        Ok(vec![parse_one(ast)?])
    }
}

/// Parses one or more trait and/or record-field (`r has { ... }`) constraints
/// on the LHS of `=>` in a type annotation.
pub fn parse_type_constraints(
    ast: Spanned<AST>,
) -> Result<(Vec<TraitConstraint>, Vec<HasFieldsConstraint>), (String, Span)> {
    fn parse_one(
        node: Spanned<AST>,
        traits: &mut Vec<TraitConstraint>,
        has_fields: &mut Vec<HasFieldsConstraint>,
    ) -> Result<(), (String, Span)> {
        let node = AST::peel_groups(node);
        let span = node.span.clone();
        if matches!(node.item, AST::Sugar(Sugar::TypeHasFields(_, _))) {
            let (lhs, rhs) = match node.item.into_parts() {
                AstParts::Sugar(Sugar::TypeHasFields(l, r)) => (l, r),
                _ => unreachable!(),
            };
            let var = match lhs.item {
                AST::Base(Base::Symbol(sym)) => sym,
                _ => {
                    return Err((
                        "Record field constraint `r has { ... }` requires a lowercase type variable before `has` (e.g. `r has { field :: T } => r -> ...`)"
                            .into(),
                        lhs.span,
                    ))
                }
            };
            let raw_fields = match rhs.item.into_parts() {
                AstParts::Base(Base::Record(fs)) | AstParts::Sugar(Sugar::OpenRecord(fs)) => fs,
                _ => {
                    return Err((
                        "Expected `{ field :: Type, ... }` after `has` in record field constraint"
                            .into(),
                        rhs.span,
                    ))
                }
            };
            let mut seen_fields: BTreeSet<String> = BTreeSet::new();
            let mut fields = Vec::with_capacity(raw_fields.len());
            for (name, val_ast) in raw_fields {
                if !seen_fields.insert(name.clone()) {
                    return Err((
                        format!("Duplicate field `{}` in record field constraint", name),
                        val_ast.span,
                    ));
                }
                fields.push((name, TypeExpr::try_from_ast(val_ast)?));
            }
            has_fields.push(HasFieldsConstraint { var, fields, span });
            Ok(())
        } else {
            let parsed = parse_trait_constraints(node)?;
            traits.extend(parsed);
            Ok(())
        }
    }

    let ast = AST::peel_groups(ast);
    let mut traits = Vec::new();
    let mut has_fields = Vec::new();
    if matches!(ast.item, AST::Base(Base::Tuple(_))) {
        let elems = match ast.item.into_parts() {
            AstParts::Base(Base::Tuple(elems)) => elems,
            _ => unreachable!(),
        };
        if elems.is_empty() {
            return Err((
                "Expected at least one constraint before `=>`".into(),
                ast.span,
            ));
        }
        for elem in elems {
            parse_one(elem, &mut traits, &mut has_fields)?;
        }
    } else {
        parse_one(ast, &mut traits, &mut has_fields)?;
    }
    Ok((traits, has_fields))
}

fn parse_effect_list(ast: Spanned<AST>) -> Result<TypeEffectRow, (String, Span)> {
    let ast = AST::peel_groups(ast);
    match ast.item.into_parts() {
        AstParts::Sugar(Sugar::EffectRow(row)) => Ok(row),
        _ => Err((
            "Expected a `can` effect clause (e.g. `can ()`, `can Condition`, `can Ask`, or `can (Ask, ..e)`)"
                .into(),
            ast.span,
        )),
    }
}

#[derive(Debug, Clone, PartialEq)]
#[allow(clippy::upper_case_acronyms)]
pub enum CST {
    Base(Base<Spanned<CST>, SharedSymbol>),
    Lambda(Lambda<Spanned<CST>>),
}

/// Owned decomposition of [`CST`] so callers can move out by value while [`CST`]
/// implements iterative [`Drop`].
#[derive(Debug)]
pub enum CstParts {
    Base(Base<Spanned<CST>, SharedSymbol>),
    Lambda(Lambda<Spanned<CST>>),
}

impl CST {
    #[inline]
    pub fn into_parts(mut self) -> CstParts {
        match &mut self {
            CST::Base(b) => CstParts::Base(core::mem::replace(b, Base::Wildcard)),
            CST::Lambda(l) => {
                let empty_span = l.arg.span.clone();
                let dummy = Lambda::new(
                    Spanned::new(Pattern::Wildcard, empty_span.clone()),
                    Spanned::new(CST::Base(Base::Wildcard), empty_span),
                );
                CstParts::Lambda(core::mem::replace(l, dummy))
            }
        }
    }

    #[inline]
    fn is_drop_leaf(&self) -> bool {
        matches!(
            self,
            CST::Base(
                Base::Wildcard
                    | Base::Symbol(_)
                    | Base::Label(_, _)
                    | Base::Lit(_)
                    | Base::Use(_)
                    | Base::Pub(_)
                    | Base::Effect(_, _)
                    | Base::EffectAlias(_, _)
                    | Base::Builtin(_)
                    | Base::Trait(_)
            )
        )
    }

    fn drain_children(&mut self, stack: &mut Vec<CST>) {
        match self {
            CST::Base(b) => drain_base_children(b, stack),
            CST::Lambda(l) => {
                let body = core::mem::replace(&mut l.body.item, CST::Base(Base::Wildcard));
                if !body.is_drop_leaf() {
                    stack.push(body);
                }
            }
        }
    }
}

impl Drop for CST {
    fn drop(&mut self) {
        if self.is_drop_leaf() {
            return;
        }
        let mut stack: Vec<CST> = Vec::new();
        self.drain_children(&mut stack);
        while let Some(mut cur) = stack.pop() {
            if !cur.is_drop_leaf() {
                cur.drain_children(&mut stack);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ScopedLambda<T> {
    pub arg: Spanned<Pattern<UniqueSymbol>>,
    /// Additional parameter patterns collapsed by post-elaboration uncurrying
    /// (`compiler::uncurry`). Always empty during hoisting, type-checking,
    /// elaboration, and inspection.
    pub extra_args: Vec<Spanned<Pattern<UniqueSymbol>>>,
    pub body: Box<T>,
    pub scope: Scope,
}

impl<T> ScopedLambda<T> {
    pub fn new(arg: Spanned<Pattern<UniqueSymbol>>, tree: T, scope: Scope) -> Self {
        ScopedLambda {
            arg,
            extra_args: Vec::new(),
            body: Box::new(tree),
            scope,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ScopedModule<T> {
    pub body: Box<T>,
    pub scope: Scope,
    pub exports: Vec<(String, UniqueSymbol)>,
    /// Exported type/record/opaque/contract declarations `(exported_name, local_name)`.
    /// `Some` when `@pub` encapsulation is active (file modules or inline `module`
    /// blocks using `@pub`); `None` for internal open compilation units.
    #[allow(clippy::box_collection)] // Keeps `ScopedModule` compact when `None`.
    pub type_exports: Option<Box<Vec<(String, String)>>>,
}

/// How a hoisted `handle` arm matches a raised effect, condition, or warning.
#[derive(Debug, Clone, PartialEq)]
pub enum HandleArmMatch<T> {
    /// Lexical algebraic effect binding (e.g. `Ask`, `m1.Read`), matched by
    /// generative `EffectId`.
    Effect(T),
    /// Condition arm (`| raise <pat> [if <guard>] -> <body>`) matching any
    /// raised condition payload against `pattern`.
    Raise,
    /// Advisory warning arm (`| warn <pat> [if <guard>] -> <body>`) matching
    /// any warning payload against `pattern`.
    Warn,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ScopedHandleArm<T> {
    pub matcher: HandleArmMatch<T>,
    pub pattern: Spanned<Pattern<UniqueSymbol>>,
    pub guard: Option<T>,
    pub body: T,
}

/// Hoisted `handle` expression lowered into a scoped body thunk and a scoped
/// `(raised_eff, payload, cap_record, internal_decline)` dispatch closure.
#[derive(Debug, Clone, PartialEq)]
pub struct ScopedHandle<T> {
    pub body: Box<T>,
    pub body_scope: Scope,
    pub arms: Vec<ScopedHandleArm<T>>,
    pub dispatch_scope: Scope,
    pub raised_eff_sym: UniqueSymbol,
    pub payload_sym: UniqueSymbol,
    /// Optional explicit capability record (`k`) bound by `with k`.
    pub cap_sym: Option<UniqueSymbol>,
    /// Hidden internal decline function used when no handler arm matches.
    pub decline_sym: UniqueSymbol,
}

/// Hoisted `restart` expression lowered into a scoped body thunk and a scoped
/// `(restart_name, restart_arg)` recovery dispatch closure.
#[derive(Debug, Clone, PartialEq)]
pub struct ScopedRestart<T> {
    pub body: Box<T>,
    pub body_scope: Scope,
    pub arms: Vec<RestartArm<T, UniqueSymbol>>,
    pub dispatch_scope: Scope,
    pub name_sym: UniqueSymbol,
    pub arg_sym: UniqueSymbol,
}

#[derive(Debug, Clone, PartialEq)]
#[allow(clippy::upper_case_acronyms)]
pub enum SST {
    Base(Base<Spanned<SST>, UniqueSymbol>),
    ScopedLambda(Box<ScopedLambda<Spanned<SST>>>),
    ScopedModule(Box<ScopedModule<Spanned<SST>>>),
    ScopedHandle(Box<ScopedHandle<Spanned<SST>>>),
    ScopedRestart(Box<ScopedRestart<Spanned<SST>>>),
    ScopedDefer(Box<ScopedLambda<Spanned<SST>>>),
}

/// Owned decomposition of [`SST`] so callers can move out by value while [`SST`]
/// implements iterative [`Drop`].
#[derive(Debug)]
pub enum SstParts {
    Base(Base<Spanned<SST>, UniqueSymbol>),
    ScopedLambda(Box<ScopedLambda<Spanned<SST>>>),
    ScopedModule(Box<ScopedModule<Spanned<SST>>>),
    ScopedHandle(Box<ScopedHandle<Spanned<SST>>>),
    ScopedRestart(Box<ScopedRestart<Spanned<SST>>>),
    ScopedDefer(Box<ScopedLambda<Spanned<SST>>>),
}

impl SST {
    #[inline]
    pub fn into_parts(mut self) -> SstParts {
        match &mut self {
            SST::Base(b) => SstParts::Base(core::mem::replace(b, Base::Wildcard)),
            SST::ScopedLambda(sl) => {
                let empty_span = sl.arg.span.clone();
                let dummy = Box::new(ScopedLambda::new(
                    Spanned::new(Pattern::Wildcard, empty_span.clone()),
                    Spanned::new(SST::Base(Base::Wildcard), empty_span),
                    Scope::new(),
                ));
                SstParts::ScopedLambda(core::mem::replace(sl, dummy))
            }
            SST::ScopedModule(sm) => {
                let empty_span = sm.body.span.clone();
                let dummy = Box::new(ScopedModule {
                    body: Box::new(Spanned::new(SST::Base(Base::Wildcard), empty_span)),
                    scope: Scope::new(),
                    exports: Vec::new(),
                    type_exports: None,
                });
                SstParts::ScopedModule(core::mem::replace(sm, dummy))
            }
            SST::ScopedHandle(sh) => {
                let empty_span = sh.body.span.clone();
                let dummy = Box::new(ScopedHandle {
                    body: Box::new(Spanned::new(SST::Base(Base::Wildcard), empty_span)),
                    body_scope: Scope::new(),
                    arms: Vec::new(),
                    dispatch_scope: Scope::new(),
                    raised_eff_sym: sh.raised_eff_sym,
                    payload_sym: sh.payload_sym,
                    cap_sym: None,
                    decline_sym: sh.decline_sym,
                });
                SstParts::ScopedHandle(core::mem::replace(sh, dummy))
            }
            SST::ScopedRestart(sr) => {
                let empty_span = sr.body.span.clone();
                let dummy = Box::new(ScopedRestart {
                    body: Box::new(Spanned::new(SST::Base(Base::Wildcard), empty_span)),
                    body_scope: Scope::new(),
                    arms: Vec::new(),
                    dispatch_scope: Scope::new(),
                    name_sym: sr.name_sym,
                    arg_sym: sr.arg_sym,
                });
                SstParts::ScopedRestart(core::mem::replace(sr, dummy))
            }
            SST::ScopedDefer(sd) => {
                let empty_span = sd.arg.span.clone();
                let dummy = Box::new(ScopedLambda::new(
                    Spanned::new(Pattern::Wildcard, empty_span.clone()),
                    Spanned::new(SST::Base(Base::Wildcard), empty_span),
                    Scope::new(),
                ));
                SstParts::ScopedDefer(core::mem::replace(sd, dummy))
            }
        }
    }

    #[inline]
    fn is_drop_leaf(&self) -> bool {
        matches!(
            self,
            SST::Base(
                Base::Wildcard
                    | Base::Symbol(_)
                    | Base::Label(_, _)
                    | Base::Lit(_)
                    | Base::Use(_)
                    | Base::Pub(_)
                    | Base::Effect(_, _)
                    | Base::EffectAlias(_, _)
                    | Base::Builtin(_)
                    | Base::Trait(_)
            )
        )
    }

    fn drain_children(&mut self, stack: &mut Vec<SST>) {
        match self {
            SST::Base(b) => drain_base_children(b, stack),
            SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
                let body = core::mem::replace(&mut sl.body.item, SST::Base(Base::Wildcard));
                if !body.is_drop_leaf() {
                    stack.push(body);
                }
            }
            SST::ScopedModule(sm) => {
                let body = core::mem::replace(&mut sm.body.item, SST::Base(Base::Wildcard));
                if !body.is_drop_leaf() {
                    stack.push(body);
                }
            }
            SST::ScopedHandle(sh) => {
                let body = core::mem::replace(&mut sh.body.item, SST::Base(Base::Wildcard));
                if !body.is_drop_leaf() {
                    stack.push(body);
                }
                for arm in core::mem::take(&mut sh.arms) {
                    if let HandleArmMatch::Effect(e) = arm.matcher {
                        if !e.item.is_drop_leaf() {
                            stack.push(e.item);
                        }
                    }
                    if let Some(g) = arm.guard {
                        if !g.item.is_drop_leaf() {
                            stack.push(g.item);
                        }
                    }
                    if !arm.body.item.is_drop_leaf() {
                        stack.push(arm.body.item);
                    }
                }
            }
            SST::ScopedRestart(sr) => {
                let body = core::mem::replace(&mut sr.body.item, SST::Base(Base::Wildcard));
                if !body.is_drop_leaf() {
                    stack.push(body);
                }
                for arm in core::mem::take(&mut sr.arms) {
                    if !arm.body.item.is_drop_leaf() {
                        stack.push(arm.body.item);
                    }
                }
            }
        }
    }
}

impl Drop for SST {
    fn drop(&mut self) {
        if self.is_drop_leaf() {
            return;
        }
        let mut stack: Vec<SST> = Vec::new();
        self.drain_children(&mut stack);
        while let Some(mut cur) = stack.pop() {
            if !cur.is_drop_leaf() {
                cur.drain_children(&mut stack);
            }
        }
    }
}

// Keep `SST` compact so deep compiler walks stay well within default thread
// stacks and fit cleanly in CPU cache (boxing the rare `Scope` and heavy forms).
const _: () = assert!(core::mem::size_of::<SST>() <= 64);
