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
    /// e.g. `Json`, `Tree Int`, `Either Int String`.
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
    /// Explicit set-theoretic union type annotation (`Int | String`, `[|] Int String`).
    Union(Vec<Spanned<TypeExpr>>),
    /// Explicit set-theoretic intersection type annotation (`String & not "a"`,
    /// `[&] ("a" -> True) ((String & not "a") -> False)`).
    Intersection(Vec<Spanned<TypeExpr>>),
    /// Qualified trait and/or record-field constraint annotation
    /// (`Describe a => a -> String`, `r has { val :: a } => r -> r`,
    /// `(Describe a, r has { val :: a }) => r -> String`).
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

/// A single single-parameter trait constraint (`Describe a` or `Render a can e`)
/// appearing in a constrained `impl` header (`where` / `=>`) or qualified type annotation.
/// A single static trait constraint (`Describe a`, `Render a can e`,
/// or multi-parameter `Accepts pat val can e`).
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
    /// Type alias (`type Point = { x :: Int, y :: Int }`, or opaque alias inside `mod`).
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
    /// Declared nominal record (`[opaque] record Server-Cfg [a ...] = { host :: String, port :: Int } [where ...]`).
    Record {
        fields: Vec<(String, Spanned<TypeExpr>)>,
        contract: Option<Box<RecordContract<T, S>>>,
    },
}

/// Surface & IR representation of a named type declaration (`type Tree a = ...`,
/// `opaque type User-Id = ...`, or `type Port = Int where ...`).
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
/// (`trait Describe a = do ... end`, `trait Render a can e = do ... end`,
/// or `trait Accepts pat val can e = do ... end`).
#[derive(Debug, Clone, PartialEq)]
pub struct TraitDecl<S> {
    pub name: String,
    pub sym: Spanned<S>,
    pub params: Vec<(SharedSymbol, String)>,
    pub effect_param: Option<(SharedSymbol, String)>,
    pub methods: Vec<TraitMethodSig<S>>,
}

/// A static trait implementation (`impl Trait for Target [can Eff] [where Constraints] { ... }`),
/// elaborated at compile time into a pure lexical record-of-functions dictionary.
#[derive(Debug, Clone, PartialEq)]
pub struct ImplDecl<T, S> {
    pub constraints: Vec<TraitConstraint>,
    pub trait_name: String,
    pub trait_span: Span,
    pub target: Spanned<TypeExpr>,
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
    /// Inline `mod do ... end`: private by default (requiring `@pub { ... }` or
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

/// Prefix type reduction operator (`[&]` intersection or `[|]` union).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TypeReduceOp {
    Intersection,
    Union,
}

impl TypeReduceOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            TypeReduceOp::Intersection => "[&]",
            TypeReduceOp::Union => "[|]",
        }
    }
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
    /// Functional record update (`{ ..base, k1 = v1, ... }`, copy-on-write,
    /// vaporized in-place when `base` is at its static last use).
    RecordUpdate(Box<T>, Vec<(String, T)>),
    /// Declared nominal record update (`Server-Cfg { ..base, port = 443 }`).
    NominalRecordUpdate(String, Box<T>, Vec<(String, T)>),
    Field(Box<T>, String),
    /// `mod do ... end` (`PublicByDefault`) or a compiled file module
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
    TypeUnion(Box<T>, Box<T>), // `A | B` in type annotation position
    TypeIntersection(Box<T>, Box<T>), // `A & B` in type annotation position
    TypeNot(Box<T>), // `not A` in type annotation position
    TypeReduce(TypeReduceOp), // `[&]` or `[|]` prefix reduction in type position
    TypeConstrained(Box<T>, Box<T>), // `Trait a => Ty` or `r has { f :: T } => Ty` in type annotation position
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
        let Spanned { item, span } = ast;
        let pattern = match item {
            AST::Base(Base::Wildcard) => Pattern::Wildcard,
            AST::Base(Base::Symbol(s)) => Pattern::Symbol(s),
            AST::Base(Base::Lit(d)) => Pattern::Lit(d),
            AST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => match inner.item {
                AST::Base(Base::Lit(Lit::Integer(n))) => {
                    let neg = n
                        .checked_neg()
                        .ok_or_else(|| ("Integer literal overflow in pattern".into(), span.clone()))?;
                    Pattern::Lit(Lit::Integer(neg))
                }
                AST::Base(Base::Lit(Lit::Float(f))) => Pattern::Lit(Lit::Float(-f)),
                AST::Base(Base::Lit(Lit::Rat(r))) => {
                    let neg = r
                        .checked_neg()
                        .ok_or_else(|| ("Rational literal overflow in pattern".into(), span.clone()))?;
                    Pattern::Lit(Lit::rat(neg))
                }
                AST::Base(Base::Lit(Lit::Decimal(pair))) => {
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
            AST::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => match inner.item {
                AST::Base(Base::Lit(
                    lit @ (Lit::Integer(_) | Lit::Float(_) | Lit::Rat(_) | Lit::Decimal(_)),
                )) => Pattern::Lit(lit),
                _ => {
                    return Err((
                        "Unary `+` inside a pattern is only valid on numeric literals".into(),
                        span,
                    ))
                }
            },
            AST::Base(Base::Label(_, name)) => Pattern::Label(
                name,
                Box::new(Spanned::new(Pattern::Lit(Lit::Unit), span.clone())),
            ),
            AST::Base(Base::Tuple(t)) => {
                let mut patterns = Vec::with_capacity(t.len());
                for elem in t {
                    patterns.push(Pattern::try_from_spanned_with(elem, resolve_name)?);
                }
                Pattern::Tuple(patterns)
            }
            AST::Base(Base::List(elems)) => {
                let mut head = Vec::new();
                let mut rest = None;
                let total = elems.len();
                for (idx, elem) in elems.into_iter().enumerate() {
                    if let AST::Sugar(Sugar::Spread(inner_opt)) = elem.item {
                        if idx + 1 != total {
                            return Err((
                                "Spread pattern `..rest` must be the last element of a list pattern"
                                    .into(),
                                elem.span,
                            ));
                        }
                        let rest_pat = match inner_opt {
                            Some(inner) => Pattern::try_from_spanned_with(*inner, resolve_name)?,
                            None => Spanned::new(Pattern::Wildcard, elem.span),
                        };
                        rest = Some(Box::new(rest_pat));
                    } else {
                        head.push(Pattern::try_from_spanned_with(elem, resolve_name)?);
                    }
                }
                Pattern::List { head, rest }
            }
            AST::Base(Base::Record(fields)) => {
                let mut pats = Vec::with_capacity(fields.len());
                for (name, val) in fields {
                    pats.push((name, Pattern::try_from_spanned_with(val, resolve_name)?));
                }
                Pattern::Record {
                    name: None,
                    fields: pats,
                    open: false,
                }
            }
            AST::Base(Base::NominalRecord(rec_name, fields)) => {
                let mut pats = Vec::with_capacity(fields.len());
                for (fname, val) in fields {
                    pats.push((fname, Pattern::try_from_spanned_with(val, resolve_name)?));
                }
                Pattern::Record {
                    name: Some(rec_name),
                    fields: pats,
                    open: false,
                }
            }
            AST::Sugar(Sugar::OpenRecord(fields)) => {
                let mut pats = Vec::with_capacity(fields.len());
                for (name, val) in fields {
                    pats.push((name, Pattern::try_from_spanned_with(val, resolve_name)?));
                }
                Pattern::Record {
                    name: None,
                    fields: pats,
                    open: true,
                }
            }
            AST::Sugar(Sugar::NominalOpenRecord(rec_name, fields)) => {
                let mut pats = Vec::with_capacity(fields.len());
                for (fname, val) in fields {
                    pats.push((fname, Pattern::try_from_spanned_with(val, resolve_name)?));
                }
                Pattern::Record {
                    name: Some(rec_name),
                    fields: pats,
                    open: true,
                }
            }
            AST::Base(Base::RecordUpdate(_, _) | Base::NominalRecordUpdate(_, _, _)) => {
                return Err((
                    "Record spread `..base` is only valid in expressions; use `Name { field, .. }` to ignore remaining fields in patterns"
                        .into(),
                    span,
                ));
            }
            AST::Base(Base::Call(inner, _))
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
            AST::Base(Base::Block(exprs)) if !exprs.is_empty() => {
                // Shorthand record-pattern punning: `{ target, amount }` or `{ target }`.
                // Blocks are never otherwise valid patterns, so bare identifiers inside
                // `{ ... }` in pattern position unambiguously desugar to `{ k = k }`.
                let mut pats = Vec::new();
                for expr in exprs {
                    let items = match expr.item {
                        AST::Base(Base::Tuple(elems)) => elems,
                        other => vec![Spanned::new(other, expr.span)],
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
            AST::Sugar(Sugar::Form(form)) => {
                // Label application pattern: `Banana color`, `Some (a, b)`, `Some Ok x`.
                if form.len() >= 2 && matches!(form[0].item, AST::Base(Base::Label(_, _))) {
                    let mut iter = form.into_iter();
                    let Some(head) = iter.next() else {
                        unreachable!("checked form.len() >= 2");
                    };
                    let name = match head.item {
                        AST::Base(Base::Label(_, name)) => name,
                        _ => unreachable!("checked form[0] is Base::Label"),
                    };
                    let rest = if iter.len() == 1 {
                        iter.next().expect("checked iter.len() == 1")
                    } else {
                        let tail: Vec<_> = iter.collect();
                        let rest_span = Spanned::build(&tail)
                            .expect("non-empty form tail has a combined span");
                        Spanned::new(AST::Sugar(Sugar::Form(tail)), rest_span)
                    };
                    let inner = Pattern::try_from_spanned_with(rest, resolve_name)?;
                    Pattern::Label(name, Box::new(inner))
                } else {
                    return Err((
                        "Chained patterns like `a b` are only valid as curried lambda parameters (`a b -> ...`); use tuples `(a, b)` in match/binding patterns"
                            .into(),
                        span,
                    ));
                }
            }
            AST::Sugar(Sugar::Group(e)) => {
                return Pattern::try_from_spanned_with(*e, resolve_name);
            }
            AST::Sugar(Sugar::Is(lhs, rhs)) => {
                let pat = Pattern::try_from_spanned_with(*lhs, resolve_name)?;
                let ty = TypeExpr::try_from_ast(*rhs)?;
                Pattern::Typed(Box::new(pat), Box::new(ty))
            }
            AST::Sugar(Sugar::As(pat_ast, alias_ast)) => {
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
                let inner = Pattern::try_from_spanned_with(*pat_ast, resolve_name)?;
                Pattern::As(Spanned::new(alias_sym, alias_ast.span), Box::new(inner))
            }
            _ => return Err(("Unexpected construct inside pattern".into(), span)),
        };

        Ok(Spanned::new(pattern, span))
    }
}

impl TypeExpr {
    /// Parses a surface [`AST`] node in type position (the RHS of `:`) into a
    /// structured [`TypeExpr`].
    pub fn try_from_ast(ast: Spanned<AST>) -> Result<Spanned<TypeExpr>, (String, Span)> {
        let Spanned { item, span } = ast;
        let ty = match item {
            AST::Sugar(Sugar::Group(inner)) => return TypeExpr::try_from_ast(*inner),
            AST::Base(Base::Lit(Lit::Unit)) => TypeExpr::Unit,
            AST::Base(Base::Lit(Lit::Boolean(b))) => TypeExpr::LitBool(b),
            AST::Base(Base::Lit(Lit::Integer(n))) => TypeExpr::LitInt(n),
            AST::Base(Base::Lit(Lit::String(s))) => TypeExpr::LitString(s),
            AST::Base(Base::Lit(Lit::Keyword(k))) => TypeExpr::LitKeyword(k),
            AST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => match inner.item {
                AST::Base(Base::Lit(Lit::Integer(n))) => {
                    let Some(neg) = n.checked_neg() else {
                        return Err((
                            "Negative integer singleton type overflows i64".into(),
                            span,
                        ));
                    };
                    TypeExpr::LitInt(neg)
                }
                _ => {
                    return Err((
                        "Unary `-` in type annotations is only valid on integer literal singletons (e.g. `-1`)"
                            .into(),
                        span,
                    ))
                }
            },
            AST::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => match inner.item {
                AST::Base(Base::Lit(Lit::Integer(n))) => TypeExpr::LitInt(n),
                _ => {
                    return Err((
                        "Unary `+` in type annotations is only valid on integer literal singletons (e.g. `+1`)"
                            .into(),
                        span,
                    ))
                }
            },
            AST::Base(Base::Wildcard) => TypeExpr::Wildcard,
            AST::Base(Base::Symbol(sym)) => TypeExpr::Var(sym),
            AST::Base(Base::Label(_, name)) => match name.as_str() {
                "Int" => TypeExpr::Int,
                "Float" => TypeExpr::Float,
                "Bool" => TypeExpr::Bool,
                "String" => TypeExpr::String,
                "Never" => TypeExpr::Never,
                _ => TypeExpr::Named(name, Vec::new()),
            },
            AST::Sugar(Sugar::TypeReduce(op)) => {
                let op_str = op.as_str();
                return Err((
                    format!(
                        "Type reduction `{}` requires at least one operand type (e.g. `{} (Int -> Bool) (String -> Bool)`)",
                        op_str, op_str
                    ),
                    span,
                ));
            }
            AST::Sugar(Sugar::Form(items)) => {
                let mut iter = items.into_iter();
                let Some(head) = iter.next() else {
                    return Err(("Empty type application".into(), span));
                };
                match head.item {
                    AST::Base(Base::Label(_, name)) => {
                        let mut args = Vec::with_capacity(iter.len());
                        for item in iter {
                            args.push(TypeExpr::try_from_ast(item)?);
                        }
                        TypeExpr::Named(name, args)
                    }
                    AST::Sugar(Sugar::TypeReduce(op)) => {
                        if iter.len() == 0 {
                            return Err((
                                format!(
                                    "Type reduction `{}` requires at least one operand type",
                                    op.as_str()
                                ),
                                head.span,
                            ));
                        }
                        let mut args = Vec::with_capacity(iter.len());
                        for item in iter {
                            args.push(TypeExpr::try_from_ast(item)?);
                        }
                        if args.len() == 1 {
                            if let Some(single) = args.pop() {
                                return Ok(single);
                            }
                        }
                        match op {
                            TypeReduceOp::Intersection => TypeExpr::Intersection(args),
                            TypeReduceOp::Union => TypeExpr::Union(args),
                        }
                    }
                    _ => {
                        return Err((
                            "Type application must start with a capitalized type name (e.g. `Tree Int`) or reduction operator (`[&]`, `[|]`)"
                                .into(),
                            head.span,
                        ))
                    }
                }
            }
            AST::Base(Base::Tuple(elems)) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(TypeExpr::try_from_ast(elem)?);
                }
                TypeExpr::Tuple(out)
            }
            AST::Base(Base::List(mut elems)) => {
                if elems.len() != 1 {
                    return Err((
                        "List type annotation must have exactly one element type, e.g. `[Int]`"
                            .into(),
                        span,
                    ));
                }
                let inner = TypeExpr::try_from_ast(elems.pop().unwrap())?;
                TypeExpr::List(Box::new(inner))
            }
            AST::Base(Base::Record(fields)) => {
                let mut out = Vec::with_capacity(fields.len());
                for (name, val) in fields {
                    out.push((name, TypeExpr::try_from_ast(val)?));
                }
                TypeExpr::Record {
                    fields: out,
                    open: false,
                }
            }
            AST::Sugar(Sugar::As(_, _)) => {
                return Err((
                    "Pattern alias `as` is only valid in destructuring patterns, not in type annotations"
                        .into(),
                    span,
                ))
            }
            AST::Sugar(Sugar::OpenRecord(fields)) => {
                let mut out = Vec::with_capacity(fields.len());
                for (name, val) in fields {
                    out.push((name, TypeExpr::try_from_ast(val)?));
                }
                TypeExpr::Record {
                    fields: out,
                    open: true,
                }
            }
            AST::Lambda(Lambda { arg, body }) => {
                let arg_ty = TypeExpr::try_from_pattern(arg)?;
                // Support both `(() -> Int / Condition)` and `((() -> Int) / Condition)`.
                match body.item {
                    AST::Base(Base::BinOp(BinOp::Div, ret_ast, eff_ast)) => {
                        let ret_ty = TypeExpr::try_from_ast(*ret_ast)?;
                        let effs = parse_effect_list(*eff_ast)?;
                        TypeExpr::Function {
                            arg: Box::new(arg_ty),
                            ret: Box::new(ret_ty),
                            effects: Some(effs),
                        }
                    }
                    other => {
                        let ret_ty = TypeExpr::try_from_ast(Spanned::new(other, body.span))?;
                        TypeExpr::Function {
                            arg: Box::new(arg_ty),
                            ret: Box::new(ret_ty),
                            effects: None,
                        }
                    }
                }
            }
            AST::Sugar(Sugar::Arrow(lhs, body)) => {
                let arg_ty = TypeExpr::try_from_ast(*lhs)?;
                match body.item {
                    AST::Base(Base::BinOp(BinOp::Div, ret_ast, eff_ast)) => {
                        let ret_ty = TypeExpr::try_from_ast(*ret_ast)?;
                        let effs = parse_effect_list(*eff_ast)?;
                        TypeExpr::Function {
                            arg: Box::new(arg_ty),
                            ret: Box::new(ret_ty),
                            effects: Some(effs),
                        }
                    }
                    other => {
                        let ret_ty = TypeExpr::try_from_ast(Spanned::new(other, body.span))?;
                        TypeExpr::Function {
                            arg: Box::new(arg_ty),
                            ret: Box::new(ret_ty),
                            effects: None,
                        }
                    }
                }
            }
            AST::Sugar(Sugar::TypeUnion(lhs, rhs)) => {
                let mut members = Vec::new();
                fn collect_union(
                    node: Spanned<AST>,
                    out: &mut Vec<Spanned<TypeExpr>>,
                ) -> Result<(), (String, Span)> {
                    match node.item {
                        AST::Sugar(Sugar::TypeUnion(l, r)) => {
                            collect_union(*l, out)?;
                            collect_union(*r, out)
                        }
                        _ => {
                            out.push(TypeExpr::try_from_ast(node)?);
                            Ok(())
                        }
                    }
                }
                collect_union(*lhs, &mut members)?;
                collect_union(*rhs, &mut members)?;
                TypeExpr::Union(members)
            }
            AST::Sugar(Sugar::TypeIntersection(lhs, rhs)) => {
                let mut members = Vec::new();
                fn collect_inter(
                    node: Spanned<AST>,
                    out: &mut Vec<Spanned<TypeExpr>>,
                ) -> Result<(), (String, Span)> {
                    match node.item {
                        AST::Sugar(Sugar::TypeIntersection(l, r)) => {
                            collect_inter(*l, out)?;
                            collect_inter(*r, out)
                        }
                        _ => {
                            out.push(TypeExpr::try_from_ast(node)?);
                            Ok(())
                        }
                    }
                }
                collect_inter(*lhs, &mut members)?;
                collect_inter(*rhs, &mut members)?;
                TypeExpr::Intersection(members)
            }
            AST::Sugar(Sugar::TypeNot(inner)) => {
                TypeExpr::Neg(Box::new(TypeExpr::try_from_ast(*inner)?))
            }
            AST::Sugar(Sugar::TypeConstrained(lhs, rhs)) => {
                let (constraints, has_fields) = parse_type_constraints(*lhs)?;
                let body = TypeExpr::try_from_ast(*rhs)?;
                TypeExpr::Constrained {
                    constraints,
                    has_fields,
                    ty: Box::new(body),
                }
            }
            AST::Sugar(Sugar::TypeHasFields(_, _)) => {
                return Err((
                    "Record field constraint `r has { ... }` must appear before `=>` (e.g. `r has { field :: T } => r -> ...`)"
                        .into(),
                    span,
                ))
            }
            AST::Base(Base::BinOp(BinOp::Div, lhs, eff_ast)) => {
                let lhs_ty = TypeExpr::try_from_ast(*lhs)?;
                let effs = parse_effect_list(*eff_ast)?;
                match lhs_ty.item {
                    TypeExpr::Function { arg, ret, .. } => TypeExpr::Function {
                        arg,
                        ret,
                        effects: Some(effs),
                    },
                    _ => {
                        return Err((
                            "Effect clause `can ...` may only annotate a function type (e.g. `Int -> Port can Condition`)"
                                .into(),
                            span,
                        ))
                    }
                }
            }
            _ => {
                return Err((
                    "Invalid type annotation (expected Int, Float, Bool, String, Keyword, (), [T], (A, B), { k :: T }, or A -> B)"
                        .into(),
                    span,
                ))
            }
        };

        Ok(Spanned::new(ty, span))
    }

    fn try_from_pattern(
        pat: Spanned<Pattern<SharedSymbol>>,
    ) -> Result<Spanned<TypeExpr>, (String, Span)> {
        let Spanned { item, span } = pat;
        let ty = match item {
            Pattern::Lit(Lit::Unit) => TypeExpr::Unit,
            Pattern::Lit(Lit::Boolean(b)) => TypeExpr::LitBool(b),
            Pattern::Lit(Lit::Integer(n)) => TypeExpr::LitInt(n),
            Pattern::Lit(Lit::String(s)) => TypeExpr::LitString(s),
            Pattern::Lit(Lit::Keyword(k)) => TypeExpr::LitKeyword(k),
            Pattern::Wildcard => TypeExpr::Wildcard,
            Pattern::Symbol(sym) => TypeExpr::Var(sym),
            Pattern::Label(name, inner) => {
                if matches!(inner.item, Pattern::Lit(Lit::Unit)) {
                    match name.as_str() {
                        "Int" => TypeExpr::Int,
                        "Float" => TypeExpr::Float,
                        "Bool" => TypeExpr::Bool,
                        "String" => TypeExpr::String,
                        _ => TypeExpr::Named(name, Vec::new()),
                    }
                } else {
                    let arg = TypeExpr::try_from_pattern(*inner)?;
                    TypeExpr::Named(name, vec![arg])
                }
            }
            Pattern::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(TypeExpr::try_from_pattern(elem)?);
                }
                TypeExpr::Tuple(out)
            }
            Pattern::List { mut head, rest } if rest.is_none() && head.len() == 1 => {
                let inner = TypeExpr::try_from_pattern(head.pop().unwrap())?;
                TypeExpr::List(Box::new(inner))
            }
            Pattern::Record { fields, .. } => {
                let mut out = Vec::with_capacity(fields.len());
                for (name, sub) in fields {
                    out.push((name, TypeExpr::try_from_pattern(sub)?));
                }
                TypeExpr::Record {
                    fields: out,
                    open: false,
                }
            }
            _ => {
                return Err((
                    "Invalid parameter type inside function type annotation".into(),
                    span,
                ))
            }
        };
        Ok(Spanned::new(ty, span))
    }
}

/// Parses one or more single-parameter trait constraints on the LHS of `=>`,
/// e.g. `Describe a` or `(Describe a, Size b)`.
pub fn parse_trait_constraints(ast: Spanned<AST>) -> Result<Vec<TraitConstraint>, (String, Span)> {
    fn parse_one(node: Spanned<AST>) -> Result<TraitConstraint, (String, Span)> {
        let span = node.span.clone();
        match node.item {
            AST::Sugar(Sugar::Group(inner)) => parse_one(*inner),
            AST::Base(Base::BinOp(BinOp::Div, left, rhs))
                if matches!(rhs.item, AST::Sugar(Sugar::EffectRow(_))) =>
            {
                let eff_row = match rhs.item {
                    AST::Sugar(Sugar::EffectRow(r)) => r,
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
            AST::Sugar(Sugar::Form(items)) if items.len() >= 2 => {
                let mut iter = items.into_iter();
                let Some(head) = iter.next() else {
                    unreachable!("checked items.len() >= 2");
                };
                let trait_name = match head.item {
                    AST::Base(Base::Label(_, name)) => name,
                    _ => {
                        return Err((
                            "Trait constraint must start with a capitalized trait name (e.g. `Describe a`)"
                                .into(),
                            head.span,
                        ))
                    }
                };
                let mut type_vars = Vec::with_capacity(iter.len());
                if iter.len() == 1 {
                    let arg = iter.next().expect("checked iter.len() == 1");
                    match arg.item {
                        AST::Base(Base::Symbol(sym)) => type_vars.push(sym),
                        AST::Base(Base::Tuple(elems)) if !elems.is_empty() => {
                            for el in elems {
                                match el.item {
                                    AST::Base(Base::Symbol(sym)) => type_vars.push(sym),
                                    _ => {
                                        return Err((
                                            "Trait constraint arguments must be lowercase type variables (e.g. `Accepts pat val`)"
                                                .into(),
                                            el.span,
                                        ))
                                    }
                                }
                            }
                        }
                        _ => {
                            return Err((
                                "Trait constraint argument must be a lowercase type variable (e.g. `Describe a`)"
                                    .into(),
                                arg.span,
                            ))
                        }
                    }
                } else {
                    for arg in iter {
                        match arg.item {
                            AST::Base(Base::Symbol(sym)) => type_vars.push(sym),
                            _ => {
                                return Err((
                                    "Trait constraint arguments must be lowercase type variables (e.g. `Accepts pat val`)"
                                        .into(),
                                    arg.span,
                                ))
                            }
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
                "Expected a trait constraint like `Describe a` or `(Describe a, Size b)` before `=>`"
                    .into(),
                span,
            )),
        }
    }

    match ast.item {
        AST::Sugar(Sugar::Group(inner)) => parse_trait_constraints(*inner),
        AST::Base(Base::Tuple(elems)) => {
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
        }
        other => Ok(vec![parse_one(Spanned::new(other, ast.span))?]),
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
        let span = node.span.clone();
        match node.item {
            AST::Sugar(Sugar::Group(inner)) => parse_one(*inner, traits, has_fields),
            AST::Sugar(Sugar::TypeHasFields(lhs, rhs)) => {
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
                let raw_fields = match rhs.item {
                    AST::Base(Base::Record(fs)) | AST::Sugar(Sugar::OpenRecord(fs)) => fs,
                    _ => {
                        return Err((
                            "Expected `{ field :: Type, ... }` after `has` in record field constraint"
                                .into(),
                            rhs.span,
                        ))
                    }
                };
                let mut fields = Vec::with_capacity(raw_fields.len());
                for (name, val_ast) in raw_fields {
                    if fields.iter().any(|(existing, _)| existing == &name) {
                        return Err((
                            format!("Duplicate field `{}` in record field constraint", name),
                            val_ast.span,
                        ));
                    }
                    fields.push((name, TypeExpr::try_from_ast(val_ast)?));
                }
                has_fields.push(HasFieldsConstraint { var, fields, span });
                Ok(())
            }
            other => {
                let parsed = parse_trait_constraints(Spanned::new(other, span))?;
                traits.extend(parsed);
                Ok(())
            }
        }
    }

    let mut traits = Vec::new();
    let mut has_fields = Vec::new();
    match ast.item {
        AST::Sugar(Sugar::Group(inner)) => return parse_type_constraints(*inner),
        AST::Base(Base::Tuple(elems)) => {
            if elems.is_empty() {
                return Err((
                    "Expected at least one constraint before `=>`".into(),
                    ast.span,
                ));
            }
            for elem in elems {
                parse_one(elem, &mut traits, &mut has_fields)?;
            }
        }
        other => parse_one(Spanned::new(other, ast.span), &mut traits, &mut has_fields)?,
    }
    Ok((traits, has_fields))
}

fn parse_effect_list(ast: Spanned<AST>) -> Result<TypeEffectRow, (String, Span)> {
    match ast.item {
        AST::Sugar(Sugar::Group(inner)) => parse_effect_list(*inner),
        AST::Sugar(Sugar::EffectRow(row)) => Ok(row),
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
    /// `Some` when `@pub` encapsulation is active (file modules or inline `mod`
    /// blocks using `@pub`); `None` for legacy inline `mod do ... end` blocks.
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

// Keep `SST` compact so deep compiler walks stay well within default thread
// stacks and fit cleanly in CPU cache (boxing the rare `Scope` and heavy forms).
const _: () = assert!(core::mem::size_of::<SST>() <= 64);
