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
    common::{lit::Lit, span::{Span, Spanned}},
    construct::{
        scope::Scope,
        symbol::{SharedSymbol, UniqueSymbol},
        token::ResIden,
    },
};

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
    /// Structural record destructuring pattern (`{ x: a, y: b }`).
    Record(Vec<(String, Spanned<Self>)>),
    Chain(Vec<Spanned<Self>>),
}

impl<S> Pattern<S> {
    pub fn label(name: String, pattern: Spanned<Self>) -> Self {
        Pattern::Label(name, Box::new(pattern))
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm<T, S> {
    pub pattern: Spanned<Pattern<S>>,
    pub body: T,
}

/// A single arm inside `handle <expr> { | <effect> <pattern> -> <body> }`.
#[derive(Debug, Clone, PartialEq)]
pub struct HandleArm<T, S> {
    pub effect: T,
    pub pattern: Spanned<Pattern<S>>,
    pub body: T,
}

/// Lexically-bound capabilities injected into every `handle` arm body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HandleCapabilities<S> {
    pub resume: S,
    pub invoke_restart: S,
    pub has_restart: S,
    pub available_restarts: S,
    pub decline: S,
}

/// A single recovery arm inside `restart <expr> { | <name> <pattern> -> <body> }`.
#[derive(Debug, Clone, PartialEq)]
pub struct RestartArm<T, S> {
    pub name: String,
    pub pattern: Spanned<Pattern<S>>,
    pub body: T,
}

/// What bindings a `use` import brings into the current lexical scope.
#[derive(Debug, Clone, PartialEq)]
pub enum UseItems<S> {
    /// `use path.{..}` — import every exported binding of a statically known module.
    Wildcard,
    /// `use path.{a, b: alias}` or `use path.a` — import specific fields
    /// `(source_field_name, local_binding_symbol)`.
    Named(Vec<(String, Spanned<S>)>),
}

/// A module/record import declaration such as `use math.{pi, square: sq}`,
/// `use math.square`, or `use math.{..}`.
#[derive(Debug, Clone, PartialEq)]
pub struct UseImport<S> {
    pub root_name: String,
    pub root: Spanned<S>,
    pub path: Vec<Spanned<String>>,
    pub items: UseItems<S>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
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
    Field(Box<T>, String),
    Module(Box<T>),
    Use(UseImport<S>),

    Block(Vec<T>),
    Call(Box<T>, Box<T>), // fun, arg
    /// Immutable lexical binding (`pattern = expr`), always creating a fresh
    /// local binding in the current scope.
    Assign(Spanned<Pattern<S>>, Box<T>),
    /// Explicitly mutable lexical binding (`mut pattern = expr`).
    DeclareMut(Spanned<Pattern<S>>, Box<T>),
    /// Explicit mutation (`pattern := expr`) of an existing `mut` binding.
    MutAssign(Spanned<Pattern<S>>, Box<T>),
    BinOp(BinOp, Box<T>, Box<T>),
    UnaryOp(UnaryOp, Box<T>),
    If(Box<T>, Box<T>, Box<T>), // cond, then, else
    Match(Box<T>, Vec<MatchArm<T, S>>),
    Effect(S, String),
    /// `raise <expr>` — signal a serious/fatal condition.
    Raise(Box<T>),
    /// `warn <expr>` — signal a non-fatal advisory warning.
    Warn(Box<T>),
    /// `restart <body> { | <name> <pat> -> <recovery> }` — install named
    /// recovery strategies on the live stack.
    Restart {
        body: Box<T>,
        arms: Vec<RestartArm<T, S>>,
    },
    /// `handle <body> { | <eff> <pat> -> <arm_body> }` carrying the interned
    /// capability symbols (`resume`, `invoke-restart`, `has-restart`,
    /// `available-restarts`, `decline`) so `Hoister` binds them lexically.
    Handle {
        body: Box<T>,
        arms: Vec<HandleArm<T, S>>,
        caps: HandleCapabilities<S>,
    },
}

impl<T, S> Base<T, S> {
    pub fn call(fun: T, arg: T) -> Self {
        Base::Call(Box::new(fun), Box::new(arg))
    }

    pub fn assign(pat: Spanned<Pattern<S>>, expr: T) -> Self {
        Base::Assign(pat, Box::new(expr))
    }

    pub fn declare_mut(pat: Spanned<Pattern<S>>, expr: T) -> Self {
        Base::DeclareMut(pat, Box::new(expr))
    }

    pub fn mut_assign(pat: Spanned<Pattern<S>>, expr: T) -> Self {
        Base::MutAssign(pat, Box::new(expr))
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
        Base::Module(Box::new(module))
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
    Spread(Box<T>),        // `..rest` inside list patterns
    Is(Box<T>, Box<T>),    // expr, type
    Comp(Box<T>, Box<T>),  // arg, function
    Field(Box<T>, Box<T>), // struct, field
}

impl<T> Sugar<T> {
    pub fn group(tree: T) -> Self {
        Sugar::Group(Box::new(tree))
    }

    pub fn is(expr: T, ty: T) -> Self {
        Sugar::Is(Box::new(expr), Box::new(ty))
    }

    pub fn comp(arg: T, fun: T) -> Self {
        Sugar::Comp(Box::new(arg), Box::new(fun))
    }

    pub fn field(record: T, name: T) -> Self {
        Sugar::Field(Box::new(record), Box::new(name))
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
pub enum AST {
    Base(Base<Spanned<AST>, SharedSymbol>),
    Sugar(Sugar<Spanned<AST>>),
    Lambda(Lambda<Spanned<AST>>),
}

impl Pattern<SharedSymbol> {
    /// Converts a spanned [`AST`] expression into a spanned [`Pattern`].
    ///
    /// Patterns mirror the expressions that construct values:
    /// - `_` becomes [`Pattern::Wildcard`].
    /// - Bare labels like `None` match unit-tagged labels (`Label("None", Lit(Unit))`).
    /// - Applied labels like `Banana color` or `Some (a, b)` destructure
    ///   `Data::Label(name, inner)` and recursively match `inner`.
    /// - Negative numeric literals like `-1` or `-2.5` fold directly into
    ///   [`Pattern::Lit`] so they can appear in `match` arms.
    pub fn try_from_spanned(
        ast: Spanned<AST>,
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
                _ => {
                    return Err((
                        "Only numeric literals can be negated inside a pattern".into(),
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
                    patterns.push(Pattern::try_from_spanned(elem)?);
                }
                Pattern::Tuple(patterns)
            }
            AST::Base(Base::List(elems)) => {
                let mut head = Vec::new();
                let mut rest = None;
                let total = elems.len();
                for (idx, elem) in elems.into_iter().enumerate() {
                    if let AST::Sugar(Sugar::Spread(inner)) = elem.item {
                        if idx + 1 != total {
                            return Err((
                                "Spread pattern `..rest` must be the last element of a list pattern"
                                    .into(),
                                elem.span,
                            ));
                        }
                        rest = Some(Box::new(Pattern::try_from_spanned(*inner)?));
                    } else {
                        head.push(Pattern::try_from_spanned(elem)?);
                    }
                }
                Pattern::List { head, rest }
            }
            AST::Base(Base::Record(fields)) => {
                let mut pats = Vec::with_capacity(fields.len());
                for (name, val) in fields {
                    pats.push((name, Pattern::try_from_spanned(val)?));
                }
                Pattern::Record(pats)
            }
            AST::Sugar(Sugar::Form(mut form)) => {
                // Label application pattern: `Banana color`, `Some (a, b)`, `Some Ok x`.
                if form.len() >= 2 && matches!(form[0].item, AST::Base(Base::Label(_, _))) {
                    let head = form.remove(0);
                    let name = match head.item {
                        AST::Base(Base::Label(_, name)) => name,
                        _ => unreachable!(),
                    };
                    let rest = if form.len() == 1 {
                        form.pop().unwrap()
                    } else {
                        let rest_span = Spanned::build(&form).unwrap();
                        Spanned::new(AST::Sugar(Sugar::Form(form)), rest_span)
                    };
                    let inner = Pattern::try_from_spanned(rest)?;
                    Pattern::Label(name, Box::new(inner))
                } else {
                    return Err((
                        "Chained patterns like `a b` are not yet supported; use tuples `(a, b)` or curried lambdas `a -> b -> ...`"
                            .into(),
                        span,
                    ));
                }
            }
            AST::Sugar(Sugar::Group(e)) => return Pattern::try_from_spanned(*e),
            _ => return Err(("Unexpected construct inside pattern".into(), span)),
        };

        Ok(Spanned::new(pattern, span))
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum CST {
    Base(Base<Spanned<CST>, SharedSymbol>),
    Lambda(Lambda<Spanned<CST>>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct ScopedLambda<T> {
    pub arg: Spanned<Pattern<UniqueSymbol>>,
    pub body: Box<T>,
    pub scope: Scope,
}

impl<T> ScopedLambda<T> {
    pub fn new(arg: Spanned<Pattern<UniqueSymbol>>, tree: T, scope: Scope) -> Self {
        ScopedLambda {
            arg,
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
}

/// How a hoisted `handle` arm matches a raised effect or condition.
#[derive(Debug, Clone, PartialEq)]
pub enum HandleArmMatch<T> {
    /// Lexical algebraic effect binding (e.g. `Ask`, `m1.Read`), matched by
    /// generative `EffectId`.
    Effect(T),
    /// Unbound nominal label (e.g. `Zero-Div`, `Malformed-Entry`), matched
    /// against the built-in Condition/Warning protocol and unwrapped as
    /// `Pattern::Label(name, inner)`.
    ConditionLabel(String),
    /// Catch-all `Condition` arm matching any condition or warning value.
    AnyCondition,
    /// Catch-all `Warning` arm matching only advisory warnings (`warn`).
    AnyWarning,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ScopedHandleArm<T> {
    pub matcher: HandleArmMatch<T>,
    pub pattern: Spanned<Pattern<UniqueSymbol>>,
    pub body: T,
}

/// Hoisted `handle` expression lowered into a scoped body thunk and a scoped
/// `(raised_eff, payload, resume, invoke-restart, has-restart, available-restarts, decline)`
/// dispatch closure.
#[derive(Debug, Clone, PartialEq)]
pub struct ScopedHandle<T> {
    pub body: Box<T>,
    pub body_scope: Scope,
    pub arms: Vec<ScopedHandleArm<T>>,
    pub dispatch_scope: Scope,
    pub raised_eff_sym: UniqueSymbol,
    pub payload_sym: UniqueSymbol,
    pub caps: HandleCapabilities<UniqueSymbol>,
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
pub enum SST {
    Base(Base<Spanned<SST>, UniqueSymbol>),
    ScopedLambda(ScopedLambda<Spanned<SST>>),
    ScopedModule(ScopedModule<Spanned<SST>>),
    ScopedHandle(ScopedHandle<Spanned<SST>>),
    ScopedRestart(ScopedRestart<Spanned<SST>>),
}
