use core::any::{type_name, Any};

use crate::{
    common::{
        Data, EffectRow, FieldRow, HostFnHandle, HostReturn, Inject, RowVarId, Ty, TyVarId,
    },
    compat::*,
};

/// Converts a 0-to-6-argument Rust closure into a curried first-class
/// KikkoScript [`Data::HostFn`] and its static curried [`Ty`].
///
/// - 0-argument closures (`|| ...`) expose `() -> Ret` and validate `()` at runtime.
/// - 1-argument closures (`|a: A0| ...`, including tuple-taking closures
///   `|(a, b): (A, B)| ...`) expose `A0 -> Ret` directly with zero currying overhead.
/// - Multi-argument closures (`|a: A0, b: A1, ...| ...`, up to 6 arguments)
///   expose right-folded curried arrows `A0 -> A1 -> ... -> Ret`, supporting
///   both partial application (`f a`) and zero-overhead saturated calls (`f a b`).
/// - Closures may return either `Result<R, String>` (fallible) or any concrete
///   infallible [`HostReturn`] type (`i64`, `String`, `Option<T>`, derived
///   `#[derive(Inject)]` structs/enums, etc.).
pub trait IntoHostFn<Args, Ret>: Send + Sync + 'static {
    /// Static KikkoScript [`Ty`] for this callback.
    fn fn_ty() -> Ty;

    /// Wraps `self` into a first-class [`Data::HostFn`] handle.
    fn into_host_fn(self, name: String, is_pure: bool) -> Data;
}

/// Returns the smallest `RowVarId` index strictly greater than every existing
/// row variable occurring in `params` or `ret` (or `0` when none occur), so
/// synthesized curried `Ty::Function` arrows never alias effect rows inside
/// parameter/return types (such as `HostFnHandle`) or with one another.
fn next_fresh_effect_row_id(params: &[Ty], ret: &Ty) -> usize {
    let mut max_id: Option<usize> = None;
    let mut stack: Vec<&Ty> = Vec::with_capacity(params.len().saturating_add(1));
    stack.extend(params.iter());
    stack.push(ret);
    while let Some(ty) = stack.pop() {
        match ty {
            Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                stack.push(inner);
            }
            Ty::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            Ty::EffectHandle { arg, ret, .. } => {
                stack.push(arg);
                stack.push(ret);
            }
            Ty::Function { arg, ret, effect } => {
                stack.push(arg);
                stack.push(ret);
                let mut er = effect;
                while let EffectRow::Extend { tail, .. } = er {
                    er = tail;
                }
                if let EffectRow::Var(RowVarId(id)) = er {
                    max_id = Some(max_id.map_or(*id, |m| m.max(*id)));
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut r = row;
                while let FieldRow::Extend { ty: fty, tail, .. } = r {
                    stack.push(fty);
                    r = tail;
                }
                if let FieldRow::Var(RowVarId(id)) = r {
                    max_id = Some(max_id.map_or(*id, |m| m.max(*id)));
                }
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                stack.extend(xs.iter());
            }
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex
            | Ty::Never
            | Ty::Singleton(_)
            | Ty::Var(_)
            | Ty::Skolem(_, _) => {}
            _ => {}
        }
    }
    max_id.map_or(0, |m| m.saturating_add(1))
}

impl<Ret, F> IntoHostFn<(), Ret> for F
where
    Ret: HostReturn,
    F: Fn() -> Ret + Send + Sync + 'static,
{
    fn fn_ty() -> Ty {
        let ret_ty = <Ret::Output as Inject>::ty();
        let base = next_fresh_effect_row_id(&[], &ret_ty);
        Ty::Function {
            arg: Box::new(Ty::Unit),
            ret: Box::new(ret_ty),
            effect: EffectRow::Var(RowVarId(base)),
        }
    }

    fn into_host_fn(self, name: String, is_pure: bool) -> Data {
        let diag_name = name.clone();
        let body = move |raw: Data| {
            if !matches!(raw, Data::Unit) {
                return Err(format!(
                    "Host function `{}` expected `()` argument, found `{}`",
                    diag_name,
                    raw.kind_name()
                ));
            }
            let ret = self().into_host_result()?;
            Ok(<Ret::Output as Inject>::serialize(ret))
        };
        if is_pure {
            Data::host_fn(name, body)
        } else {
            Data::impure_host_fn(name, body)
        }
    }
}

impl<A0, Ret, F> IntoHostFn<(A0,), Ret> for F
where
    A0: Inject,
    Ret: HostReturn,
    F: Fn(A0) -> Ret + Send + Sync + 'static,
{
    fn fn_ty() -> Ty {
        let arg_ty = A0::ty();
        let ret_ty = <Ret::Output as Inject>::ty();
        let base = next_fresh_effect_row_id(core::slice::from_ref(&arg_ty), &ret_ty);
        Ty::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty),
            effect: EffectRow::Var(RowVarId(base)),
        }
    }

    fn into_host_fn(self, name: String, is_pure: bool) -> Data {
        let diag_name = name.clone();
        let body = move |raw: Data| {
            // Inspect the static type tag in O(1) without cloning `raw` so uniquely
            // owned `Arc` containers move into `A0::deserialize` with zero copies.
            let kind_name = raw.kind_name();
            let arg = A0::deserialize(raw).ok_or_else(|| {
                format!(
                    "Host function `{}` expected Rust `{}` argument, found `{}`",
                    diag_name,
                    type_name::<A0>(),
                    kind_name
                )
            })?;
            let ret = self(arg).into_host_result()?;
            Ok(<Ret::Output as Inject>::serialize(ret))
        };
        if is_pure {
            Data::host_fn(name, body)
        } else {
            Data::impure_host_fn(name, body)
        }
    }
}

macro_rules! impl_curried_host_fn {
    ($arity:literal; $(($idx:literal, $ty:ident, $var:ident)),+ $(,)?) => {
        impl<$($ty,)+ Ret, F> IntoHostFn<($($ty,)+), Ret> for F
        where
            $($ty: Inject,)+
            Ret: HostReturn,
            F: Fn($($ty,)+) -> Ret + Send + Sync + 'static,
        {
            fn fn_ty() -> Ty {
                let param_tys = [$($ty::ty()),+];
                let ret_ty = <Ret::Output as Inject>::ty();
                let base = next_fresh_effect_row_id(&param_tys, &ret_ty);
                let mut acc = ret_ty;
                for (idx, pty) in param_tys.into_iter().enumerate().rev() {
                    acc = Ty::Function {
                        arg: Box::new(pty),
                        ret: Box::new(acc),
                        effect: EffectRow::Var(RowVarId(base.saturating_add(idx))),
                    };
                }
                acc
            }

            fn into_host_fn(self, name: String, is_pure: bool) -> Data {
                let diag_name = name.clone();
                let body = move |args: Vec<Data>| {
                    if args.len() != $arity {
                        return Err(format!(
                            "Host function `{}` expected {} argument(s), found {}",
                            diag_name,
                            $arity,
                            args.len()
                        ));
                    }
                    let mut iter = args.into_iter();
                    $(
                        let raw = iter.next().expect("arity checked");
                        let kind_name = raw.kind_name();
                        let $var = $ty::deserialize(raw).ok_or_else(|| {
                            format!(
                                "Host function `{}` argument #{} expected Rust `{}`, found `{}`",
                                diag_name,
                                $idx + 1,
                                type_name::<$ty>(),
                                kind_name
                            )
                        })?;
                    )+
                    let ret = self($($var,)+).into_host_result()?;
                    Ok(<Ret::Output as Inject>::serialize(ret))
                };
                Data::HostFn(HostFnHandle::new_curried(name, $arity, is_pure, body))
            }
        }
    };
}

impl_curried_host_fn!(2; (0, A0, a0), (1, A1, a1));
impl_curried_host_fn!(3; (0, A0, a0), (1, A1, a1), (2, A2, a2));
impl_curried_host_fn!(4; (0, A0, a0), (1, A1, a1), (2, A2, a2), (3, A3, a3));
impl_curried_host_fn!(5; (0, A0, a0), (1, A1, a1), (2, A2, a2), (3, A3, a3), (4, A4, a4));
impl_curried_host_fn!(6; (0, A0, a0), (1, A1, a1), (2, A2, a2), (3, A3, a3), (4, A4, a4), (5, A5, a5));

/// A named bundle of native Rust functions, typed values, and opaque
/// [`UserDataHandle`](crate::UserDataHandle)s exposed to KikkoScript as a
/// first-class structural module record (`mod-name.fn-name arg`).
#[derive(Debug, Clone)]
pub struct HostModule {
    name: String,
    exports: BTreeMap<String, Data>,
    export_tys: BTreeMap<String, Ty>,
}

impl HostModule {
    /// Creates an empty host module bound under lexical name `name`.
    pub fn new(name: impl Into<String>) -> Self {
        HostModule {
            name: name.into(),
            exports: BTreeMap::new(),
            export_tys: BTreeMap::new(),
        }
    }

    /// Returns the lexical module name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Registers a typed native Rust function on this module (0 to 6 curried
    /// arguments, returning `Result<R, String>` or an infallible [`HostReturn`]).
    ///
    /// # Determinism & Replay Safety
    ///
    /// Like Rust's `unsafe` boundary for memory invariants, `with_fn` is a
    /// **trusted determinism escape hatch**. Closures registered here execute
    /// inline with zero effect suspension and are **invisible** to the effect
    /// type checker and [`EffectTrace`].
    ///
    /// To preserve deterministic execution and [`Host::replay_source`] fidelity,
    /// the caller must guarantee that `func` is referentially transparent
    /// (depends solely on its inputs, with no wall-clock reads, OS entropy,
    /// ambient IO, or observable mutable host state). Any stateful or
    /// nondeterministic capability should instead be registered as an algebraic
    /// effect via [`Host::on_effect`].
    pub fn with_fn<Args, Ret, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: IntoHostFn<Args, Ret>,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        insert_typed_fn(&mut self.exports, &mut self.export_tys, fn_name, qualified, true, func);
        self
    }

    /// Like [`HostModule::with_fn`], explicitly marking the callback as impure
    /// (stateful or non-parallelizable) so `std.par` / `Host::par_call` reject
    /// passing it across parallel worker threads.
    pub fn with_impure_fn<Args, Ret, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: IntoHostFn<Args, Ret>,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        insert_typed_fn(&mut self.exports, &mut self.export_tys, fn_name, qualified, false, func);
        self
    }

    /// Registers a raw `Data -> Result<Data, String>` native Rust function on
    /// this module (useful for variadic callbacks or inspecting `UserData`).
    ///
    /// # Determinism & Replay Safety
    ///
    /// Same trusted escape-hatch contract as [`Host::with_fn`]: `func` runs
    /// outside [`EffectTrace`] and outside static effect rows. Only register
    /// pure, deterministic functions here; route IO, time, entropy, or mutable
    /// host state through [`Host::on_effect`].
    pub fn with_raw_fn<F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> Result<Data, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        insert_raw_fn(&mut self.exports, &mut self.export_tys, fn_name, qualified, true, func);
        self
    }

    /// Like [`HostModule::with_raw_fn`], marking the callback as impure so
    /// `std.par` / `Host::par_call` refuse to invoke it across worker threads.
    pub fn with_impure_raw_fn<F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> Result<Data, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        insert_raw_fn(&mut self.exports, &mut self.export_tys, fn_name, qualified, false, func);
        self
    }

    /// Registers a serialized Rust value on this module.
    pub fn with_value<T: Inject>(mut self, name: impl Into<String>, value: T) -> Self {
        let key = name.into();
        self.exports.insert(key.clone(), T::serialize(value));
        self.export_tys.insert(key, T::ty());
        self
    }

    /// Registers an opaque `Send + Sync` Rust object on this module.
    ///
    /// # Cross-Process Replay Disclaimer
    ///
    /// Opaque `UserData` handles are process-local `Arc<dyn Any>` pointers and
    /// cannot be serialized across OS processes for offline [`EffectTrace`]
    /// replay. Use plain `Data` identifiers if traces must cross process
    /// boundaries.
    pub fn with_user_data<T: Any + Send + Sync + 'static>(
        mut self,
        name: impl Into<String>,
        value: T,
    ) -> Self {
        let key = name.into();
        self.exports.insert(key.clone(), Data::user_data(value));
        self.export_tys
            .insert(key, Ty::Named(String::from("UserData"), Vec::new()));
        self
    }

    /// Consumes this module into `(name, Data::Record(exports))`.
    pub fn into_binding(self) -> (String, Data) {
        (self.name, Data::record(self.exports))
    }

    pub(super) fn into_binding_with_ty(self) -> (String, Data, Ty) {
        let ty = Ty::Record(FieldRow::from_fields(self.export_tys, None));
        (self.name, Data::record(self.exports), ty)
    }
}

pub(super) fn insert_typed_fn<Args, Ret, F>(
    values: &mut BTreeMap<String, Data>,
    tys: &mut BTreeMap<String, Ty>,
    key: String,
    diag_name: String,
    is_pure: bool,
    func: F,
) where
    F: IntoHostFn<Args, Ret>,
{
    let wrapped = func.into_host_fn(diag_name, is_pure);
    values.insert(key.clone(), wrapped);
    tys.insert(key, F::fn_ty());
}

pub(super) fn insert_raw_fn<F>(
    values: &mut BTreeMap<String, Data>,
    tys: &mut BTreeMap<String, Ty>,
    key: String,
    diag_name: String,
    is_pure: bool,
    func: F,
) where
    F: Fn(Data) -> Result<Data, String> + Send + Sync + 'static,
{
    let wrapped = if is_pure {
        Data::host_fn(diag_name, func)
    } else {
        Data::impure_host_fn(diag_name, func)
    };
    values.insert(key.clone(), wrapped);
    tys.insert(
        key,
        Ty::Function {
            arg: Box::new(Ty::Var(TyVarId(0))),
            ret: Box::new(Ty::Var(TyVarId(0))),
            effect: EffectRow::Var(RowVarId(0)),
        },
    );
}

