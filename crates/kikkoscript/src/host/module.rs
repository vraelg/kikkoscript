use core::any::{type_name, Any};

use crate::{
    common::{
        Data,
        Inject,
        EffectRow, FieldRow, RowVarId, Ty, TyVarId,
    },
    compat::*,
};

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

    /// Registers a typed native Rust function on this module.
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
    /// (depends solely on its input `A`, with no wall-clock reads, OS entropy,
    /// ambient IO, or observable mutable host state). Any stateful or
    /// nondeterministic capability should instead be registered as an algebraic
    /// effect via [`Host::on_effect`].
    pub fn with_fn<A, R, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        A: Inject,
        R: Inject,
        F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        insert_typed_fn(&mut self.exports, &mut self.export_tys, fn_name, qualified, true, func);
        self
    }

    /// Like [`HostModule::with_fn`], explicitly marking the callback as impure
    /// (stateful or non-parallelizable) so `std.par` / `Host::par_call` reject
    /// passing it across parallel worker threads.
    pub fn with_impure_fn<A, R, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        A: Inject,
        R: Inject,
        F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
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

pub(super) fn insert_typed_fn<A, R, F>(
    values: &mut BTreeMap<String, Data>,
    tys: &mut BTreeMap<String, Ty>,
    key: String,
    diag_name: String,
    is_pure: bool,
    func: F,
) where
    A: Inject,
    R: Inject,
    F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
{
    let wrapped = wrap_typed_host_fn(diag_name, is_pure, func);
    values.insert(key.clone(), wrapped);
    tys.insert(
        key,
        Ty::Function {
            arg: Box::new(A::ty()),
            ret: Box::new(R::ty()),
            effect: EffectRow::Var(RowVarId(0)),
        },
    );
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

fn wrap_typed_host_fn<A, R, F>(name: String, is_pure: bool, func: F) -> Data
where
    A: Inject,
    R: Inject,
    F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
{
    let diag_name = name.clone();
    let body = move |raw: Data| {
        // Inspect the static type tag in O(1) without cloning `raw` so uniquely
        // owned `Arc` containers move into `A::deserialize` with zero copies.
        let kind_name = raw.kind_name();
        let arg = A::deserialize(raw).ok_or_else(|| {
            format!(
                "Host function `{}` expected Rust `{}` argument, found `{}`",
                diag_name,
                type_name::<A>(),
                kind_name
            )
        })?;
        let ret = func(arg)?;
        Ok(R::serialize(ret))
    };
    if is_pure {
        Data::host_fn(name, body)
    } else {
        Data::impure_host_fn(name, body)
    }
}

