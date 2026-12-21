//! Bridge between [`Unifier`] and portable [`ModuleInterface`]s for separate
//! compilation, pre-compiled prelude/stdlib snapshots, and diamond dependency
//! coherence.

use crate::{
    common::{
        Span, Spanned,
        EffectTag, FieldRow, InferredType, RecordConstraint, RowVarId, Scheme, Ty, TyVarId,
    },
    compat::*,
    compiler::{
        expand::MacroModule,
        hoist::HoistMeta,
        interface::{
            ModuleId, ModuleInterface, PortableAdtDef, PortableEffectExport, PortableImplDef,
            PortableModuleShape, PortableRecordDef, PortableTraitDef, PortableTraitExports,
            PortableTypeDef, PortableTypeExpr,
        },
        syntax::Syntax,
    },
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, SST},
    },
};

use super::{
    collect_wrapper_param_syms,
    traits::{ImplDef, ModuleTraitExports, TraitDef},
    AdtDef, DictAccess, ModuleExports, ModuleImportCtx, RecordDef, RowVarState, TraitPlan,
    TyVarState, TypeDef, TypedSideTable, Unifier,
};

type ExternalCheckRaw = (
    Result<ExternalCheckOutput, Syntax>,
    Option<HashMap<UniqueSymbol, Scheme>>,
    Option<TypedSideTable>,
);

/// A pre-compiled dependency module bound in the synthetic outer wrapper of a
/// separately compiled unit.
pub(crate) struct ExternalDep<'a> {
    /// Synthetic wrapper parameter name (`__kikko_dep_prelude`,
    /// `__kikko_dep_std`, `foo#mod`, etc.).
    pub param_name: String,
    /// Portable interface produced when the dependency was compiled.
    pub interface: &'a ModuleInterface,
    /// If `true`, open this interface's types, effects, effect aliases, traits,
    /// and impls directly into the consumer's root lexical scope.
    pub open_top_level: bool,
    /// If `true`, this dependency is the authenticated built-in `std` root.
    pub is_std_root: bool,
    /// Optional allowlist of value scheme names actually referenced by this
    /// unit (plus any `effect_exports`). When `Some`, avoids importing
    /// unreferenced top-level schemes (e.g. ~180 unused `prelude.kk` schemes)
    /// and skips building an unused closed record type for the synthetic param.
    pub needed_value_names: Option<HashSet<String>>,
}

/// Metadata required to extract a [`ModuleInterface`] when type-checking a
/// standalone module unit (`prelude.kk`, `std_*.kk`, or a file module).
pub(crate) struct ExtractModuleSpec {
    pub id: ModuleId,
    pub canonical_name: String,
    pub dep_order: Vec<(String, ModuleId)>,
    pub macros: MacroModule,
    pub shape: PortableModuleShape,
    pub is_builtin_std: bool,
    pub deps_all_pure: bool,
}

/// Configuration for [`Unifier::check_with_external_deps`].
pub(crate) struct ExternalCheckOptions<'a> {
    pub module_id: Option<ModuleId>,
    pub global_tys: &'a BTreeMap<String, Ty>,
    pub host_effect_sigs: &'a BTreeMap<String, (Ty, Ty)>,
    pub external_deps: &'a [ExternalDep<'a>],
    pub has_synthetic_outer_lambda: bool,
    pub enable_side_table: bool,
    pub extract_module: Option<ExtractModuleSpec>,
}

/// Output of [`Unifier::check_with_external_deps`].
pub(crate) struct ExternalCheckOutput {
    pub inferred: InferredType,
    pub float_spans: HashSet<crate::common::SpanKey>,
    pub trait_plan: TraitPlan,
    pub next_synthetic_sym: usize,
    pub module_interface: Option<ModuleInterface>,
    pub env_schemes: Option<HashMap<UniqueSymbol, Scheme>>,
    pub side_table: Option<TypedSideTable>,
}

impl TypeDef {
    fn to_portable(&self) -> PortableTypeDef {
        match self {
            TypeDef::Adt(adt) => PortableTypeDef::Adt(PortableAdtDef {
                name: adt.name.clone(),
                qualified_name: adt.qualified_name.clone(),
                param_count: adt.param_count,
                constructors: adt.constructors.clone(),
                ctor_order: adt.ctor_order.clone(),
                is_opaque: adt.is_opaque,
                sealed: adt.sealed,
            }),
            TypeDef::Record(rec) => PortableTypeDef::Record(PortableRecordDef {
                name: rec.name.clone(),
                qualified_name: rec.qualified_name.clone(),
                param_count: rec.param_count,
                fields: rec.fields.clone(),
                is_opaque: rec.is_opaque,
                sealed: rec.sealed,
                contract_field_name: rec.contract.as_ref().map(|(_, f)| f.clone()),
            }),
            TypeDef::Alias {
                name,
                qualified_name,
                param_count,
                target,
                is_opaque,
                sealed,
            } => PortableTypeDef::Alias {
                name: name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: *param_count,
                target: target.clone(),
                is_opaque: *is_opaque,
                sealed: *sealed,
            },
            TypeDef::Contract {
                name,
                qualified_name,
                param_count,
                base,
                is_opaque,
                sealed,
                check_field_name,
                kind,
                ..
            } => PortableTypeDef::Contract {
                name: name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: *param_count,
                base: base.clone(),
                is_opaque: *is_opaque,
                sealed: *sealed,
                check_field_name: check_field_name.clone(),
                kind: *kind,
            },
        }
    }

    fn from_portable(
        p: &PortableTypeDef,
        root_sym: Option<UniqueSymbol>,
        path: &[String],
    ) -> TypeDef {
        let make_access = |field: &str| match root_sym {
            Some(sym) => DictAccess::with_prefix(sym, path, field.to_string()),
            None => DictAccess::Local(UniqueSymbol(0)),
        };
        match p {
            PortableTypeDef::Adt(adt) => TypeDef::Adt(AdtDef {
                name: adt.name.clone(),
                qualified_name: adt.qualified_name.clone(),
                param_count: adt.param_count,
                constructors: adt.constructors.clone(),
                ctor_order: adt.ctor_order.clone(),
                is_opaque: adt.is_opaque,
                sealed: adt.sealed,
            }),
            PortableTypeDef::Record(rec) => TypeDef::Record(RecordDef {
                name: rec.name.clone(),
                qualified_name: rec.qualified_name.clone(),
                param_count: rec.param_count,
                fields: rec.fields.clone(),
                is_opaque: rec.is_opaque,
                sealed: rec.sealed,
                contract: rec
                    .contract_field_name
                    .as_ref()
                    .map(|f| (make_access(f), f.clone())),
            }),
            PortableTypeDef::Alias {
                name,
                qualified_name,
                param_count,
                target,
                is_opaque,
                sealed,
            } => TypeDef::Alias {
                name: name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: *param_count,
                target: target.clone(),
                is_opaque: *is_opaque,
                sealed: *sealed,
            },
            PortableTypeDef::Contract {
                name,
                qualified_name,
                param_count,
                base,
                is_opaque,
                sealed,
                check_field_name,
                kind,
            } => TypeDef::Contract {
                name: name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: *param_count,
                base: base.clone(),
                is_opaque: *is_opaque,
                sealed: *sealed,
                check_access: make_access(check_field_name),
                check_field_name: check_field_name.clone(),
                kind: *kind,
            },
        }
    }
}

impl TraitDef {
    fn to_portable(&self) -> PortableTraitDef {
        PortableTraitDef {
            name: self.name.clone(),
            param_count: self.param_count,
            has_effect_param: self.has_effect_param,
            methods: self.methods.clone(),
        }
    }

    fn from_portable(p: &PortableTraitDef) -> TraitDef {
        TraitDef {
            name: p.name.clone(),
            param_count: p.param_count,
            has_effect_param: p.has_effect_param,
            methods: p.methods.clone(),
            origin_id: 0,
        }
    }
}

impl ImplDef {
    fn to_portable(&self, fallback_mod_id: ModuleId) -> PortableImplDef {
        let origin = if self.origin.0 == ModuleId::LOCAL && fallback_mod_id != ModuleId::LOCAL {
            (fallback_mod_id, self.dict_field_name.clone())
        } else {
            self.origin.clone()
        };
        PortableImplDef {
            trait_name: self.trait_name.clone(),
            param_count: self.param_count,
            target_template: self.target_template.clone(),
            effect_tags: self.effect_tags.clone(),
            effect_param_count: self.effect_param_count,
            effect_tail_var: self.effect_tail_var,
            constraints: self.constraints.clone(),
            dict_field_name: self.dict_field_name.clone(),
            origin,
            has_escape_sink: self.has_escape_sink,
        }
    }

    fn from_portable(
        p: &PortableImplDef,
        root_sym: Option<UniqueSymbol>,
        path: &[String],
    ) -> ImplDef {
        let access = match root_sym {
            Some(sym) => DictAccess::with_prefix(sym, path, p.dict_field_name.clone()),
            None => DictAccess::Local(UniqueSymbol(0)),
        };
        ImplDef {
            trait_name: p.trait_name.clone(),
            param_count: p.param_count,
            target_template: p.target_template.clone(),
            effect_tags: p.effect_tags.clone(),
            effect_param_count: p.effect_param_count,
            effect_tail_var: p.effect_tail_var,
            constraints: p.constraints.clone(),
            access,
            dict_field_name: p.dict_field_name.clone(),
            origin: p.origin.clone(),
            has_escape_sink: p.has_escape_sink,
        }
    }
}

impl Unifier {
    /// Type-checks a hoisted [`SST`] against pre-compiled external
    /// [`ModuleInterface`] dependencies and optional host globals/effects,
    /// optionally extracting a portable [`ModuleInterface`] or [`TypedSideTable`].
    #[inline(never)]
    pub(crate) fn check_with_external_deps(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        opts: ExternalCheckOptions<'_>,
    ) -> Result<ExternalCheckOutput, Syntax> {
        let (res, env_opt, side_opt) = Self::check_with_external_deps_inner(sst, meta, opts);
        let mut out = res?;
        out.env_schemes = env_opt;
        out.side_table = side_opt;
        Ok(out)
    }

    /// Like [`Unifier::check_with_external_deps`], but preserves partial
    /// `env_schemes` and [`TypedSideTable`] even when type-checking fails
    /// (used by IDE/LSP inspection).
    #[inline(never)]
    pub(crate) fn check_for_inspect_with_external_deps(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        external_deps: &[ExternalDep<'_>],
        has_synthetic_outer_lambda: bool,
    ) -> (
        Result<InferredType, Syntax>,
        HashMap<UniqueSymbol, Scheme>,
        TypedSideTable,
    ) {
        let opts = ExternalCheckOptions {
            module_id: None,
            global_tys: &BTreeMap::new(),
            host_effect_sigs: &BTreeMap::new(),
            external_deps,
            has_synthetic_outer_lambda,
            enable_side_table: true,
            extract_module: None,
        };
        let (res, env_opt, side_opt) = Self::check_with_external_deps_inner(sst, meta, opts);
        (
            res.map(|o| o.inferred),
            env_opt.unwrap_or_default(),
            side_opt.unwrap_or_default(),
        )
    }

    #[inline(never)]
    fn check_with_external_deps_inner(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        opts: ExternalCheckOptions<'_>,
    ) -> ExternalCheckRaw {
        let mut unifier = Unifier::new(meta);
        unifier.effects.module_id = opts.module_id;
        unifier.scopes.module_provenance_prefix =
            if opts.extract_module.as_ref().is_some_and(|s| s.is_builtin_std) {
                String::new()
            } else if let Some(mid) = opts
                .module_id
                .or_else(|| opts.extract_module.as_ref().map(|s| s.id))
            {
                let mut hex = String::with_capacity(16);
                for b in &mid.0[..8] {
                    use core::fmt::Write as _;
                    let _ = write!(&mut hex, "{:02x}", b);
                }
                hex
            } else {
                String::from("root")
            };
        if opts.enable_side_table {
            unifier.enable_side_table();
        }
        let res = unifier.run_external_check(sst, meta, &opts);
        let env_opt = opts.enable_side_table.then(|| unifier.resolved_env());
        let side_opt = opts.enable_side_table.then(|| unifier.finish_side_table());
        (res, env_opt, side_opt)
    }

    #[inline(never)]
    fn run_external_check(
        &mut self,
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        opts: &ExternalCheckOptions<'_>,
    ) -> Result<ExternalCheckOutput, Syntax> {
        let root_eff = self.fresh_effect_row();
        let fallback_span = sst.span.clone();

        // Enter top-level inference level BEFORE importing external module
        // interfaces so unquantified module-shared free variables (e.g.
        // `State-Get`/`State-Put` state parameter) live at level 1 — shared
        // across the script, NOT over-generalized inside inner `let`s, and
        // still generalizable when inspecting a top-level value like `run-state`.
        self.arena.level += 1;

        let mut dep_by_param: HashMap<&str, &ExternalDep<'_>> = HashMap::new();
        for dep in opts.external_deps {
            dep_by_param.insert(dep.param_name.as_str(), dep);
        }
        let mut bound_dep_params: HashSet<String> = HashSet::new();

        let target = if opts.has_synthetic_outer_lambda {
            if let SST::ScopedLambda(outer) = &sst.item {
                let mut param_syms = Vec::new();
                collect_wrapper_param_syms(&outer.arg.item, &mut param_syms);
                let is_zero_dep_module_wrapper = opts.extract_module.is_some()
                    && param_syms.is_empty()
                    && matches!(outer.arg.item, crate::construct::tree::Pattern::Wildcard);
                let is_synth_outer = is_zero_dep_module_wrapper
                    || (!param_syms.is_empty()
                        && param_syms.iter().all(|sym| {
                            meta.symbol_names.get(sym).is_some_and(|name| {
                                dep_by_param.contains_key(name.as_str())
                                    || name.starts_with(crate::prelude::HOST_GLOBAL_PARAM_PREFIX)
                                    || opts.global_tys.contains_key(name.as_str())
                            })
                        }));
                if is_synth_outer {
                    for sym in param_syms {
                        if let Some(name) = meta.symbol_names.get(&sym) {
                            if let Some(&dep) = dep_by_param.get(name.as_str()) {
                                bound_dep_params.insert(name.clone());
                                let exports = self.import_external_module_param(
                                    dep.interface,
                                    sym,
                                    dep.is_std_root,
                                    dep.needed_value_names.as_ref(),
                                    &fallback_span,
                                );
                                if dep.open_top_level {
                                    self.open_interface_top_level(
                                        dep.interface,
                                        Some(sym),
                                        &exports,
                                        &fallback_span,
                                    )?;
                                }
                                self.scopes.modules.insert(sym, exports);
                                // Also bind `sym` in `self.scopes.env` to a closed record type of its
                                // exported fields so direct value passes (e.g. `m = foo#mod`) work.
                                // Skip eager instantiation for synthetic `OpenTopLevel` params whose
                                // raw parameter name is never referenced directly by user code.
                                if dep.needed_value_names.is_none() {
                                    let mod_ty = self.module_record_ty_for_sym(sym, &fallback_span)?;
                                    let boxed = self.box_mono_ty(mod_ty);
                                    self.scopes.env.insert(sym, Scheme::mono(boxed));
                                }
                                continue;
                            }
                            let lookup_name = name
                                .strip_prefix(crate::prelude::HOST_GLOBAL_PARAM_PREFIX)
                                .unwrap_or(name.as_str());
                            if let Some(template_ty) = opts.global_tys.get(lookup_name) {
                                if let Ty::Record(row) = template_ty {
                                    let (fields, tail) = row.flatten();
                                    if tail.is_none() {
                                        let mut field_schemes = HashMap::new();
                                        for (fname, fty) in &fields {
                                            let sch = self.template_ty_to_scheme(fty);
                                            field_schemes.insert(fname.clone(), sch);
                                        }
                                        self.scopes.modules.insert(
                                            sym,
                                            Arc::new(ModuleExports {
                                                schemes: field_schemes,
                                                ..ModuleExports::default()
                                            }),
                                        );
                                    }
                                }
                                let scheme = self.template_ty_to_scheme(template_ty);
                                self.scopes.env.insert(sym, scheme);
                            }
                        }
                    }
                    outer.body.as_ref()
                } else {
                    sst
                }
            } else {
                sst
            }
        } else {
            sst
        };

        // Open compile-time-only metadata (types, ADT ctors, effects, aliases,
        // traits) for any `open_top_level` dependency whose runtime parameter
        // was elided because zero runtime bindings were referenced.
        let empty_filter: HashSet<String> = HashSet::new();
        for dep in opts.external_deps {
            if dep.open_top_level && !bound_dep_params.contains(&dep.param_name) {
                let mut ctx = Self::new_import_ctx(dep.interface);
                let filter = dep.needed_value_names.as_ref().or(Some(&empty_filter));
                let exports = self.import_module_interface_exports(
                    dep.interface,
                    None,
                    &[],
                    &mut ctx,
                    filter,
                );
                self.open_interface_top_level(dep.interface, None, &exports, &fallback_span)?;
            }
        }

        let prev_aliases = self.effects.effect_aliases.clone();
        let (ty, extracted_mod_exports, body_non_expansive) =
            if opts.extract_module.is_some() {
                // When compiling a standalone module unit, the target is either
                // directly `SST::ScopedModule(sm)` or a block of synthetic dep
                // rebinds ending in `SST::ScopedModule(sm)`.
                match &target.item {
                    SST::ScopedModule(sm) => {
                        let non_exp = super::decls::is_non_expansive(&sm.body, &self.scopes.mutable_symbols);
                        let (mty, exports) = self.infer_module_detailed(sm, &root_eff, false)?;
                        (mty, Some(exports), non_exp)
                    }
                    SST::Base(Base::Block(stmts)) if !stmts.is_empty() => {
                        let last_idx = stmts.len() - 1;
                        if let SST::ScopedModule(sm) = &stmts[last_idx].item {
                            for stmt in &stmts[..last_idx] {
                                let _ = self.infer(stmt, &root_eff)?;
                            }
                            let non_exp =
                                super::decls::is_non_expansive(&sm.body, &self.scopes.mutable_symbols);
                            let (mty, exports) = self.infer_module_detailed(sm, &root_eff, false)?;
                            (mty, Some(exports), non_exp)
                        } else {
                            let ty = self.infer(target, &root_eff)?;
                            (ty, None, false)
                        }
                    }
                    _ => {
                        let ty = self.infer(target, &root_eff)?;
                        (ty, None, false)
                    }
                }
            } else {
                let ty = self.infer(target, &root_eff)?;
                (ty, None, false)
            };

        self.arena.level -= 1;

        let (mut top_wanted, top_smartmatches) = self.pop_wanted_frame();
        self.finalize_top_level_smartmatches(top_smartmatches, &mut top_wanted)?;
        self.verify_residual_host_effects(&root_eff, opts.host_effect_sigs)?;
        self.improve_wanted_slice(&top_wanted)?;
        let scheme = self.generalize_checked(&ty, &target.span)?;
        let _ = self.resolve_wanted_for_scope(top_wanted, None, &[], &[], None, true)?;
        self.verify_residual_host_effects(&root_eff, opts.host_effect_sigs)?;

        for (&sym, sch) in &self.scopes.env {
            if !sch.trait_bounds.is_empty() {
                self.traits.trait_plan.constrained_syms.insert(sym);
            }
        }
        let fn_dict_keys: Vec<UniqueSymbol> = self
            .traits
            .trait_plan
            .fn_dict_params
            .keys()
            .copied()
            .collect();
        for sym in fn_dict_keys {
            self.traits.trait_plan.constrained_syms.insert(sym);
        }
        let float_spans = self.collect_decimal_float_spans();
        self.traits.trait_plan.field_slots = self.collect_field_slots();
        let resolved_eff = self.resolve_effect_row(&root_eff);
        let (effects, _) = resolved_eff.flatten();

        let module_interface = match (&opts.extract_module, extracted_mod_exports) {
            (Some(spec), Some(exports)) => {
                let is_pure_init =
                    spec.deps_all_pure && body_non_expansive && effects.is_empty();
                let mut new_aliases = BTreeMap::new();
                for (name, tags) in &exports.traits.effect_aliases {
                    new_aliases.insert(name.clone(), tags.clone());
                }
                for (name, tags) in &self.effects.effect_aliases {
                    if !prev_aliases.contains_key(name) {
                        new_aliases
                            .entry(name.clone())
                            .or_insert_with(|| tags.clone());
                    }
                }
                Some(self.build_module_interface(
                    &exports,
                    spec,
                    new_aliases,
                    is_pure_init,
                    &fallback_span,
                )?)
            }
            _ => None,
        };

        Ok(ExternalCheckOutput {
            inferred: InferredType { scheme, effects },
            float_spans,
            trait_plan: self.traits.trait_plan.clone(),
            next_synthetic_sym: self.traits.next_synthetic_sym,
            module_interface,
            env_schemes: None,
            side_table: None,
        })
    }

    pub(super) fn new_import_ctx(iface: &ModuleInterface) -> ModuleImportCtx {
        ModuleImportCtx {
            free_ty: HashMap::new(),
            free_field_row: HashMap::new(),
            free_eff_row: HashMap::new(),
            free_var_kinds: iface.free_var_kinds.clone(),
            free_record_constraints: iface.free_record_constraints.clone(),
            free_homogeneous_rows: iface.free_homogeneous_rows.clone(),
            free_lacks_rows: iface.free_lacks_rows.clone(),
            free_escape_sink_ty_vars: iface.free_escape_sink_ty_vars.clone(),
            free_escape_sink_row_vars: iface.free_escape_sink_row_vars.clone(),
        }
    }

    fn import_external_module_param(
        &mut self,
        iface: &ModuleInterface,
        sym: UniqueSymbol,
        is_std_root: bool,
        needed_value_names: Option<&HashSet<String>>,
        fallback_span: &Span,
    ) -> Arc<ModuleExports> {
        if is_std_root {
            self.scopes.std_root_sym = Some(sym);
        }
        let mut ctx = Self::new_import_ctx(iface);
        let exports = self.import_module_interface_exports(
            iface,
            Some(sym),
            &[],
            &mut ctx,
            needed_value_names,
        );
        self.register_interface_effects_recursive(iface, &exports, fallback_span);
        exports
    }

    fn register_interface_effects_recursive(
        &mut self,
        iface: &ModuleInterface,
        exports: &ModuleExports,
        fallback_span: &Span,
    ) {
        for (name, eff_exp) in &iface.effect_exports {
            if eff_exp.is_poly {
                if let Some(imported_sch) = exports.schemes.get(name) {
                    self.effects.poly_effect_schemes
                        .insert(eff_exp.tag.clone(), imported_sch.clone());
                }
            } else if !eff_exp.is_builtin_std {
                if let Some(imported_sch) = exports.schemes.get(name) {
                    if let Ty::EffectHandle { arg, ret, .. } = self.prune_ty(&imported_sch.ty) {
                        if !self.effects.effect_tag_handles.contains_key(&eff_exp.tag) {
                            self.effects.effect_tag_handles.insert(
                                eff_exp.tag.clone(),
                                (*arg, *ret, fallback_span.clone()),
                            );
                        }
                    }
                }
            }
        }
        for (sub_name, sub_iface) in &iface.nested {
            if let Some(sub_exports) = exports.nested.get(sub_name) {
                self.register_interface_effects_recursive(sub_iface, sub_exports, fallback_span);
            }
        }
    }

    fn module_record_ty_for_sym(
        &mut self,
        sym: UniqueSymbol,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let Some(entries) = self.scopes.modules.get(&sym).map(|e| {
            e.schemes
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect::<Vec<_>>()
        }) else {
            return Ok(Ty::Record(FieldRow::Empty));
        };
        let mut fields = BTreeMap::new();
        for (name, scheme) in entries {
            let fty = self.instantiate(&scheme, span)?;
            fields.insert(name, fty);
        }
        Ok(Ty::Record(FieldRow::from_fields(fields, None)))
    }

    pub(super) fn import_module_interface_exports(
        &mut self,
        iface: &ModuleInterface,
        root_sym: Option<UniqueSymbol>,
        path: &[String],
        ctx: &mut ModuleImportCtx,
        needed_value_names: Option<&HashSet<String>>,
    ) -> Arc<ModuleExports> {
        let mut schemes = HashMap::new();
        if let Some(needed) = needed_value_names {
            for name in needed {
                if let Some(ext_sch) = iface.value_schemes.get(name) {
                    let imported = self.import_scheme_with_ctx(ext_sch, ctx);
                    schemes.insert(name.clone(), imported);
                }
            }
            for eff_name in iface.effect_exports.keys() {
                if !schemes.contains_key(eff_name) {
                    if let Some(ext_sch) = iface.value_schemes.get(eff_name) {
                        let imported = self.import_scheme_with_ctx(ext_sch, ctx);
                        schemes.insert(eff_name.clone(), imported);
                    }
                }
            }
        } else {
            for (name, ext_sch) in &iface.value_schemes {
                let imported = self.import_scheme_with_ctx(ext_sch, ctx);
                schemes.insert(name.clone(), imported);
            }
        }

        let mut traits = ModuleTraitExports::default();
        for (tname, ptdef) in &iface.trait_exports.traits {
            traits
                .traits
                .insert(tname.clone(), TraitDef::from_portable(ptdef));
        }
        for (mname, pair) in &iface.trait_exports.method_to_trait {
            traits.method_to_trait.insert(mname.clone(), pair.clone());
        }
        for pimp in &iface.trait_exports.impls {
            traits
                .impls
                .push(ImplDef::from_portable(pimp, root_sym, path));
        }
        for (cname, cinfo) in &iface.trait_exports.contracts {
            traits.contracts.insert(cname.clone(), cinfo.clone());
        }
        let mut internal_contracts: Vec<(String, String, super::ContractKind)> = Vec::new();
        let mut seen_internal_qnames: HashSet<String> = HashSet::new();
        for (tname, (ptdef, ctors)) in &iface.trait_exports.types {
            let tdef = TypeDef::from_portable(ptdef, root_sym, path);
            match &tdef {
                TypeDef::Contract {
                    qualified_name,
                    check_field_name,
                    kind,
                    ..
                } => {
                    if seen_internal_qnames.insert(qualified_name.clone()) {
                        internal_contracts.push((
                            qualified_name.clone(),
                            check_field_name.clone(),
                            *kind,
                        ));
                    }
                }
                TypeDef::Record(rec) => {
                    if let Some((_, ref check_field_name)) = rec.contract {
                        if seen_internal_qnames.insert(rec.qualified_name.clone()) {
                            internal_contracts.push((
                                rec.qualified_name.clone(),
                                check_field_name.clone(),
                                super::ContractKind::Fn,
                            ));
                        }
                    }
                }
                _ => {}
            }
            self.scopes
                .canonical_type_defs
                .insert(tdef.qualified_name().to_string(), tdef.clone());
            self.bump_variance_epoch();
            traits.types.insert(tname.clone(), (tdef, ctors.clone()));
        }
        // Also ensure top-level `type_exports` are present on `traits.types`.
        for (tname, (ptdef, ctors)) in &iface.type_exports {
            let tdef = TypeDef::from_portable(ptdef, root_sym, path);
            match &tdef {
                TypeDef::Contract {
                    qualified_name,
                    check_field_name,
                    kind,
                    ..
                } => {
                    if seen_internal_qnames.insert(qualified_name.clone()) {
                        internal_contracts.push((
                            qualified_name.clone(),
                            check_field_name.clone(),
                            *kind,
                        ));
                    }
                }
                TypeDef::Record(rec) => {
                    if let Some((_, ref check_field_name)) = rec.contract {
                        if seen_internal_qnames.insert(rec.qualified_name.clone()) {
                            internal_contracts.push((
                                rec.qualified_name.clone(),
                                check_field_name.clone(),
                                super::ContractKind::Fn,
                            ));
                        }
                    }
                }
                _ => {}
            }
            self.scopes
                .canonical_type_defs
                .insert(tdef.qualified_name().to_string(), tdef.clone());
            self.bump_variance_epoch();
            traits
                .types
                .entry(tname.clone())
                .or_insert_with(|| (tdef, ctors.clone()));
        }
        // Import hidden runtime contract definitions ONLY into
        // `canonical_type_defs` and `internal_contracts` (never `traits.types`
        // or `type_defs`), keeping private contract names unimportable while
        // allowing exported aliases/ADTs/derived contracts to check cleanly.
        for (qname, ptdef) in &iface.internal_contract_defs {
            let tdef = TypeDef::from_portable(ptdef, root_sym, path);
            match &tdef {
                TypeDef::Contract {
                    check_field_name,
                    kind,
                    ..
                } => {
                    if seen_internal_qnames.insert(qname.clone()) {
                        internal_contracts.push((qname.clone(), check_field_name.clone(), *kind));
                    }
                }
                TypeDef::Record(rec) => {
                    if let Some((_, ref check_field_name)) = rec.contract {
                        if seen_internal_qnames.insert(qname.clone()) {
                            internal_contracts.push((
                                qname.clone(),
                                check_field_name.clone(),
                                super::ContractKind::Fn,
                            ));
                        }
                    }
                }
                _ => {}
            }
            self.scopes.canonical_type_defs.insert(qname.clone(), tdef);
            self.bump_variance_epoch();
        }
        for (aname, tags) in &iface.effect_aliases {
            traits.effect_aliases.insert(aname.clone(), tags.clone());
        }

        let mut nested: HashMap<String, Arc<ModuleExports>> = HashMap::new();
        for (sub_name, sub_iface) in &iface.nested {
            let mut sub_path = path.to_vec();
            sub_path.push(sub_name.clone());
            let sub_exports = if sub_iface.id == iface.id {
                self.import_module_interface_exports(sub_iface, root_sym, &sub_path, ctx, None)
            } else {
                let mut sub_ctx = Self::new_import_ctx(sub_iface);
                self.import_module_interface_exports(
                    sub_iface,
                    root_sym,
                    &sub_path,
                    &mut sub_ctx,
                    None,
                )
            };
            nested.insert(sub_name.clone(), sub_exports);
        }

        let has_contracts_in_subtree = !traits.contracts.is_empty()
            || !internal_contracts.is_empty()
            || nested.values().any(|sub| sub.has_contracts_in_subtree);
        Arc::new(ModuleExports {
            schemes,
            traits,
            nested,
            internal_contracts,
            is_pure_init: iface.is_pure_init,
            expose_types_to_outer: false,
            has_contracts_in_subtree,
        })
    }

    fn open_interface_top_level(
        &mut self,
        iface: &ModuleInterface,
        root_sym: Option<UniqueSymbol>,
        exports: &ModuleExports,
        span: &Span,
    ) -> Result<(), Syntax> {
        for (tname, (ptdef, ctors)) in &iface.type_exports {
            if root_sym.is_none()
                && matches!(
                    ptdef,
                    PortableTypeDef::Contract { .. }
                        | PortableTypeDef::Record(PortableRecordDef {
                            contract_field_name: Some(_),
                            ..
                        })
                )
            {
                return Err(Syntax::error(
                    &format!(
                        "Internal compiler error: missing runtime module binding for contract type `{}`",
                        tname
                    ),
                    span,
                ));
            }
            let tdef = TypeDef::from_portable(ptdef, root_sym, &[]);
            self.scopes
                .canonical_type_defs
                .insert(tdef.qualified_name().to_string(), tdef.clone());
            self.scopes.type_defs.insert(tname.clone(), tdef);
            self.bump_variance_epoch();
            for (ctor, adt) in ctors {
                self.scopes.ctor_to_adt.insert(ctor.clone(), adt.clone());
            }
        }
        self.open_interface_effects_recursive(iface, exports, span, true);
        for (aname, tags) in &iface.effect_aliases {
            self.effects.effect_aliases.insert(aname.clone(), tags.clone());
        }
        for (tname, tdef) in &exports.traits.traits {
            self.traits.trait_defs.insert(tname.clone(), tdef.clone());
        }
        if root_sym.is_none() && !exports.traits.impls.is_empty() {
            return Err(Syntax::error(
                "Internal compiler error: missing runtime module binding for external trait `impl` dictionary",
                span,
            ));
        }
        // A single compiled `ModuleInterface` has already passed pairwise
        // coherence checking. When `self.traits.impl_defs` is empty, bulk-extend
        // in O(N) instead of re-checking all prelude impls pairwise in O(N^2).
        if self.traits.impl_defs.is_empty() {
            self.traits
                .impl_defs
                .extend(exports.traits.impls.iter().cloned());
        } else {
            for imp in &exports.traits.impls {
                let same_origin = self.traits.impl_defs.iter().any(|e| {
                    e.trait_name == imp.trait_name
                        && if imp.origin.0 != ModuleId::LOCAL {
                            e.origin == imp.origin
                        } else {
                            e.origin.0 == ModuleId::LOCAL
                                && e.dict_field_name == imp.dict_field_name
                                && e.target_template == imp.target_template
                        }
                });
                if same_origin {
                    continue;
                }
                for existing in &self.traits.impl_defs {
                    if existing.trait_name == imp.trait_name
                        && self.impl_targets_overlap(
                            &existing.target_template,
                            existing.param_count,
                            &imp.target_template,
                            imp.param_count,
                        )
                    {
                        return Err(Syntax::error(
                            &format!(
                                "Conflicting `impl` of trait `{}` for `{}`",
                                imp.trait_name, imp.target_template
                            ),
                            span,
                        ));
                    }
                }
                self.traits.impl_defs.push(imp.clone());
            }
        }
        Ok(())
    }

    fn open_interface_effects_recursive(
        &mut self,
        iface: &ModuleInterface,
        exports: &ModuleExports,
        span: &Span,
        is_root: bool,
    ) {
        for (name, eff_exp) in &iface.effect_exports {
            self.effects.effect_tags_by_name
                .entry(name.clone())
                .or_insert_with(|| eff_exp.tag.clone());
            if eff_exp.is_poly {
                if let Some(imported_sch) = exports.schemes.get(name) {
                    self.effects.poly_effect_schemes
                        .insert(eff_exp.tag.clone(), imported_sch.clone());
                } else {
                    let mut ctx = Self::new_import_ctx(iface);
                    let imported_sch = self.import_scheme_with_ctx(&eff_exp.scheme, &mut ctx);
                    self.effects.poly_effect_schemes
                        .insert(eff_exp.tag.clone(), imported_sch);
                }
            } else if !eff_exp.is_builtin_std {
                if let Some(imported_sch) = exports.schemes.get(name) {
                    if let Ty::EffectHandle { arg, ret, .. } = self.prune_ty(&imported_sch.ty) {
                        if !self.effects.effect_tag_handles.contains_key(&eff_exp.tag) {
                            self.effects.effect_tag_handles.insert(
                                eff_exp.tag.clone(),
                                (*arg, *ret, span.clone()),
                            );
                        }
                    }
                }
            }
        }
        // For built-in `std.*` modules (such as `std.net` declaring `Tcp-Open`
        // inside `net = mod do ... end`), expose nested effect tag names so
        // `can Tcp-Open` resolves identically to monolithic compilation.
        if is_root && iface.is_builtin_std {
            for (sub_name, sub_iface) in &iface.nested {
                if let Some(sub_exports) = exports.nested.get(sub_name) {
                    self.open_interface_effects_recursive(sub_iface, sub_exports, span, true);
                }
            }
        }
    }

    fn build_module_interface(
        &self,
        exports: &ModuleExports,
        spec: &ExtractModuleSpec,
        effect_aliases: BTreeMap<String, Vec<EffectTag>>,
        is_pure_init: bool,
        span: &Span,
    ) -> Result<ModuleInterface, Syntax> {
        let mut free_var_kinds = BTreeMap::new();
        let mut free_record_constraints = BTreeMap::new();
        let mut free_homogeneous_rows = BTreeMap::new();
        let mut free_lacks_rows = BTreeMap::new();
        let mut free_escape_sink_ty_vars = BTreeSet::new();
        let mut free_escape_sink_row_vars = BTreeSet::new();
        let mut visited_free_ty = HashSet::new();
        let mut visited_free_row = HashSet::new();
        let mut budget = super::MAX_UNIFY_STEPS;
        let mut iface = self.extract_exports_recursive(
            exports,
            spec.id,
            spec.canonical_name.clone(),
            spec.is_builtin_std,
            &mut free_var_kinds,
            &mut free_record_constraints,
            &mut free_homogeneous_rows,
            &mut free_lacks_rows,
            &mut free_escape_sink_ty_vars,
            &mut free_escape_sink_row_vars,
            &mut visited_free_ty,
            &mut visited_free_row,
            0,
            &mut budget,
            span,
        )?;
        iface.dep_order = spec.dep_order.clone();
        iface.macros = spec.macros.clone();
        iface.shape = spec.shape.clone();
        iface.effect_aliases = effect_aliases;
        iface.is_pure_init = is_pure_init;
        iface.free_var_kinds = free_var_kinds;
        iface.free_record_constraints = free_record_constraints;
        iface.free_homogeneous_rows = free_homogeneous_rows;
        iface.free_lacks_rows = free_lacks_rows;
        iface.free_escape_sink_ty_vars = free_escape_sink_ty_vars;
        iface.free_escape_sink_row_vars = free_escape_sink_row_vars;
        Ok(iface)
    }

    pub(super) fn str_export_cost(s: &str) -> usize {
        1usize.saturating_add(s.len() / 64)
    }

    /// Computes string-weighted export cost of a resolved [`Ty`] iteratively up
    /// to `cap`, charging every node plus every embedded string (`SingletonTy`,
    /// `Named`, `Skolem`, `EffectTag.name`, and `FieldRow::Extend` labels).
    pub(super) fn ty_export_cost_capped(ty: &Ty, cap: usize) -> usize {
        if cap == 0 {
            return 0;
        }
        let mut cost = 0usize;
        let mut stack: Vec<&Ty> = vec![ty];
        while let Some(cur) = stack.pop() {
            cost = cost.saturating_add(1);
            if cost >= cap {
                return cap;
            }
            match cur {
                Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                    stack.push(inner);
                }
                Ty::Map(k, v) => {
                    stack.push(k);
                    stack.push(v);
                }
                Ty::EffectHandle { tag, arg, ret } => {
                    cost = cost.saturating_add(Self::str_export_cost(&tag.name));
                    if cost >= cap {
                        return cap;
                    }
                    stack.push(arg);
                    stack.push(ret);
                }
                Ty::Function { arg, ret, effect } => {
                    stack.push(arg);
                    stack.push(ret);
                    let mut er = effect;
                    while let crate::common::EffectRow::Extend { tag, tail } = er {
                        cost = cost.saturating_add(Self::str_export_cost(&tag.name));
                        if cost >= cap {
                            return cap;
                        }
                        er = tail;
                    }
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                    for x in xs {
                        stack.push(x);
                    }
                }
                Ty::Named(name, xs) => {
                    cost = cost.saturating_add(Self::str_export_cost(name));
                    if cost >= cap {
                        return cap;
                    }
                    for x in xs {
                        stack.push(x);
                    }
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut r = row;
                    while let FieldRow::Extend {
                        label,
                        ty: fty,
                        tail,
                    } = r
                    {
                        cost = cost.saturating_add(Self::str_export_cost(label));
                        if cost >= cap {
                            return cap;
                        }
                        stack.push(fty);
                        r = tail;
                    }
                }
                Ty::Singleton(
                    crate::common::SingletonTy::String(s) | crate::common::SingletonTy::Keyword(s),
                ) => {
                    cost = cost.saturating_add(Self::str_export_cost(s));
                    if cost >= cap {
                        return cap;
                    }
                }
                Ty::Skolem(_, name) => {
                    cost = cost.saturating_add(Self::str_export_cost(name));
                    if cost >= cap {
                        return cap;
                    }
                }
                _ => {}
            }
        }
        cost.min(cap)
    }

    pub(super) fn debit_export_budget(
        budget: &mut usize,
        cost: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if cost > *budget {
            *budget = 0;
            return Err(Syntax::error(
                "Module interface export exceeded complexity limit (possible exponential nested module re-export DAG)",
                span,
            ));
        }
        *budget -= cost;
        Ok(())
    }

    fn portable_type_expr_cost(te: &PortableTypeExpr, cap: usize) -> usize {
        if cap == 0 {
            return 0;
        }
        let mut cost = 0usize;
        let mut stack: Vec<&PortableTypeExpr> = vec![te];
        while let Some(cur) = stack.pop() {
            cost = cost.saturating_add(1);
            if cost >= cap {
                return cap;
            }
            match cur {
                PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                    stack.push(inner);
                }
                PortableTypeExpr::Tuple(xs)
                | PortableTypeExpr::Union(xs)
                | PortableTypeExpr::Intersection(xs) => {
                    for x in xs {
                        stack.push(x);
                    }
                }
                PortableTypeExpr::Named(name, xs) => {
                    cost = cost.saturating_add(Self::str_export_cost(name));
                    if cost >= cap {
                        return cap;
                    }
                    for x in xs {
                        stack.push(x);
                    }
                }
                PortableTypeExpr::Record { fields, .. } => {
                    for (k, fte) in fields {
                        cost = cost.saturating_add(Self::str_export_cost(k));
                        if cost >= cap {
                            return cap;
                        }
                        stack.push(fte);
                    }
                }
                PortableTypeExpr::Function { arg, ret, effects } => {
                    if let Some(eff) = effects {
                        for tag in &eff.tags {
                            cost = cost.saturating_add(Self::str_export_cost(tag));
                            if cost >= cap {
                                return cap;
                            }
                        }
                        if let Some(ref resolved) = eff.resolved_tags {
                            for tag in resolved {
                                cost = cost.saturating_add(Self::str_export_cost(&tag.name));
                                if cost >= cap {
                                    return cap;
                                }
                            }
                        }
                    }
                    stack.push(arg);
                    stack.push(ret);
                }
                PortableTypeExpr::Constrained {
                    constraints,
                    has_fields,
                    ty,
                } => {
                    for c in constraints {
                        cost = cost
                            .saturating_add(1)
                            .saturating_add(Self::str_export_cost(&c.trait_name))
                            .saturating_add(c.type_vars.len());
                        if let Some(ref eff) = c.effect {
                            for tag in &eff.tags {
                                cost = cost.saturating_add(Self::str_export_cost(tag));
                                if cost >= cap {
                                    return cap;
                                }
                            }
                            if let Some(ref resolved) = eff.resolved_tags {
                                for tag in resolved {
                                    cost = cost.saturating_add(Self::str_export_cost(&tag.name));
                                    if cost >= cap {
                                        return cap;
                                    }
                                }
                            }
                        }
                        if cost >= cap {
                            return cap;
                        }
                    }
                    for hf in has_fields {
                        cost = cost.saturating_add(1);
                        if cost >= cap {
                            return cap;
                        }
                        for (k, fte) in &hf.fields {
                            cost = cost.saturating_add(Self::str_export_cost(k));
                            if cost >= cap {
                                return cap;
                            }
                            stack.push(fte);
                        }
                    }
                    stack.push(ty);
                }
                PortableTypeExpr::LitString(s) | PortableTypeExpr::LitKeyword(s) => {
                    cost = cost.saturating_add(Self::str_export_cost(s));
                    if cost >= cap {
                        return cap;
                    }
                }
                PortableTypeExpr::Unit
                | PortableTypeExpr::Int
                | PortableTypeExpr::Float
                | PortableTypeExpr::Bool
                | PortableTypeExpr::String
                | PortableTypeExpr::Wildcard
                | PortableTypeExpr::Var(_)
                | PortableTypeExpr::Never
                | PortableTypeExpr::LitBool(_)
                | PortableTypeExpr::LitInt(_) => {}
            }
        }
        cost
    }

    fn type_def_export_cost(
        tdef: &TypeDef,
        ctors: &[(String, String)],
        cap: usize,
    ) -> usize {
        let mut cost = 1usize;
        for (c_name, adt_name) in ctors {
            cost = cost
                .saturating_add(Self::str_export_cost(c_name))
                .saturating_add(Self::str_export_cost(adt_name));
            if cost >= cap {
                return cap;
            }
        }
        match tdef {
            TypeDef::Adt(adt) => {
                cost = cost
                    .saturating_add(Self::str_export_cost(&adt.name))
                    .saturating_add(Self::str_export_cost(&adt.qualified_name));
                if cost >= cap {
                    return cap;
                }
                for cname in &adt.ctor_order {
                    cost = cost.saturating_add(Self::str_export_cost(cname));
                    if cost >= cap {
                        return cap;
                    }
                }
                for (cname, payload) in &adt.constructors {
                    cost = cost.saturating_add(Self::str_export_cost(cname));
                    if cost >= cap {
                        return cap;
                    }
                    if let Some(p) = payload {
                        let rem = cap.saturating_sub(cost);
                        cost = cost.saturating_add(Self::portable_type_expr_cost(p, rem));
                        if cost >= cap {
                            return cap;
                        }
                    }
                }
            }
            TypeDef::Record(rec) => {
                cost = cost
                    .saturating_add(Self::str_export_cost(&rec.name))
                    .saturating_add(Self::str_export_cost(&rec.qualified_name));
                if let Some((_, ref cf)) = rec.contract {
                    cost = cost.saturating_add(Self::str_export_cost(cf));
                }
                if cost >= cap {
                    return cap;
                }
                for (fname, fte) in &rec.fields {
                    cost = cost.saturating_add(Self::str_export_cost(fname));
                    if cost >= cap {
                        return cap;
                    }
                    let rem = cap.saturating_sub(cost);
                    cost = cost.saturating_add(Self::portable_type_expr_cost(fte, rem));
                    if cost >= cap {
                        return cap;
                    }
                }
            }
            TypeDef::Alias {
                name,
                qualified_name,
                target,
                ..
            } => {
                cost = cost
                    .saturating_add(Self::str_export_cost(name))
                    .saturating_add(Self::str_export_cost(qualified_name));
                if cost >= cap {
                    return cap;
                }
                let rem = cap.saturating_sub(cost);
                cost = cost.saturating_add(Self::portable_type_expr_cost(target, rem));
            }
            TypeDef::Contract {
                name,
                qualified_name,
                base,
                check_field_name,
                ..
            } => {
                cost = cost
                    .saturating_add(Self::str_export_cost(name))
                    .saturating_add(Self::str_export_cost(qualified_name))
                    .saturating_add(Self::str_export_cost(check_field_name));
                if cost >= cap {
                    return cap;
                }
                let rem = cap.saturating_sub(cost);
                cost = cost.saturating_add(Self::portable_type_expr_cost(base, rem));
            }
        }
        cost.min(cap)
    }

    fn trait_def_export_cost(tdef: &TraitDef, cap: usize) -> usize {
        let mut cost = 1usize.saturating_add(Self::str_export_cost(&tdef.name));
        if cost >= cap {
            return cap;
        }
        for (mname, sig) in &tdef.methods {
            cost = cost.saturating_add(Self::str_export_cost(mname));
            if cost >= cap {
                return cap;
            }
            let rem = cap.saturating_sub(cost);
            cost = cost.saturating_add(Self::portable_type_expr_cost(sig, rem));
            if cost >= cap {
                return cap;
            }
        }
        cost.min(cap)
    }

    fn impl_def_export_cost(imp: &ImplDef, cap: usize) -> usize {
        let mut cost = 1usize
            .saturating_add(Self::str_export_cost(&imp.trait_name))
            .saturating_add(Self::str_export_cost(&imp.dict_field_name));
        for tag in &imp.effect_tags {
            cost = cost.saturating_add(Self::str_export_cost(&tag.name));
            if cost >= cap {
                return cap;
            }
        }
        if cost >= cap {
            return cap;
        }
        for (c_trait, c_vars, c_eff) in &imp.constraints {
            cost = cost
                .saturating_add(1)
                .saturating_add(Self::str_export_cost(c_trait))
                .saturating_add(c_vars.len());
            if let super::ConstraintEffect::Concrete(tags) = c_eff {
                for tag in tags {
                    cost = cost.saturating_add(Self::str_export_cost(&tag.name));
                    if cost >= cap {
                        return cap;
                    }
                }
            }
            if cost >= cap {
                return cap;
            }
        }
        let rem = cap.saturating_sub(cost);
        cost = cost.saturating_add(Self::ty_export_cost_capped(&imp.target_template, rem));
        cost.min(cap)
    }

    fn scheme_export_cost(sch: &Scheme, cap: usize) -> usize {
        let mut cost = 1usize
            .saturating_add(sch.ty_vars.len())
            .saturating_add(sch.row_vars.len())
            .saturating_add(sch.escape_sink_ty_vars.len())
            .saturating_add(sch.escape_sink_row_vars.len());
        if cost >= cap {
            return cap;
        }
        for bound in &sch.trait_bounds {
            cost = cost
                .saturating_add(1)
                .saturating_add(Self::str_export_cost(&bound.trait_name))
                .saturating_add(bound.ty_vars.len());
            if cost >= cap {
                return cap;
            }
        }
        for (_, lacks) in &sch.lacks_rows {
            cost = cost.saturating_add(1);
            for field in lacks {
                cost = cost.saturating_add(Self::str_export_cost(field));
                if cost >= cap {
                    return cap;
                }
            }
        }
        let rem = cap.saturating_sub(cost);
        cost = cost.saturating_add(Self::ty_export_cost_capped(&sch.ty, rem));
        if cost >= cap {
            return cap;
        }
        for (_, rc) in &sch.record_constraints {
            cost = cost.saturating_add(1);
            if cost >= cap {
                return cap;
            }
            for (k, fty) in &rc.fields {
                cost = cost.saturating_add(Self::str_export_cost(k));
                if cost >= cap {
                    return cap;
                }
                let rem = cap.saturating_sub(cost);
                cost = cost.saturating_add(Self::ty_export_cost_capped(fty, rem));
                if cost >= cap {
                    return cap;
                }
            }
            if let Some(ref hom) = rc.homogeneous {
                let rem = cap.saturating_sub(cost);
                cost = cost.saturating_add(Self::ty_export_cost_capped(hom, rem));
                if cost >= cap {
                    return cap;
                }
            }
        }
        for (_, hty) in &sch.homogeneous_rows {
            let rem = cap.saturating_sub(cost);
            cost = cost.saturating_add(Self::ty_export_cost_capped(hty, rem));
            if cost >= cap {
                return cap;
            }
        }
        cost.min(cap)
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_exports_recursive(
        &self,
        exports: &ModuleExports,
        id: ModuleId,
        canonical_name: String,
        is_builtin_std: bool,
        free_var_kinds: &mut BTreeMap<TyVarId, crate::common::VarKind>,
        free_record_constraints: &mut BTreeMap<TyVarId, RecordConstraint>,
        free_homogeneous_rows: &mut BTreeMap<RowVarId, Ty>,
        free_lacks_rows: &mut BTreeMap<RowVarId, BTreeSet<String>>,
        free_escape_sink_ty_vars: &mut BTreeSet<TyVarId>,
        free_escape_sink_row_vars: &mut BTreeSet<RowVarId>,
        visited_free_ty: &mut HashSet<TyVarId>,
        visited_free_row: &mut HashSet<RowVarId>,
        depth: usize,
        budget: &mut usize,
        span: &Span,
    ) -> Result<ModuleInterface, Syntax> {
        if depth > 128 {
            return Err(Syntax::error(
                "Module interface export exceeded complexity limit (possible exponential nested module re-export DAG)",
                span,
            ));
        }
        Self::debit_export_budget(budget, Self::str_export_cost(&canonical_name), span)?;
        let mut value_schemes = BTreeMap::new();
        let mut effect_exports = BTreeMap::new();
        for (name, sch) in &exports.schemes {
            Self::debit_export_budget(budget, Self::str_export_cost(name), span)?;
            let resolved = self.resolve_scheme_for_export(sch, budget, span)?;
            self.collect_scheme_free_constraints(
                &resolved,
                free_var_kinds,
                free_record_constraints,
                free_homogeneous_rows,
                free_lacks_rows,
                free_escape_sink_ty_vars,
                free_escape_sink_row_vars,
                visited_free_ty,
                visited_free_row,
                budget,
                span,
            )?;
            if let Ty::EffectHandle { tag, .. } = self.prune_ty(&resolved.ty) {
                let eff_cost =
                    Self::scheme_export_cost(&resolved, (*budget).saturating_add(1)).max(1);
                Self::debit_export_budget(
                    budget,
                    eff_cost.saturating_add(Self::str_export_cost(name)),
                    span,
                )?;
                let is_poly = self.effects.poly_effect_schemes.contains_key(&tag);
                effect_exports.insert(
                    name.clone(),
                    PortableEffectExport {
                        tag,
                        scheme: resolved.clone(),
                        is_poly,
                        is_builtin_std,
                    },
                );
            }
            value_schemes.insert(name.clone(), resolved);
        }

        let mut trait_exports = PortableTraitExports::default();
        for (tname, tdef) in &exports.traits.traits {
            let cost = Self::trait_def_export_cost(tdef, (*budget).saturating_add(1))
                .saturating_add(Self::str_export_cost(tname));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports
                .traits
                .insert(tname.clone(), tdef.to_portable());
        }
        for (mname, pair) in &exports.traits.method_to_trait {
            let cost = Self::str_export_cost(mname)
                .saturating_add(Self::str_export_cost(&pair.0))
                .saturating_add(Self::str_export_cost(&pair.1));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports
                .method_to_trait
                .insert(mname.clone(), pair.clone());
        }
        for imp in &exports.traits.impls {
            let cost = Self::impl_def_export_cost(imp, (*budget).saturating_add(1));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports.impls.push(imp.to_portable(id));
        }
        for (cname, cinfo) in &exports.traits.contracts {
            let cost = Self::str_export_cost(cname).saturating_add(Self::str_export_cost(&cinfo.0));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports.contracts.insert(cname.clone(), cinfo.clone());
        }
        let mut type_exports = BTreeMap::new();
        for (tname, (tdef, ctors)) in &exports.traits.types {
            let single_cost =
                Self::type_def_export_cost(tdef, ctors, (*budget).saturating_add(1))
                    .saturating_add(Self::str_export_cost(tname));
            Self::debit_export_budget(budget, single_cost.saturating_mul(2), span)?;
            let portable = tdef.to_portable();
            trait_exports
                .types
                .insert(tname.clone(), (portable.clone(), ctors.clone()));
            type_exports.insert(tname.clone(), (portable, ctors.clone()));
        }
        let mut internal_contract_defs = BTreeMap::new();
        for (qname, field_name, _kind) in &exports.internal_contracts {
            if let Some(cdef_ref) = self.scopes.canonical_type_defs.get(qname) {
                if !matches!(
                    cdef_ref,
                    TypeDef::Contract { .. }
                        | TypeDef::Record(super::RecordDef {
                            contract: Some(_),
                            ..
                        })
                ) {
                    Self::debit_export_budget(budget, 1, span)?;
                    continue;
                }
                let cost = Self::type_def_export_cost(cdef_ref, &[], (*budget).saturating_add(1))
                    .saturating_add(Self::str_export_cost(qname))
                    .saturating_add(Self::str_export_cost(field_name));
                Self::debit_export_budget(budget, cost, span)?;
                let mut portable = cdef_ref.to_portable();
                match &mut portable {
                    PortableTypeDef::Contract {
                        check_field_name, ..
                    } => {
                        *check_field_name = field_name.clone();
                    }
                    PortableTypeDef::Record(rec) => {
                        if rec.contract_field_name.is_some() {
                            rec.contract_field_name = Some(field_name.clone());
                        }
                    }
                    _ => unreachable!(),
                }
                internal_contract_defs.insert(qname.clone(), portable);
            } else {
                Self::debit_export_budget(budget, 1, span)?;
            }
        }
        let mut effect_aliases_cost = 0usize;
        for (aname, tags) in &exports.traits.effect_aliases {
            effect_aliases_cost = effect_aliases_cost.saturating_add(Self::str_export_cost(aname));
            for tag in tags {
                effect_aliases_cost =
                    effect_aliases_cost.saturating_add(Self::str_export_cost(&tag.name));
                if effect_aliases_cost > *budget {
                    break;
                }
            }
            if effect_aliases_cost > *budget {
                break;
            }
        }
        Self::debit_export_budget(budget, effect_aliases_cost, span)?;
        let effect_aliases: BTreeMap<String, Vec<EffectTag>> = exports
            .traits
            .effect_aliases
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();

        let mut nested = BTreeMap::new();
        for (sub_name, sub_exports) in &exports.nested {
            let name_cost = Self::str_export_cost(sub_name).saturating_add(
                1usize.saturating_add(
                    canonical_name
                        .len()
                        .saturating_add(1)
                        .saturating_add(sub_name.len())
                        / 64,
                ),
            );
            Self::debit_export_budget(budget, name_cost, span)?;
            let sub_iface = self.extract_exports_recursive(
                sub_exports,
                id,
                format!("{}.{}", canonical_name, sub_name),
                is_builtin_std,
                free_var_kinds,
                free_record_constraints,
                free_homogeneous_rows,
                free_lacks_rows,
                free_escape_sink_ty_vars,
                free_escape_sink_row_vars,
                visited_free_ty,
                visited_free_row,
                depth + 1,
                budget,
                span,
            )?;
            nested.insert(sub_name.clone(), sub_iface);
        }

        Ok(ModuleInterface {
            id,
            canonical_name,
            dep_order: Vec::new(),
            macros: MacroModule::default(),
            shape: PortableModuleShape::default(),
            value_schemes,
            free_var_kinds: BTreeMap::new(),
            free_record_constraints: BTreeMap::new(),
            free_homogeneous_rows: BTreeMap::new(),
            free_lacks_rows: BTreeMap::new(),
            free_escape_sink_ty_vars: BTreeSet::new(),
            free_escape_sink_row_vars: BTreeSet::new(),
            type_exports,
            trait_exports,
            internal_contract_defs,
            effect_exports,
            effect_aliases,
            nested,
            is_pure_init: exports.is_pure_init,
            is_builtin_std,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_scheme_free_constraints(
        &self,
        scheme: &Scheme,
        free_var_kinds: &mut BTreeMap<TyVarId, crate::common::VarKind>,
        free_record_constraints: &mut BTreeMap<TyVarId, RecordConstraint>,
        free_homogeneous_rows: &mut BTreeMap<RowVarId, Ty>,
        free_lacks_rows: &mut BTreeMap<RowVarId, BTreeSet<String>>,
        free_escape_sink_ty_vars: &mut BTreeSet<TyVarId>,
        free_escape_sink_row_vars: &mut BTreeSet<RowVarId>,
        visited_free_ty: &mut HashSet<TyVarId>,
        visited_free_row: &mut HashSet<RowVarId>,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let bound_ty: HashSet<TyVarId> = scheme.ty_vars.iter().map(|(id, _)| *id).collect();
        let bound_row: HashSet<RowVarId> = scheme.row_vars.iter().copied().collect();
        self.collect_free_vars_in_ty(
            &scheme.ty,
            &bound_ty,
            &bound_row,
            free_var_kinds,
            free_record_constraints,
            free_homogeneous_rows,
            free_lacks_rows,
            free_escape_sink_ty_vars,
            free_escape_sink_row_vars,
            visited_free_ty,
            visited_free_row,
            0,
            budget,
            span,
        )?;
        for (_, rc) in &scheme.record_constraints {
            for fty in rc.fields.values() {
                self.collect_free_vars_in_ty(
                    fty,
                    &bound_ty,
                    &bound_row,
                    free_var_kinds,
                    free_record_constraints,
                    free_homogeneous_rows,
                    free_lacks_rows,
                    free_escape_sink_ty_vars,
                    free_escape_sink_row_vars,
                    visited_free_ty,
                    visited_free_row,
                    0,
                    budget,
                    span,
                )?;
            }
            if let Some(ref hom) = rc.homogeneous {
                self.collect_free_vars_in_ty(
                    hom,
                    &bound_ty,
                    &bound_row,
                    free_var_kinds,
                    free_record_constraints,
                    free_homogeneous_rows,
                    free_lacks_rows,
                    free_escape_sink_ty_vars,
                    free_escape_sink_row_vars,
                    visited_free_ty,
                    visited_free_row,
                    0,
                    budget,
                    span,
                )?;
            }
        }
        for (_, hty) in &scheme.homogeneous_rows {
            self.collect_free_vars_in_ty(
                hty,
                &bound_ty,
                &bound_row,
                free_var_kinds,
                free_record_constraints,
                free_homogeneous_rows,
                free_lacks_rows,
                free_escape_sink_ty_vars,
                free_escape_sink_row_vars,
                visited_free_ty,
                visited_free_row,
                0,
                budget,
                span,
            )?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_free_vars_in_ty(
        &self,
        ty: &Ty,
        bound_ty: &HashSet<TyVarId>,
        bound_row: &HashSet<RowVarId>,
        free_var_kinds: &mut BTreeMap<TyVarId, crate::common::VarKind>,
        free_record_constraints: &mut BTreeMap<TyVarId, RecordConstraint>,
        free_homogeneous_rows: &mut BTreeMap<RowVarId, Ty>,
        free_lacks_rows: &mut BTreeMap<RowVarId, BTreeSet<String>>,
        free_escape_sink_ty_vars: &mut BTreeSet<TyVarId>,
        free_escape_sink_row_vars: &mut BTreeSet<RowVarId>,
        visited_free_ty: &mut HashSet<TyVarId>,
        visited_free_row: &mut HashSet<RowVarId>,
        depth: usize,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > 128 {
            return Err(Syntax::error(
                "Module interface export exceeded complexity limit (deeply nested free variable constraint)",
                span,
            ));
        }
        Self::debit_export_budget(budget, 1, span)?;
        match ty {
            Ty::Var(id) if !bound_ty.contains(id) => {
                if !visited_free_ty.insert(*id) {
                    return Ok(());
                }
                if self.effects.escape_sink_ty_vars.contains_key(id) {
                    free_escape_sink_ty_vars.insert(*id);
                }
                if let Some(TyVarState::Unbound { kind, record, .. }) = self.arena.ty_vars.get(id.0)
                {
                    free_var_kinds.insert(*id, *kind);
                    if let Some(rc) = record {
                        if !free_record_constraints.contains_key(id) {
                            let resolved_rc =
                                self.resolve_record_constraint_export(rc, budget, span)?;
                            free_record_constraints.insert(*id, resolved_rc.clone());
                            for fty in resolved_rc.fields.values() {
                                self.collect_free_vars_in_ty(
                                    fty,
                                    bound_ty,
                                    bound_row,
                                    free_var_kinds,
                                    free_record_constraints,
                                    free_homogeneous_rows,
                                    free_lacks_rows,
                                    free_escape_sink_ty_vars,
                                    free_escape_sink_row_vars,
                                    visited_free_ty,
                                    visited_free_row,
                                    depth + 1,
                                    budget,
                                    span,
                                )?;
                            }
                            if let Some(ref hom) = resolved_rc.homogeneous {
                                self.collect_free_vars_in_ty(
                                    hom,
                                    bound_ty,
                                    bound_row,
                                    free_var_kinds,
                                    free_record_constraints,
                                    free_homogeneous_rows,
                                    free_lacks_rows,
                                    free_escape_sink_ty_vars,
                                    free_escape_sink_row_vars,
                                    visited_free_ty,
                                    visited_free_row,
                                    depth + 1,
                                    budget,
                                    span,
                                )?;
                            }
                        }
                    }
                }
                Ok(())
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                for x in xs {
                    self.collect_free_vars_in_ty(
                        x,
                        bound_ty,
                        bound_row,
                        free_var_kinds,
                        free_record_constraints,
                        free_homogeneous_rows,
                        free_lacks_rows,
                        free_escape_sink_ty_vars,
                        free_escape_sink_row_vars,
                        visited_free_ty,
                        visited_free_row,
                        depth + 1,
                        budget,
                        span,
                    )?;
                }
                Ok(())
            }
            Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => self.collect_free_vars_in_ty(
                e,
                bound_ty,
                bound_row,
                free_var_kinds,
                free_record_constraints,
                free_homogeneous_rows,
                free_lacks_rows,
                free_escape_sink_ty_vars,
                free_escape_sink_row_vars,
                visited_free_ty,
                visited_free_row,
                depth + 1,
                budget,
                span,
            ),
            Ty::Map(k, v) => {
                self.collect_free_vars_in_ty(
                    k,
                    bound_ty,
                    bound_row,
                    free_var_kinds,
                    free_record_constraints,
                    free_homogeneous_rows,
                    free_lacks_rows,
                    free_escape_sink_ty_vars,
                    free_escape_sink_row_vars,
                    visited_free_ty,
                    visited_free_row,
                    depth + 1,
                    budget,
                    span,
                )?;
                self.collect_free_vars_in_ty(
                    v,
                    bound_ty,
                    bound_row,
                    free_var_kinds,
                    free_record_constraints,
                    free_homogeneous_rows,
                    free_lacks_rows,
                    free_escape_sink_ty_vars,
                    free_escape_sink_row_vars,
                    visited_free_ty,
                    visited_free_row,
                    depth + 1,
                    budget,
                    span,
                )
            }
            Ty::Function { arg, ret, effect } => {
                self.collect_free_vars_in_ty(
                    arg,
                    bound_ty,
                    bound_row,
                    free_var_kinds,
                    free_record_constraints,
                    free_homogeneous_rows,
                    free_lacks_rows,
                    free_escape_sink_ty_vars,
                    free_escape_sink_row_vars,
                    visited_free_ty,
                    visited_free_row,
                    depth + 1,
                    budget,
                    span,
                )?;
                self.collect_free_vars_in_ty(
                    ret,
                    bound_ty,
                    bound_row,
                    free_var_kinds,
                    free_record_constraints,
                    free_homogeneous_rows,
                    free_lacks_rows,
                    free_escape_sink_ty_vars,
                    free_escape_sink_row_vars,
                    visited_free_ty,
                    visited_free_row,
                    depth + 1,
                    budget,
                    span,
                )?;
                let mut cur_eff = effect;
                while let crate::common::EffectRow::Extend { tail, .. } = cur_eff {
                    Self::debit_export_budget(budget, 1, span)?;
                    cur_eff = tail;
                }
                if let crate::common::EffectRow::Var(rv) = cur_eff {
                    if !bound_row.contains(rv)
                        && visited_free_row.insert(*rv)
                        && self.effects.escape_sink_row_vars.contains_key(rv)
                    {
                        free_escape_sink_row_vars.insert(*rv);
                    }
                }
                Ok(())
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.collect_free_vars_in_ty(
                    arg,
                    bound_ty,
                    bound_row,
                    free_var_kinds,
                    free_record_constraints,
                    free_homogeneous_rows,
                    free_lacks_rows,
                    free_escape_sink_ty_vars,
                    free_escape_sink_row_vars,
                    visited_free_ty,
                    visited_free_row,
                    depth + 1,
                    budget,
                    span,
                )?;
                self.collect_free_vars_in_ty(
                    ret,
                    bound_ty,
                    bound_row,
                    free_var_kinds,
                    free_record_constraints,
                    free_homogeneous_rows,
                    free_lacks_rows,
                    free_escape_sink_ty_vars,
                    free_escape_sink_row_vars,
                    visited_free_ty,
                    visited_free_row,
                    depth + 1,
                    budget,
                    span,
                )
            }
            Ty::Record(row) | Ty::Variant(row) => self.collect_free_vars_in_field_row(
                row,
                bound_ty,
                bound_row,
                free_var_kinds,
                free_record_constraints,
                free_homogeneous_rows,
                free_lacks_rows,
                free_escape_sink_ty_vars,
                free_escape_sink_row_vars,
                visited_free_ty,
                visited_free_row,
                depth + 1,
                budget,
                span,
            ),
            _ => Ok(()),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_free_vars_in_field_row(
        &self,
        row: &FieldRow,
        bound_ty: &HashSet<TyVarId>,
        bound_row: &HashSet<RowVarId>,
        free_var_kinds: &mut BTreeMap<TyVarId, crate::common::VarKind>,
        free_record_constraints: &mut BTreeMap<TyVarId, RecordConstraint>,
        free_homogeneous_rows: &mut BTreeMap<RowVarId, Ty>,
        free_lacks_rows: &mut BTreeMap<RowVarId, BTreeSet<String>>,
        free_escape_sink_ty_vars: &mut BTreeSet<TyVarId>,
        free_escape_sink_row_vars: &mut BTreeSet<RowVarId>,
        visited_free_ty: &mut HashSet<TyVarId>,
        visited_free_row: &mut HashSet<RowVarId>,
        depth: usize,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > 128 {
            return Err(Syntax::error(
                "Module interface export exceeded complexity limit (deeply nested row constraint)",
                span,
            ));
        }
        // Iterate flat `FieldRow::Extend` spines at constant `depth` so wide
        // records (>= 128 fields) never hit the nesting depth cap while each
        // field label and value still charges `budget` and increments `depth`
        // only when recursing into nested field types.
        let mut cur = row;
        while let FieldRow::Extend { label, ty, tail } = cur {
            Self::debit_export_budget(budget, Self::str_export_cost(label), span)?;
            self.collect_free_vars_in_ty(
                ty,
                bound_ty,
                bound_row,
                free_var_kinds,
                free_record_constraints,
                free_homogeneous_rows,
                free_lacks_rows,
                free_escape_sink_ty_vars,
                free_escape_sink_row_vars,
                visited_free_ty,
                visited_free_row,
                depth + 1,
                budget,
                span,
            )?;
            cur = tail;
        }
        Self::debit_export_budget(budget, 1, span)?;
        match cur {
            FieldRow::Empty => Ok(()),
            FieldRow::Var(rv) if !bound_row.contains(rv) => {
                if !visited_free_row.insert(*rv) {
                    return Ok(());
                }
                if self.effects.escape_sink_row_vars.contains_key(rv) {
                    free_escape_sink_row_vars.insert(*rv);
                }
                if let Some(RowVarState::UnboundField {
                    homogeneous, lacks, ..
                }) = self.arena.row_vars.get(rv.0)
                {
                    if let Some(hom) = homogeneous {
                        if !free_homogeneous_rows.contains_key(rv) {
                            let resolved_hom = self.resolve_ty_export(hom, budget, span)?;
                            free_homogeneous_rows.insert(*rv, resolved_hom.clone());
                            self.collect_free_vars_in_ty(
                                &resolved_hom,
                                bound_ty,
                                bound_row,
                                free_var_kinds,
                                free_record_constraints,
                                free_homogeneous_rows,
                                free_lacks_rows,
                                free_escape_sink_ty_vars,
                                free_escape_sink_row_vars,
                                visited_free_ty,
                                visited_free_row,
                                depth + 1,
                                budget,
                                span,
                            )?;
                        }
                    }
                    if !lacks.is_empty() && !free_lacks_rows.contains_key(rv) {
                        let mut lacks_cost = 1usize;
                        for f in lacks {
                            lacks_cost = lacks_cost.saturating_add(Self::str_export_cost(f));
                            if lacks_cost > *budget {
                                break;
                            }
                        }
                        Self::debit_export_budget(budget, lacks_cost, span)?;
                        free_lacks_rows.insert(*rv, lacks.clone());
                    }
                }
                Ok(())
            }
            FieldRow::Var(_) | FieldRow::Extend { .. } => Ok(()),
        }
    }
}
