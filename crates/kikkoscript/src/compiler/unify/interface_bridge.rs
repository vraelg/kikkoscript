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
            CompileKey, ElabNamesSummary, InterfaceHash, ModuleId, ModuleInterface, PortableAdtDef,
            PortableEffectExport, PortableImplDef, PortableModuleShape, PortableRecordDef,
            PortableTraitDef, PortableTraitExports, PortableTypeDef, PortableTypeExpr,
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
    AdtDef, DictAccess, ModuleExports, ModuleExportsData, ModuleImportCtx, ModuleOrigin, RecordDef,
    RowVarState,
    TraitPlan, TyVarState, TypeDef, TypedSideTable, Unifier,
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
    pub compile_key: CompileKey,
    pub provenance_id: ModuleId,
    pub canonical_name: String,
    pub dep_order: Vec<(String, ModuleId)>,
    pub macros: MacroModule,
    pub shape: PortableModuleShape,
    pub grammar_schemas: crate::compiler::interface::ModuleGrammarSchemas,
    pub is_builtin_std: bool,
    pub deps_all_pure: bool,
    pub deps_have_escaping_mut_factory: bool,
    pub deps_have_module_init_mut: bool,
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
    pub(super) fn to_portable(&self) -> PortableTypeDef {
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
                defaults: if rec.is_opaque && rec.sealed {
                    BTreeMap::new()
                } else {
                    rec.defaults
                        .iter()
                        .map(|(k, v)| (k.clone(), (**v).clone()))
                        .collect()
                },
                is_opaque: rec.is_opaque,
                sealed: rec.sealed,
                contract_field_name: rec.contract.as_ref().map(|(_, f)| f.clone()),
            }),
            TypeDef::Alias {
                name,
                qualified_name,
                param_count,
                target,
            } => PortableTypeDef::Alias {
                name: name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: *param_count,
                target: target.clone(),
            },
            TypeDef::Contract {
                name,
                qualified_name,
                param_count,
                base,
                check_field_name,
                kind,
                ..
            } => PortableTypeDef::Contract {
                name: name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: *param_count,
                base: base.clone(),
                check_field_name: check_field_name.clone(),
                kind: *kind,
            },
        }
    }

    pub(super) fn from_portable(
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
                defaults: if rec.is_opaque && rec.sealed {
                    Arc::new(BTreeMap::new())
                } else {
                    Arc::new(
                        rec.defaults
                            .iter()
                            .map(|(k, v)| (k.clone(), Arc::new(v.clone())))
                            .collect(),
                    )
                },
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
            } => TypeDef::Alias {
                name: name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: *param_count,
                target: target.clone(),
            },
            PortableTypeDef::Contract {
                name,
                qualified_name,
                param_count,
                base,
                check_field_name,
                kind,
            } => TypeDef::Contract {
                name: name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: *param_count,
                base: base.clone(),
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
            is_canonical_eq: self.is_canonical_eq,
            has_canonical_eq_sig: self.has_canonical_eq_sig,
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
            is_canonical_eq: p.is_canonical_eq,
            has_canonical_eq_sig: p.has_canonical_eq_sig,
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
                .or_else(|| opts.extract_module.as_ref().map(|s| s.provenance_id))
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
                                )?;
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
                                            Arc::new(ModuleExports::from_schemes(field_schemes)),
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
                    &fallback_span,
                )?;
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
                        let (mty, exports) = self.infer_module_detailed(sm, &root_eff, false)?;
                        let non_exp = exports.is_pure_init;
                        (mty, Some(exports), non_exp)
                    }
                    SST::Base(Base::Block(stmts)) if !stmts.is_empty() => {
                        let last_idx = stmts.len() - 1;
                        if let SST::ScopedModule(sm) = &stmts[last_idx].item {
                            for stmt in &stmts[..last_idx] {
                                let _ = self.infer(stmt, &root_eff)?;
                            }
                            let (mty, exports) = self.infer_module_detailed(sm, &root_eff, false)?;
                            let non_exp = exports.is_pure_init;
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

        let (mut top_wanted, top_smartmatches, top_tuple_indices) = self.pop_wanted_frame();
        self.finalize_top_level_deferred(
            top_smartmatches,
            top_tuple_indices,
            &mut top_wanted,
        )?;
        self.verify_residual_host_effects(&root_eff, opts.host_effect_sigs)?;
        self.improve_wanted_slice(&top_wanted)?;
        let scheme = self.generalize_checked(&ty, &target.span)?;
        let _ = self.resolve_wanted_for_scope(top_wanted, None, None, None, true)?;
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
                    &effects,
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
            free_dynamic_record_rows: iface.free_dynamic_record_rows.clone(),
        }
    }

    fn import_external_module_param(
        &mut self,
        iface: &ModuleInterface,
        sym: UniqueSymbol,
        is_std_root: bool,
        needed_value_names: Option<&HashSet<String>>,
        fallback_span: &Span,
    ) -> Result<Arc<ModuleExports>, Syntax> {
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
            fallback_span,
        )?;
        self.register_interface_effects_recursive(iface, &exports, fallback_span);
        Ok(exports)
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
        let Some(exports) = self.scopes.modules.get(&sym).cloned() else {
            return Ok(Ty::Record(FieldRow::Empty));
        };
        if exports.has_opaque_module_ty_in_subtree
            || super::has_std_map_path_exports(&exports.std_map_path_exports)
            || !exports.traits.method_to_trait.is_empty()
            || exports
                .schemes
                .values()
                .any(|sch| !sch.trait_bounds.is_empty())
        {
            return Ok(super::std_map_path_module_ty());
        }
        let mut fields = BTreeMap::new();
        for (name, scheme) in &exports.schemes {
            let fty = if exports.nested.get(name).is_some_and(|sub| {
                sub.has_opaque_module_ty_in_subtree
                    || super::has_std_map_path_exports(&sub.std_map_path_exports)
            }) {
                super::std_map_path_module_ty()
            } else {
                self.instantiate(scheme, span)?
            };
            fields.insert(name.clone(), fty);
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
        span: &Span,
    ) -> Result<Arc<ModuleExports>, Syntax> {
        let mut schemes = HashMap::new();
        if let Some(needed) = needed_value_names {
            for name in needed {
                if let Some(ext_sch) = iface.value_schemes.get(name) {
                    let imported = self.import_scheme_with_ctx(ext_sch, ctx, span)?;
                    schemes.insert(name.clone(), imported);
                }
            }
            for eff_name in iface.effect_exports.keys() {
                if !schemes.contains_key(eff_name) {
                    if let Some(ext_sch) = iface.value_schemes.get(eff_name) {
                        let imported = self.import_scheme_with_ctx(ext_sch, ctx, span)?;
                        schemes.insert(eff_name.clone(), imported);
                    }
                }
            }
        } else {
            for (name, ext_sch) in &iface.value_schemes {
                let imported = self.import_scheme_with_ctx(ext_sch, ctx, span)?;
                schemes.insert(name.clone(), imported);
            }
        }

        let mut traits = ModuleTraitExports::default();
        for (tname, ptdef) in &iface.trait_exports.traits {
            traits
                .traits
                .insert(tname.clone(), TraitDef::from_portable(ptdef));
        }
        for (tname, ptdef) in &iface.trait_exports.backing_traits {
            traits
                .backing_traits
                .insert(tname.clone(), TraitDef::from_portable(ptdef));
        }
        for (mname, pair) in &iface.trait_exports.method_to_trait {
            traits.method_to_trait.insert(mname.clone(), pair.clone());
        }
        for pimp in &iface.trait_exports.impls {
            traits
                .impls
                .push(Arc::new(ImplDef::from_portable(pimp, root_sym, path)));
        }
        for (cname, cinfo) in &iface.trait_exports.contracts {
            traits.contracts.insert(cname.clone(), cinfo.clone());
        }
        let mut internal_contracts: Vec<(String, String, super::ContractKind)> = Vec::new();
        let mut seen_internal_qnames: HashSet<String> = HashSet::new();
        let mut register_imported_typedef = |unifier: &mut Self,
                                             qname: Option<&str>,
                                             ptdef: &PortableTypeDef|
         -> TypeDef {
            let tdef = TypeDef::from_portable(ptdef, root_sym, path);
            let canonical_qname = qname
                .map(str::to_string)
                .unwrap_or_else(|| tdef.qualified_name().to_string());
            let contract_entry = match &tdef {
                TypeDef::Contract {
                    check_field_name,
                    kind,
                    ..
                } => Some((check_field_name.clone(), *kind)),
                TypeDef::Record(rec) => rec
                    .contract
                    .as_ref()
                    .map(|(_, field)| (field.clone(), super::ContractKind::Fn)),
                _ => None,
            };
            if let Some((check_field_name, kind)) = contract_entry {
                if seen_internal_qnames.insert(canonical_qname.clone()) {
                    internal_contracts.push((canonical_qname.clone(), check_field_name, kind));
                }
            }
            unifier
                .scopes
                .canonical_type_defs
                .insert(canonical_qname, tdef.clone());
            unifier.bump_variance_epoch();
            tdef
        };
        for (tname, (ptdef, ctors)) in &iface.trait_exports.types {
            let tdef = register_imported_typedef(self, None, ptdef);
            traits.types.insert(tname.clone(), (tdef, ctors.clone()));
        }
        // Also ensure top-level `type_exports` are present on `traits.types`.
        for (tname, (ptdef, ctors)) in &iface.type_exports {
            if traits.types.contains_key(tname) {
                continue;
            }
            let tdef = register_imported_typedef(self, None, ptdef);
            traits.types.insert(tname.clone(), (tdef, ctors.clone()));
        }
        // Import hidden runtime contract definitions ONLY into
        // `canonical_type_defs` and `internal_contracts` (never `traits.types`
        // or `type_defs`), keeping private contract names unimportable while
        // allowing exported aliases/ADTs/derived contracts to check cleanly.
        for (qname, ptdef) in &iface.internal_contract_defs {
            let _ = register_imported_typedef(self, Some(qname), ptdef);
        }
        // Import referenced private nominal definitions strictly into
        // `canonical_type_defs` (never `traits.types` or `type_defs`), preserving
        // module privacy while registering canonical identities, sealing, and
        // exact parameter variance without overwriting existing canonical entries.
        for (qname, ptdef) in &iface.internal_nominal_defs {
            if !self.scopes.canonical_type_defs.contains_key(qname) {
                let tdef = TypeDef::from_portable(ptdef, None, &[]);
                self.scopes
                    .canonical_type_defs
                    .insert(qname.clone(), tdef);
                self.bump_variance_epoch();
            }
        }
        for (aname, tags) in &iface.effect_aliases {
            traits.effect_aliases.insert(aname.clone(), tags.clone());
        }

        let mut nested: HashMap<String, Arc<ModuleExports>> = HashMap::new();
        for (sub_name, sub_iface) in &iface.nested {
            let mut sub_path = path.to_vec();
            sub_path.push(sub_name.clone());
            let sub_exports = if sub_iface.id == iface.id {
                self.import_module_interface_exports(
                    sub_iface, root_sym, &sub_path, ctx, None, span,
                )?
            } else {
                let mut sub_ctx = Self::new_import_ctx(sub_iface);
                self.import_module_interface_exports(
                    sub_iface,
                    root_sym,
                    &sub_path,
                    &mut sub_ctx,
                    None,
                    span,
                )?
            };
            nested.insert(sub_name.clone(), sub_exports);
        }

        let std_map_path_exports: HashMap<String, u8> = if let Some(needed) = needed_value_names {
            iface
                .std_map_path_exports
                .iter()
                .filter(|(name, _)| needed.contains(name.as_str()))
                .map(|(k, &v)| (k.clone(), v))
                .collect()
        } else {
            iface
                .std_map_path_exports
                .iter()
                .map(|(k, &v)| (k.clone(), v))
                .collect()
        };
        let has_contracts_in_subtree = !traits.contracts.is_empty()
            || !internal_contracts.is_empty()
            || nested.values().any(|sub| sub.has_contracts_in_subtree);
        let has_std_map_path_in_subtree = !std_map_path_exports.is_empty()
            || nested.values().any(|sub| sub.has_std_map_path_in_subtree);
        let has_opaque_module_ty_in_subtree =
            super::has_std_map_path_exports(&std_map_path_exports)
                || !traits.method_to_trait.is_empty()
                || iface
                    .value_schemes
                    .values()
                    .any(|sch| !sch.trait_bounds.is_empty())
                || schemes.values().any(|sch| {
                    !sch.trait_bounds.is_empty()
                        || matches!(
                            self.prune_ty(&sch.ty),
                            Ty::Named(ref qn, _) if qn == super::STD_MAP_PATH_MODULE_TY_NAME
                        )
                })
                || nested
                    .values()
                    .any(|sub| sub.has_opaque_module_ty_in_subtree);
        Ok(Arc::new(ModuleExports::new(
            ModuleExportsData {
                schemes,
                traits,
                nested,
                internal_contracts,
                is_pure_init: iface.is_pure_init,
                has_module_init_mut: iface.has_module_init_mut,
                init_executes_call: false,
                has_escaping_mut_factory: iface.has_escaping_mut_factory,
                expose_types_to_outer: false,
                has_contracts_in_subtree,
                std_map_path_exports,
                has_std_map_path_in_subtree,
                has_opaque_module_ty_in_subtree,
            },
            ModuleOrigin::BuiltinOrEnv,
        )))
    }

    pub(super) fn open_interface_top_level(
        &mut self,
        iface: &ModuleInterface,
        root_sym: Option<UniqueSymbol>,
        exports: &ModuleExports,
        span: &Span,
    ) -> Result<(), Syntax> {
        for (tname, (tdef, ctors)) in &exports.traits.types {
            if root_sym.is_none()
                && matches!(
                    tdef,
                    TypeDef::Contract { .. }
                        | TypeDef::Record(super::RecordDef {
                            contract: Some(_),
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
            self.scopes.type_defs.insert(tname.clone(), tdef.clone());
            for (ctor, adt) in ctors {
                self.scopes.ctor_to_adt.insert(ctor.clone(), adt.clone());
            }
        }
        self.open_interface_effects_recursive(iface, exports, span, true)?;
        for (aname, tags) in &iface.effect_aliases {
            self.effects.effect_aliases.insert(aname.clone(), tags.clone());
        }
        for (tname, tdef) in &exports.traits.traits {
            self.traits.trait_defs.insert(tname.clone(), tdef.clone());
        }
        for (tname, tdef) in &exports.traits.backing_traits {
            let cost = Self::trait_def_clone_cost_capped(
                tdef,
                self.limits.resolve_type_budget.saturating_add(1),
            );
            Self::debit_resolve_type_budget(
                &mut self.limits.resolve_type_budget,
                cost,
                span,
            )?;
            self.insert_scoped_backing_trait_def(tname.clone(), tdef.clone());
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
            self.traits.impl_defs.reserve(exports.traits.impls.len());
            for imp in &exports.traits.impls {
                self.push_impl_def(Arc::clone(imp));
            }
        } else {
            for imp in &exports.traits.impls {
                let trait_name_cost = super::cost::str_cost(&imp.trait_name);
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    trait_name_cost,
                    "Type inference exceeded unification complexity limit while opening module interface impls",
                    span,
                )?;
                let is_eq_trait = imp.trait_name == "Eq";
                let mut same_origin = false;
                let mut local_tmpl_cost: Option<usize> = None;
                if let Some(bucket) = self.traits.impl_by_trait.get(&imp.trait_name) {
                    let bucket_slice: &[usize] = bucket.as_slice();
                    if !bucket_slice.is_empty() {
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            bucket_slice.len(),
                            "Type inference exceeded unification complexity limit while opening module interface impls",
                            span,
                        )?;
                    }
                    for &idx in bucket_slice {
                        let e = &self.traits.impl_defs[idx];
                        if is_eq_trait && e.has_canonical_eq_sig != imp.has_canonical_eq_sig {
                            continue;
                        }
                        if imp.origin.0 != ModuleId::LOCAL {
                            if e.origin.0 == imp.origin.0 && e.origin.1.len() == imp.origin.1.len()
                            {
                                super::cost::charge_unify_steps(
                                    &mut self.limits.unify_steps,
                                    super::cost::str_cost(&imp.origin.1),
                                    "Type inference exceeded unification complexity limit while opening module interface impls",
                                    span,
                                )?;
                                if e.origin.1 == imp.origin.1 {
                                    same_origin = true;
                                    break;
                                }
                            }
                        } else if e.origin.0 == ModuleId::LOCAL
                            && e.dict_field_name.len() == imp.dict_field_name.len()
                        {
                            super::cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                super::cost::str_cost(&imp.dict_field_name),
                                "Type inference exceeded unification complexity limit while opening module interface impls",
                                span,
                            )?;
                            if e.dict_field_name == imp.dict_field_name {
                                let rem =
                                    super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                                let imp_cost = *local_tmpl_cost.get_or_insert_with(|| {
                                    super::cost::ty_cost_capped(
                                        &imp.target_template,
                                        rem.saturating_add(1),
                                    )
                                });
                                let e_cost = super::cost::ty_cost_capped(
                                    &e.target_template,
                                    rem.saturating_add(1),
                                );
                                let cmp_cost = imp_cost.min(e_cost).max(1);
                                super::cost::charge_unify_steps(
                                    &mut self.limits.unify_steps,
                                    cmp_cost,
                                    "Type inference exceeded unification complexity limit while opening module interface impls",
                                    span,
                                )?;
                                if e.target_template == imp.target_template {
                                    same_origin = true;
                                    break;
                                }
                            }
                        }
                    }
                }
                if same_origin {
                    continue;
                }
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    trait_name_cost,
                    "Type inference exceeded unification complexity limit while opening module interface impls",
                    span,
                )?;
                let is_canon_eq = is_eq_trait && imp.has_canonical_eq_sig;
                if is_canon_eq {
                    let coh_bucket_len = self
                        .traits
                        .impl_by_trait
                        .get("Eq")
                        .map_or(0, Vec::len);
                    for bpos in 0..coh_bucket_len {
                        let idx = self.traits.impl_by_trait.get("Eq").unwrap()[bpos];
                        if !self.traits.impl_defs[idx].has_canonical_eq_sig {
                            super::cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                1,
                                "Type inference exceeded unification complexity limit while opening module interface impls",
                                span,
                            )?;
                            continue;
                        }
                        let existing = Arc::clone(&self.traits.impl_defs[idx]);
                        let scan_cost = Self::eq_head_scan_cost(
                            &existing.target_template,
                            &imp.target_template,
                        );
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            scan_cost,
                            "Type inference exceeded unification complexity limit while opening module interface impls",
                            span,
                        )?;
                        if self.canonical_eq_impl_overlaps_target(
                            &existing.target_template,
                            &imp.target_template,
                            span,
                        )? {
                            return Err(Syntax::error(
                                &format!(
                                    "Conflicting `impl` of trait `{}` for `{}`",
                                    imp.trait_name, imp.target_template
                                ),
                                span,
                            ));
                        }
                    }
                } else {
                    let mut imp_cost_cache = local_tmpl_cost;
                    if let Some(bucket) = self.traits.impl_by_trait.get(&imp.trait_name) {
                        for &idx in bucket.as_slice() {
                            let existing = &self.traits.impl_defs[idx];
                            if is_eq_trait && existing.has_canonical_eq_sig {
                                super::cost::charge_unify_steps(
                                    &mut self.limits.unify_steps,
                                    1,
                                    "Type inference exceeded unification complexity limit while opening module interface impls",
                                    span,
                                )?;
                                continue;
                            }
                            let rem =
                                super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                            let cap = rem.saturating_add(1);
                            let imp_cost = *imp_cost_cache.get_or_insert_with(|| {
                                super::cost::ty_cost_capped(&imp.target_template, cap)
                            });
                            let existing_cost =
                                super::cost::ty_cost_capped(&existing.target_template, cap);
                            let overlap_cost = existing_cost.saturating_add(imp_cost).max(1);
                            super::cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                overlap_cost,
                                "Type inference exceeded unification complexity limit while opening module interface impls",
                                span,
                            )?;
                            if self.impl_targets_overlap(
                                &existing.target_template,
                                existing.param_count,
                                &imp.target_template,
                                imp.param_count,
                            ) {
                                return Err(Syntax::error(
                                    &format!(
                                        "Conflicting `impl` of trait `{}` for `{}`",
                                        imp.trait_name, imp.target_template
                                    ),
                                    span,
                                ));
                            }
                        }
                    }
                }
                self.push_impl_def(Arc::clone(imp));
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
    ) -> Result<(), Syntax> {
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
                    let imported_sch =
                        self.import_scheme_with_ctx(&eff_exp.scheme, &mut ctx, span)?;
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
        // inside `net = module do ... end`), expose nested effect tag names so
        // `can Tcp-Open` resolves identically to monolithic compilation.
        if is_root && iface.is_builtin_std {
            for (sub_name, sub_iface) in &iface.nested {
                if let Some(sub_exports) = exports.nested.get(sub_name) {
                    self.open_interface_effects_recursive(sub_iface, sub_exports, span, true)?;
                }
            }
        }
        Ok(())
    }

    fn build_module_interface(
        &self,
        exports: &ModuleExports,
        spec: &ExtractModuleSpec,
        effect_aliases: BTreeMap<String, Vec<EffectTag>>,
        init_effects: &BTreeSet<EffectTag>,
        is_pure_init: bool,
        span: &Span,
    ) -> Result<ModuleInterface, Syntax> {
        let mut free_acc = FreeConstraintAcc::default();
        let mut budget = super::MAX_UNIFY_STEPS;
        let mut iface = self.extract_exports_recursive(
            exports,
            Some(&spec.grammar_schemas),
            spec.id,
            spec.provenance_id,
            spec.canonical_name.clone(),
            spec.is_builtin_std,
            spec.deps_have_escaping_mut_factory,
            &mut free_acc,
            0,
            &mut budget,
            span,
        )?;
        iface.compile_key = spec.compile_key;
        iface.dep_order = spec.dep_order.clone();
        iface.macros = spec.macros.clone();
        iface.shape = Arc::new(spec.shape.clone());
        iface.effect_aliases = effect_aliases;
        iface.init_effects = init_effects.clone();
        iface.is_pure_init = is_pure_init;
        let has_escaping_mut_factory =
            exports.has_escaping_mut_factory || spec.deps_have_escaping_mut_factory;
        let has_module_init_mut = exports.has_module_init_mut
            || spec.deps_have_module_init_mut
            || (exports.init_executes_call && has_escaping_mut_factory);
        iface.has_escaping_mut_factory = has_escaping_mut_factory;
        iface.has_module_init_mut = has_module_init_mut;
        iface.free_var_kinds = free_acc.var_kinds;
        iface.free_record_constraints = free_acc.record_constraints;
        iface.free_homogeneous_rows = free_acc.homogeneous_rows;
        iface.free_lacks_rows = free_acc.lacks_rows;
        iface.free_escape_sink_ty_vars = free_acc.escape_sink_ty_vars;
        iface.free_escape_sink_row_vars = free_acc.escape_sink_row_vars;
        iface.free_dynamic_record_rows = free_acc.dynamic_record_rows;
        if !iface.free_record_constraints.is_empty() || !iface.free_homogeneous_rows.is_empty() {
            let exported_qnames: HashSet<String> = iface
                .type_exports
                .values()
                .map(|(ptdef, _)| ptdef.qualified_name().to_string())
                .collect();
            let mut worklist: Vec<String> = Vec::new();
            let mut seen_qnames: HashSet<String> = HashSet::new();
            for rc in iface.free_record_constraints.values() {
                for fty in rc.fields.values() {
                    Self::enqueue_named_in_ty(fty, &mut worklist, &mut seen_qnames, &mut budget, span)?;
                }
                if let Some(ref hom) = rc.homogeneous {
                    Self::enqueue_named_in_ty(hom, &mut worklist, &mut seen_qnames, &mut budget, span)?;
                }
            }
            for hty in iface.free_homogeneous_rows.values() {
                Self::enqueue_named_in_ty(hty, &mut worklist, &mut seen_qnames, &mut budget, span)?;
            }
            self.drain_internal_nominal_worklist(
                &mut worklist,
                &mut seen_qnames,
                &exported_qnames,
                &iface.internal_contract_defs,
                &mut iface.internal_nominal_defs,
                &mut budget,
                span,
            )?;
        }
        iface.refresh_elab_summary();
        iface.refresh_interface_hash();
        Ok(iface)
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_exports_recursive(
        &self,
        exports: &ModuleExports,
        parsed_grammars: Option<&crate::compiler::interface::ModuleGrammarSchemas>,
        id: ModuleId,
        provenance_id: ModuleId,
        canonical_name: String,
        is_builtin_std: bool,
        deps_have_escaping_mut_factory: bool,
        free_acc: &mut FreeConstraintAcc,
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
        Self::debit_export_budget(budget, Self::ty_str_cost(&canonical_name), span)?;
        let mut value_schemes = BTreeMap::new();
        let mut effect_exports = BTreeMap::new();
        for (name, sch) in &exports.schemes {
            Self::debit_export_budget(budget, Self::ty_str_cost(name), span)?;
            let resolved = self.resolve_scheme_for_export(sch, budget, span)?;
            self.collect_scheme_free_constraints(&resolved, free_acc, budget, span)?;
            if let Ty::EffectHandle { tag, .. } = self.prune_ty(&resolved.ty) {
                let eff_cost =
                    super::cost::scheme_cost_capped(&resolved, (*budget).saturating_add(1)).max(1);
                Self::debit_export_budget(
                    budget,
                    eff_cost.saturating_add(Self::ty_str_cost(name)),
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
            let cost = super::cost::trait_def_cost_capped(tdef, (*budget).saturating_add(1))
                .saturating_add(Self::ty_str_cost(tname));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports
                .traits
                .insert(tname.clone(), tdef.to_portable());
        }
        for (tname, tdef) in &exports.traits.backing_traits {
            let cost = super::cost::trait_def_cost_capped(tdef, (*budget).saturating_add(1))
                .saturating_add(Self::ty_str_cost(tname));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports
                .backing_traits
                .insert(tname.clone(), tdef.to_portable());
        }
        for (mname, pair) in &exports.traits.method_to_trait {
            let cost = Self::ty_str_cost(mname)
                .saturating_add(Self::ty_str_cost(&pair.0))
                .saturating_add(Self::ty_str_cost(&pair.1));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports
                .method_to_trait
                .insert(mname.clone(), pair.clone());
        }
        for imp in &exports.traits.impls {
            let cost = super::cost::impl_def_cost_capped(imp, (*budget).saturating_add(1));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports.impls.push(imp.to_portable(provenance_id));
        }
        for (cname, cinfo) in &exports.traits.contracts {
            let cost = Self::ty_str_cost(cname).saturating_add(Self::ty_str_cost(&cinfo.0));
            Self::debit_export_budget(budget, cost, span)?;
            trait_exports.contracts.insert(cname.clone(), cinfo.clone());
        }
        let mut type_exports = BTreeMap::new();
        for (tname, (tdef, ctors)) in &exports.traits.types {
            let single_cost =
                super::cost::type_def_cost_capped(tdef, ctors, (*budget).saturating_add(1))
                    .saturating_add(Self::ty_str_cost(tname));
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
                let cost = super::cost::type_def_cost_capped(cdef_ref, &[], (*budget).saturating_add(1))
                    .saturating_add(Self::ty_str_cost(qname))
                    .saturating_add(Self::ty_str_cost(field_name));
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
            effect_aliases_cost = effect_aliases_cost.saturating_add(Self::ty_str_cost(aname));
            for tag in tags {
                effect_aliases_cost =
                    effect_aliases_cost.saturating_add(Self::ty_str_cost(&tag.name));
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

        let mut grammar_schemas = BTreeMap::new();
        if let Some(pg) = parsed_grammars {
            for (gname, rules) in &pg.grammars {
                if !exports.schemes.contains_key(gname) {
                    continue;
                }
                let cost = crate::compiler::interface::grammar_rules_cost_capped(
                    rules,
                    (*budget).saturating_add(1),
                )
                .saturating_add(Self::ty_str_cost(gname));
                Self::debit_export_budget(budget, cost, span)?;
                grammar_schemas.insert(gname.clone(), Arc::clone(rules));
            }
        }

        let mut nested = BTreeMap::new();
        for (sub_name, sub_exports) in &exports.nested {
            let name_cost = Self::ty_str_cost(sub_name).saturating_add(
                1usize.saturating_add(
                    canonical_name
                        .len()
                        .saturating_add(1)
                        .saturating_add(sub_name.len())
                        / 64,
                ),
            );
            Self::debit_export_budget(budget, name_cost, span)?;
            let sub_parsed_grammars = parsed_grammars
                .and_then(|pg| pg.nested.get(sub_name).map(Arc::as_ref));
            let sub_iface = self.extract_exports_recursive(
                sub_exports,
                sub_parsed_grammars,
                id,
                provenance_id,
                format!("{}.{}", canonical_name, sub_name),
                is_builtin_std,
                deps_have_escaping_mut_factory,
                free_acc,
                depth + 1,
                budget,
                span,
            )?;
            nested.insert(sub_name.clone(), sub_iface);
        }

        let mut std_map_path_cost = 0usize;
        for name in exports.std_map_path_exports.keys() {
            std_map_path_cost = std_map_path_cost.saturating_add(Self::ty_str_cost(name));
            if std_map_path_cost > *budget {
                break;
            }
        }
        Self::debit_export_budget(budget, std_map_path_cost, span)?;
        let std_map_path_exports: BTreeMap<String, u8> = exports
            .std_map_path_exports
            .iter()
            .map(|(k, &v)| (k.clone(), v))
            .collect();

        let mut internal_nominal_defs = BTreeMap::new();
        {
            let exported_qnames: HashSet<String> = type_exports
                .values()
                .map(|(ptdef, _)| ptdef.qualified_name().to_string())
                .collect();
            let mut worklist: Vec<String> = Vec::new();
            let mut seen_qnames: HashSet<String> = HashSet::new();
            for sch in value_schemes.values() {
                Self::enqueue_named_in_scheme(sch, &mut worklist, &mut seen_qnames, budget, span)?;
            }
            for eff_exp in effect_exports.values() {
                Self::enqueue_named_in_scheme(
                    &eff_exp.scheme,
                    &mut worklist,
                    &mut seen_qnames,
                    budget,
                    span,
                )?;
            }
            for (ptdef, _) in type_exports.values() {
                Self::enqueue_named_in_portable_typedef(
                    ptdef,
                    &mut worklist,
                    &mut seen_qnames,
                    budget,
                    span,
                )?;
            }
            for ptdef in internal_contract_defs.values() {
                Self::enqueue_named_in_portable_typedef(
                    ptdef,
                    &mut worklist,
                    &mut seen_qnames,
                    budget,
                    span,
                )?;
            }
            for tdef in trait_exports
                .traits
                .values()
                .chain(trait_exports.backing_traits.values())
            {
                for (_, mte) in &tdef.methods {
                    Self::enqueue_named_in_pte(mte, &mut worklist, &mut seen_qnames, budget, span)?;
                }
            }
            for imp in &trait_exports.impls {
                Self::enqueue_named_in_ty(
                    &imp.target_template,
                    &mut worklist,
                    &mut seen_qnames,
                    budget,
                    span,
                )?;
            }
            self.drain_internal_nominal_worklist(
                &mut worklist,
                &mut seen_qnames,
                &exported_qnames,
                &internal_contract_defs,
                &mut internal_nominal_defs,
                budget,
                span,
            )?;
        }

        let has_escaping_mut_factory = exports.has_escaping_mut_factory
            || nested.values().any(|sub| sub.has_escaping_mut_factory);
        let has_module_init_mut = exports.has_module_init_mut
            || nested.values().any(|sub| sub.has_module_init_mut)
            || (exports.init_executes_call
                && (has_escaping_mut_factory || deps_have_escaping_mut_factory));

        let mut iface = ModuleInterface {
            id,
            compile_key: CompileKey(id.0),
            interface_hash: InterfaceHash::EMPTY,
            canonical_name,
            dep_order: Vec::new(),
            macros: MacroModule::default(),
            shape: Arc::new(PortableModuleShape::default()),
            value_schemes,
            free_var_kinds: BTreeMap::new(),
            free_record_constraints: BTreeMap::new(),
            free_homogeneous_rows: BTreeMap::new(),
            free_lacks_rows: BTreeMap::new(),
            free_escape_sink_ty_vars: BTreeSet::new(),
            free_escape_sink_row_vars: BTreeSet::new(),
            free_dynamic_record_rows: BTreeSet::new(),
            type_exports,
            trait_exports,
            internal_contract_defs,
            internal_nominal_defs,
            effect_exports,
            effect_aliases,
            grammar_schemas,
            nested,
            std_map_path_exports,
            elab_summary: ElabNamesSummary::default(),
            init_effects: BTreeSet::new(),
            is_pure_init: exports.is_pure_init,
            has_module_init_mut,
            has_escaping_mut_factory,
            is_builtin_std,
        };
        iface.refresh_elab_summary();
        Ok(iface)
    }

    fn enqueue_named_qname(
        qname: &str,
        worklist: &mut Vec<String>,
        seen_qnames: &mut HashSet<String>,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if seen_qnames.contains(qname) {
            return Ok(());
        }
        Self::debit_export_budget(budget, Self::ty_str_cost(qname), span)?;
        let owned = qname.to_string();
        seen_qnames.insert(owned.clone());
        worklist.push(owned);
        Ok(())
    }

    fn enqueue_named_in_scheme(
        scheme: &Scheme,
        worklist: &mut Vec<String>,
        seen_qnames: &mut HashSet<String>,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        Self::enqueue_named_in_ty(&scheme.ty, worklist, seen_qnames, budget, span)?;
        for (_, rc) in &scheme.record_constraints {
            for fty in rc.fields.values() {
                Self::enqueue_named_in_ty(fty, worklist, seen_qnames, budget, span)?;
            }
            if let Some(ref hom) = rc.homogeneous {
                Self::enqueue_named_in_ty(hom, worklist, seen_qnames, budget, span)?;
            }
        }
        for (_, hty) in &scheme.homogeneous_rows {
            Self::enqueue_named_in_ty(hty, worklist, seen_qnames, budget, span)?;
        }
        Ok(())
    }

    fn enqueue_named_in_ty(
        root: &Ty,
        worklist: &mut Vec<String>,
        seen_qnames: &mut HashSet<String>,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut stack: Vec<&Ty> = vec![root];
        while let Some(cur) = stack.pop() {
            Self::debit_export_budget(budget, 1, span)?;
            match cur {
                Ty::Named(qname, args) => {
                    Self::enqueue_named_qname(qname, worklist, seen_qnames, budget, span)?;
                    if args.len() > *budget {
                        Self::debit_export_budget(budget, args.len(), span)?;
                    }
                    for a in args {
                        stack.push(a);
                    }
                }
                Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => stack.push(e),
                Ty::Map(k, v)
                | Ty::Function { arg: k, ret: v, .. }
                | Ty::EffectHandle { arg: k, ret: v, .. } => {
                    stack.push(k);
                    stack.push(v);
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                    if xs.len() > *budget {
                        Self::debit_export_budget(budget, xs.len(), span)?;
                    }
                    for x in xs {
                        stack.push(x);
                    }
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut r = row;
                    while let FieldRow::Extend { ty, tail, .. } = r {
                        Self::debit_export_budget(budget, 1, span)?;
                        stack.push(ty);
                        r = tail;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn enqueue_named_in_pte(
        root: &PortableTypeExpr,
        worklist: &mut Vec<String>,
        seen_qnames: &mut HashSet<String>,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut stack: Vec<&PortableTypeExpr> = vec![root];
        while let Some(cur) = stack.pop() {
            Self::debit_export_budget(budget, 1, span)?;
            match cur {
                PortableTypeExpr::Named(qname, args) => {
                    Self::enqueue_named_qname(qname, worklist, seen_qnames, budget, span)?;
                    if args.len() > *budget {
                        Self::debit_export_budget(budget, args.len(), span)?;
                    }
                    for a in args {
                        stack.push(a);
                    }
                }
                PortableTypeExpr::List(e) | PortableTypeExpr::Neg(e) => stack.push(e),
                PortableTypeExpr::Function { arg, ret, .. } => {
                    stack.push(arg);
                    stack.push(ret);
                }
                PortableTypeExpr::Tuple(xs)
                | PortableTypeExpr::Union(xs)
                | PortableTypeExpr::Intersection(xs) => {
                    if xs.len() > *budget {
                        Self::debit_export_budget(budget, xs.len(), span)?;
                    }
                    for x in xs {
                        stack.push(x);
                    }
                }
                PortableTypeExpr::Record { fields, .. } => {
                    if fields.len() > *budget {
                        Self::debit_export_budget(budget, fields.len(), span)?;
                    }
                    for (_, fte) in fields {
                        stack.push(fte);
                    }
                }
                PortableTypeExpr::Constrained { has_fields, ty, .. } => {
                    if !has_fields.is_empty() {
                        Self::debit_export_budget(budget, has_fields.len(), span)?;
                    }
                    for hf in has_fields {
                        if hf.fields.len() > *budget {
                            Self::debit_export_budget(budget, hf.fields.len(), span)?;
                        }
                        for (_, fte) in &hf.fields {
                            stack.push(fte);
                        }
                    }
                    stack.push(ty);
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
                | PortableTypeExpr::LitInt(_)
                | PortableTypeExpr::LitString(_)
                | PortableTypeExpr::LitKeyword(_) => {}
            }
        }
        Ok(())
    }

    fn enqueue_named_in_portable_typedef(
        ptdef: &PortableTypeDef,
        worklist: &mut Vec<String>,
        seen_qnames: &mut HashSet<String>,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        match ptdef {
            PortableTypeDef::Adt(adt) => {
                for payload in adt.constructors.values().flatten() {
                    Self::enqueue_named_in_pte(payload, worklist, seen_qnames, budget, span)?;
                }
            }
            PortableTypeDef::Record(rec) => {
                for (_, fte) in &rec.fields {
                    Self::enqueue_named_in_pte(fte, worklist, seen_qnames, budget, span)?;
                }
            }
            PortableTypeDef::Alias { target, .. } => {
                Self::enqueue_named_in_pte(target, worklist, seen_qnames, budget, span)?;
            }
            PortableTypeDef::Contract { base, .. } => {
                Self::enqueue_named_in_pte(base, worklist, seen_qnames, budget, span)?;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn drain_internal_nominal_worklist(
        &self,
        worklist: &mut Vec<String>,
        seen_qnames: &mut HashSet<String>,
        exported_qnames: &HashSet<String>,
        internal_contract_defs: &BTreeMap<String, PortableTypeDef>,
        internal_nominal_defs: &mut BTreeMap<String, PortableTypeDef>,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        while let Some(qname) = worklist.pop() {
            if exported_qnames.contains(&qname)
                || internal_contract_defs.contains_key(&qname)
                || internal_nominal_defs.contains_key(&qname)
            {
                continue;
            }
            let Some(def) = self.scopes.canonical_type_defs.get(&qname) else {
                continue;
            };
            let cost = super::cost::type_def_cost_capped(def, &[], (*budget).saturating_add(1))
                .saturating_add(Self::ty_str_cost(&qname));
            Self::debit_export_budget(budget, cost, span)?;
            // Lower non-exported `TypeDef::Contract` (absent from `exported_qnames`
            // and `internal_contract_defs`) into a transparent `PortableTypeDef::Alias`
            // pointing to `base` so downstream modules can resolve field/payload types
            // referencing it without exposing the private contract name or fabricating
            // a dangling runtime checker reference.
            let mut portable = match def {
                TypeDef::Contract {
                    name,
                    qualified_name,
                    param_count,
                    base,
                    ..
                } => PortableTypeDef::Alias {
                    name: name.clone(),
                    qualified_name: qualified_name.clone(),
                    param_count: *param_count,
                    target: base.clone(),
                },
                _ => def.to_portable(),
            };
            match &mut portable {
                PortableTypeDef::Adt(adt) => {
                    adt.sealed = true;
                }
                PortableTypeDef::Record(rec) => {
                    rec.sealed = true;
                    rec.defaults.clear();
                    rec.contract_field_name = None;
                }
                PortableTypeDef::Alias { .. } | PortableTypeDef::Contract { .. } => {}
            }
            Self::enqueue_named_in_portable_typedef(
                &portable,
                worklist,
                seen_qnames,
                budget,
                span,
            )?;
            internal_nominal_defs.insert(qname, portable);
        }
        Ok(())
    }

    fn collect_scheme_free_constraints(
        &self,
        scheme: &Scheme,
        acc: &mut FreeConstraintAcc,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let bound_ty = BoundTySet::from_slice(&scheme.ty_vars);
        let bound_row = BoundRowSet::from_slice(&scheme.row_vars);
        for &rv in &scheme.dynamic_record_rows {
            if !bound_row.contains(&rv) {
                Self::debit_export_budget(budget, 1, span)?;
                acc.dynamic_record_rows.insert(rv);
            }
        }
        self.collect_free_vars_in_ty(&scheme.ty, &bound_ty, &bound_row, acc, 0, budget, span)?;
        for (_, rc) in &scheme.record_constraints {
            for fty in rc.fields.values() {
                self.collect_free_vars_in_ty(fty, &bound_ty, &bound_row, acc, 0, budget, span)?;
            }
            if let Some(ref hom) = rc.homogeneous {
                self.collect_free_vars_in_ty(hom, &bound_ty, &bound_row, acc, 0, budget, span)?;
            }
        }
        for (_, hty) in &scheme.homogeneous_rows {
            self.collect_free_vars_in_ty(hty, &bound_ty, &bound_row, acc, 0, budget, span)?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_free_vars_in_ty(
        &self,
        ty: &Ty,
        bound_ty: &BoundTySet<'_>,
        bound_row: &BoundRowSet<'_>,
        acc: &mut FreeConstraintAcc,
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
                if !acc.visited_free_ty.insert(*id) {
                    return Ok(());
                }
                if self.effects.escape_sink_ty_vars.contains_key(id) {
                    acc.escape_sink_ty_vars.insert(*id);
                }
                if let Some(TyVarState::Unbound { kind, record, .. }) = self.arena.ty_vars.get(id.0)
                {
                    acc.var_kinds.insert(*id, *kind);
                    if let Some(rc) = record {
                        if !acc.record_constraints.contains_key(id) {
                            let resolved_rc =
                                self.resolve_record_constraint_export(rc, budget, span)?;
                            acc.record_constraints.insert(*id, resolved_rc.clone());
                            for fty in resolved_rc.fields.values() {
                                self.collect_free_vars_in_ty(
                                    fty,
                                    bound_ty,
                                    bound_row,
                                    acc,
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
                                    acc,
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
                        acc,
                        depth + 1,
                        budget,
                        span,
                    )?;
                }
                Ok(())
            }
            Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => {
                self.collect_free_vars_in_ty(e, bound_ty, bound_row, acc, depth + 1, budget, span)
            }
            Ty::Map(k, v) => {
                self.collect_free_vars_in_ty(k, bound_ty, bound_row, acc, depth + 1, budget, span)?;
                self.collect_free_vars_in_ty(v, bound_ty, bound_row, acc, depth + 1, budget, span)
            }
            Ty::Function { arg, ret, effect } => {
                self.collect_free_vars_in_ty(
                    arg,
                    bound_ty,
                    bound_row,
                    acc,
                    depth + 1,
                    budget,
                    span,
                )?;
                self.collect_free_vars_in_ty(
                    ret,
                    bound_ty,
                    bound_row,
                    acc,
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
                        && acc.visited_free_row.insert(*rv)
                        && self.effects.escape_sink_row_vars.contains_key(rv)
                    {
                        acc.escape_sink_row_vars.insert(*rv);
                    }
                }
                Ok(())
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.collect_free_vars_in_ty(
                    arg,
                    bound_ty,
                    bound_row,
                    acc,
                    depth + 1,
                    budget,
                    span,
                )?;
                self.collect_free_vars_in_ty(
                    ret,
                    bound_ty,
                    bound_row,
                    acc,
                    depth + 1,
                    budget,
                    span,
                )
            }
            Ty::Record(row) | Ty::Variant(row) => self.collect_free_vars_in_field_row(
                row,
                bound_ty,
                bound_row,
                acc,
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
        bound_ty: &BoundTySet<'_>,
        bound_row: &BoundRowSet<'_>,
        acc: &mut FreeConstraintAcc,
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
            Self::debit_export_budget(budget, Self::ty_str_cost(label), span)?;
            self.collect_free_vars_in_ty(ty, bound_ty, bound_row, acc, depth + 1, budget, span)?;
            cur = tail;
        }
        Self::debit_export_budget(budget, 1, span)?;
        match cur {
            FieldRow::Empty => Ok(()),
            FieldRow::Var(rv) if !bound_row.contains(rv) => {
                if !acc.visited_free_row.insert(*rv) {
                    return Ok(());
                }
                if self.effects.escape_sink_row_vars.contains_key(rv) {
                    acc.escape_sink_row_vars.insert(*rv);
                }
                if self.effects.dynamic_record_rows.contains(rv) {
                    acc.dynamic_record_rows.insert(*rv);
                }
                if let Some(RowVarState::UnboundField {
                    homogeneous, lacks, ..
                }) = self.arena.row_vars.get(rv.0)
                {
                    if let Some(hom) = homogeneous {
                        if !acc.homogeneous_rows.contains_key(rv) {
                            let resolved_hom = self.resolve_ty_export(hom, budget, span)?;
                            acc.homogeneous_rows.insert(*rv, resolved_hom.clone());
                            self.collect_free_vars_in_ty(
                                &resolved_hom,
                                bound_ty,
                                bound_row,
                                acc,
                                depth + 1,
                                budget,
                                span,
                            )?;
                        }
                    }
                    if !lacks.is_empty() && !acc.lacks_rows.contains_key(rv) {
                        let mut lacks_cost = 1usize;
                        for f in lacks {
                            lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(f));
                            if lacks_cost > *budget {
                                break;
                            }
                        }
                        Self::debit_export_budget(budget, lacks_cost, span)?;
                        acc.lacks_rows.insert(*rv, lacks.clone());
                    }
                }
                Ok(())
            }
            FieldRow::Var(_) | FieldRow::Extend { .. } => Ok(()),
        }
    }
}

#[derive(Default)]
struct FreeConstraintAcc {
    var_kinds: BTreeMap<TyVarId, crate::common::VarKind>,
    record_constraints: BTreeMap<TyVarId, RecordConstraint>,
    homogeneous_rows: BTreeMap<RowVarId, Ty>,
    lacks_rows: BTreeMap<RowVarId, BTreeSet<String>>,
    escape_sink_ty_vars: BTreeSet<TyVarId>,
    escape_sink_row_vars: BTreeSet<RowVarId>,
    dynamic_record_rows: BTreeSet<RowVarId>,
    visited_free_ty: HashSet<TyVarId>,
    visited_free_row: HashSet<RowVarId>,
}

enum BoundTySet<'a> {
    Slice(&'a [(TyVarId, crate::common::VarKind)]),
    Set(HashSet<TyVarId>),
}

impl<'a> BoundTySet<'a> {
    #[inline]
    fn from_slice(s: &'a [(TyVarId, crate::common::VarKind)]) -> Self {
        if s.len() <= 8 {
            Self::Slice(s)
        } else {
            Self::Set(s.iter().map(|(id, _)| *id).collect())
        }
    }

    #[inline]
    fn contains(&self, id: &TyVarId) -> bool {
        match self {
            Self::Slice(s) => s.iter().any(|(v, _)| v == id),
            Self::Set(set) => set.contains(id),
        }
    }
}

enum BoundRowSet<'a> {
    Slice(&'a [RowVarId]),
    Set(HashSet<RowVarId>),
}

impl<'a> BoundRowSet<'a> {
    #[inline]
    fn from_slice(s: &'a [RowVarId]) -> Self {
        if s.len() <= 8 {
            Self::Slice(s)
        } else {
            Self::Set(s.iter().copied().collect())
        }
    }

    #[inline]
    fn contains(&self, id: &RowVarId) -> bool {
        match self {
            Self::Slice(s) => s.contains(id),
            Self::Set(set) => set.contains(id),
        }
    }
}
