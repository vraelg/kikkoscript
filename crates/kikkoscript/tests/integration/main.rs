#![forbid(unsafe_code)]
#![allow(clippy::type_complexity)]

pub(crate) mod test_helpers {
    use std::{
        fs,
        future::Future,
        path::{Path, PathBuf},
        sync::{
            atomic::{AtomicUsize, Ordering},
            Arc,
        },
        task::{Context, Poll, Wake, Waker},
    };

    static TEMP_DIR_COUNTER: AtomicUsize = AtomicUsize::new(0);

    pub(crate) fn unique_temp_dir(label: &str) -> PathBuf {
        let id = TEMP_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "kk_test_{}_{}_{}",
            label,
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    pub(crate) fn find_program(names: &[&str]) -> Option<String> {
        for candidate in names {
            if Path::new(candidate).exists() {
                return Some((*candidate).to_string());
            }
        }
        if let Ok(path_var) = std::env::var("PATH") {
            for dir in std::env::split_paths(&path_var) {
                for candidate in names {
                    let p = dir.join(candidate);
                    if p.is_file() {
                        return Some(p.to_string_lossy().into_owned());
                    }
                }
            }
        }
        None
    }

    pub(crate) fn noop_waker() -> Waker {
        struct NoopWake;
        impl Wake for NoopWake {
            fn wake(self: Arc<Self>) {}
        }
        Waker::from(Arc::new(NoopWake))
    }

    pub(crate) fn block_on_ready<F: Future>(fut: F) -> F::Output {
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut pinned = std::pin::pin!(fut);
        match pinned.as_mut().poll(&mut cx) {
            Poll::Ready(out) => out,
            Poll::Pending => panic!("test future unexpectedly returned Pending"),
        }
    }

    pub(crate) fn drive_async<F: Future>(fut: F) -> (F::Output, usize) {
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut pinned = std::pin::pin!(fut);
        let mut polls = 0usize;
        loop {
            polls += 1;
            assert!(polls < 10_000, "async future did not settle");
            if let Poll::Ready(out) = pinned.as_mut().poll(&mut cx) {
                return (out, polls);
            }
        }
    }
}

mod capability_isolation_core;
mod doctests;
mod dogfood_experiments;
mod effects_and_conditions;
mod examples_dogfood;
mod fledgling;
mod fuzz_smoke;
mod helix_live_highlighting;
mod host_embedding;
mod hybrid_type_system;
mod kikko_security_capabilities;
mod opaque_and_contracts;
mod repo_hygiene;
mod security_audit_regressions;
mod snapshots;
mod soundness_fuzzer;
mod std_stream_and_ord;
mod tooling_and_diagnostics;
mod types_and_data;
mod v2_syntax_suite;
mod wave1_surface_syntax;
mod wave2_ffi_conditions;
mod wave3_stdlib_spec;
mod wave4_ii_format;
mod wave5_raku_completeness;
mod wave6_cli_tui_os;
mod wave6_raku_s05_and_numeric;
mod wave7_dogfooding_and_ffi;
mod wave8_diagnostics_lsp_doc_smartmatch;
mod wave9_differential_oracles;
mod wave11a_tuple_idx_and_or_patterns;
mod wave12b_pass1a_hardening;
mod wave12b_pass2a_primitives_ii_crypto;
mod wave12c_flat_cst_direct_actions_and_host_cache;
mod wave12c_grammar_adverbs_and_cross_module_actions;
mod wave12c_soundness_and_startup;
mod wave12d_p2_regex_grammar_actions;
mod wave12d_p2b_grammar_types_ii_json;
mod wave12d_p3_tui_stdlib_and_aliases;
mod wave12d_p3_white_glove_4_to_7;
mod wave13a_host_net_os_core;
mod wave13a_namespace_naming_audit;
mod wave13a_secrets_crypto_symmetry;
mod wave13a1_keywords_curried_ffi_and_hygiene;
mod wave13b_phase1a_syntax_and_arithmetic;
mod wave13b_phase1b_signatures_and_unions;
mod wave13b_phase2_eq_and_ordering;
mod wave13b_phase2_record_defaults;
mod wave13b_phase4a_stdlib_additions;
mod wave13b_phase4b_interface_hash;
mod wave13b15_syntax_and_ergonomics;
mod wave_e_bytecode_vm;
mod wave_f_separate_compilation;
mod wave_g_security_reaudit;
