#![forbid(unsafe_code)]

mod build_standalone;
mod capability_isolation_stress;
mod cli_security_audit;
#[cfg(unix)]
mod wave12b_pass1b_cli_pty_build;
#[cfg(unix)]
mod wave12b_pass2b_cache_and_pty;
mod wave12c_debug_grammar_v2;
mod wave12c_kk_highlight_dogfood;
mod wave12d_pass1b_cli_hardening;
mod wave13b_phase4b_pure_test_cache;
mod wave13b15_cli_fmt;
mod wave5_umibudo_cargo_parity;
mod wave6_debug_grammar;
mod wave8b_lsp_doc_lockstep;
mod wave9_lsp_fuzz;
