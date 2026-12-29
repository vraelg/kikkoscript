#![forbid(unsafe_code)]

//! Internal implementation of the `kk` CLI and Umibudo package manager, with a
//! narrow public LSP protocol facade used by integration tests and fuzzers.

// argument parser and configuration
pub(crate) mod cache;
pub(crate) mod cli;
pub(crate) mod deps;
pub(crate) mod error;
pub(crate) mod fs_walk;
pub(crate) mod manifest;
pub(crate) mod status;

// command implementations
pub(crate) mod build;
pub(crate) mod check;
pub(crate) mod debug_grammar;
pub(crate) mod doc;
pub(crate) mod fmt;
pub(crate) mod lsp;
pub(crate) mod new;
pub(crate) mod pkg_ops;
pub(crate) mod repl;
pub(crate) mod run;
pub(crate) mod test;

use std::io::Cursor;

use crate::{
    cli::{Cli, HELP_TEXT},
    error::CliError,
    status::Status,
};

pub const MANIFEST: &str = "Umibudo.toml";
pub const SOURCE: &str = "src";
pub const ENTRYPOINT: &str = "main.kk";

/// Runs an isolated, in-memory `kk lsp` JSON-RPC session over `input`,
/// returning `(clean_exit, raw_framed_output)` without touching the host
/// filesystem.
pub fn run_lsp_stream_in_memory(input: &[u8]) -> Result<(bool, Vec<u8>), String> {
    let mut reader = Cursor::new(input);
    let mut writer = Vec::new();
    let mut server = lsp::LspServer::new_in_memory();
    let clean = server.run(&mut reader, &mut writer)?;
    Ok((clean, writer))
}

/// Decodes all framed JSON-RPC messages from a raw LSP byte stream.
pub fn decode_lsp_messages(raw: &[u8]) -> Result<Vec<kikkoscript::json::JsonValue>, String> {
    lsp::read_all_lsp_messages(raw)
}

/// Binary entrypoint invoked by `kk`.
#[doc(hidden)]
pub fn run_cli() -> ! {
    if let Some(code) = build::try_run_embedded_executable() {
        std::process::exit(code);
    }

    let subcommand = match Cli::from_env() {
        Ok(cmd) => cmd,
        Err(err) => {
            Status::fatal().log(&err.to_string());
            std::process::exit(1);
        }
    };

    let result: Result<(), CliError> = match subcommand {
        Cli::New(opts) => new::new(opts).map_err(CliError::from),
        Cli::Init(opts) => pkg_ops::init(opts).map_err(CliError::from),
        Cli::Add(opts) => pkg_ops::add(opts).map_err(CliError::from),
        Cli::Update(opts) => pkg_ops::update(opts).map_err(CliError::from),
        Cli::Tree(opts) => pkg_ops::tree(opts).map_err(CliError::from),
        Cli::Clean(opts) => pkg_ops::clean(opts).map_err(CliError::from),
        Cli::Fetch(opts) => {
            deps::fetch_with_opts(opts.path, opts.locked, opts.offline, opts.cache_dir)
                .map_err(CliError::from)
        }
        Cli::Lock(opts) => deps::lock_with_opts(
            opts.path,
            opts.offline,
            opts.accept_effect_changes,
            opts.cache_dir,
        )
        .map_err(CliError::from),
        Cli::Check(opts) => check::check_with_opts(opts),
        Cli::Fmt(opts) => fmt::fmt(opts.path, opts.check).map_err(CliError::from),
        Cli::Doc(opts) => doc::doc_with_opts(opts).map_err(CliError::from),
        Cli::Test(opts) => test::test_with_opts(opts),
        Cli::Run(opts) => match run::run(opts) {
            Ok(0) => Ok(()),
            Ok(code) => Err(CliError::SilentExit(code)),
            Err(e) => Err(CliError::from(e)),
        },
        Cli::Build(opts) => build::build(opts).map_err(CliError::from),
        Cli::Repl(opts) => repl::repl(opts.sandbox, opts.allow_shell).map_err(CliError::from),
        Cli::Lsp => lsp::lsp().map_err(CliError::from),
        Cli::DebugGrammar(opts) => debug_grammar::debug_grammar(opts).map_err(CliError::from),
        Cli::Help => {
            println!("{}", HELP_TEXT);
            Ok(())
        }
        Cli::Version => {
            println!("kk {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
    };

    if let Err(err) = result {
        match err {
            CliError::SilentExit(code) => std::process::exit(code),
            other => {
                Status::fatal().log(&other.to_string());
                std::process::exit(1);
            }
        }
    }
    std::process::exit(0)
}
