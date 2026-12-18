#![forbid(unsafe_code)]

// argument parser and configuration
mod cache;
mod cli;
mod deps;
mod error;
mod manifest;
mod status;

// command implementations
mod build;
mod check;
mod debug_grammar;
mod doc;
mod fmt;
mod lsp;
mod new;
mod pkg_ops;
mod repl;
mod run;
mod test;

use crate::{
    cli::{Cli, HELP_TEXT},
    error::CliError,
    status::Status,
};

// TODO: handle this kikkoscript side
pub const MANIFEST: &str = "Umibudo.toml";
pub const SOURCE: &str = "src";
pub const ENTRYPOINT: &str = "main.kk";

fn main() {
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
            deps::fetch_with_opts(opts.path, opts.locked, opts.offline).map_err(CliError::from)
        }
        Cli::Lock(opts) => deps::lock_with_opts(opts.path, opts.offline).map_err(CliError::from),
        Cli::Check(opts) => check::check_with_opts(opts),
        Cli::Fmt(opts) => fmt::fmt(opts.path, opts.check).map_err(CliError::from),
        Cli::Doc(opts) => doc::doc_with_opts(opts).map_err(CliError::from),
        Cli::Test(opts) => test::test_with_opts(opts).map_err(CliError::from),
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
}
