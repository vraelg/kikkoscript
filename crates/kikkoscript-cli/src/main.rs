#![forbid(unsafe_code)]

// argument parser and configuration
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
        Cli::Fetch(package) => deps::fetch(package.path).map_err(CliError::from),
        Cli::Lock(package) => deps::lock(package.path).map_err(CliError::from),
        Cli::Check(opts) => check::check(opts.path, opts.json, opts.strict_effects),
        Cli::Fmt(opts) => fmt::fmt(opts.path, opts.check).map_err(CliError::from),
        Cli::Doc(opts) => doc::doc(opts.path, opts.output).map_err(CliError::from),
        Cli::Test(package) => test::test(package.path).map_err(CliError::from),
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
