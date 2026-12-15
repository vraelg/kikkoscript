#![forbid(unsafe_code)]

// argument parser and configuation
pub mod cli;
pub mod deps;
pub mod manifest;
pub mod status;

// command implementations
pub mod build;
pub mod check;
pub mod debug_grammar;
pub mod doc;
pub mod fmt;
pub mod lsp;
pub mod new;
pub mod repl;
pub mod run;
pub mod test;

use crate::{
    cli::{Cli, HELP_TEXT},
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
            Status::fatal().log(&err);
            std::process::exit(1);
        }
    };

    let result = match subcommand {
        Cli::New(opts) => new::new(opts),
        Cli::Fetch(package) => deps::fetch(package.path),
        Cli::Lock(package) => deps::lock(package.path),
        Cli::Check(opts) => check::check(opts.path, opts.json, opts.strict_effects),
        Cli::Fmt(opts) => fmt::fmt(opts.path, opts.check),
        Cli::Doc(opts) => doc::doc(opts.path, opts.output),
        Cli::Test(package) => test::test(package.path),
        Cli::Run(opts) => match run::run(opts) {
            Ok(0) => Ok(()),
            Ok(code) => std::process::exit(code),
            Err(e) => Err(e),
        },
        Cli::Build(opts) => build::build(opts),
        Cli::Repl(opts) => repl::repl(opts.sandbox, opts.allow_shell),
        Cli::Lsp => lsp::lsp(),
        Cli::DebugGrammar(opts) => debug_grammar::debug_grammar(opts),
        Cli::Help => {
            println!("{}", HELP_TEXT);
            Ok(())
        }
        Cli::Version => {
            println!("kk {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
    };

    if let Err(r) = result {
        if !r.is_empty() {
            Status::fatal().log(&r);
        }
        std::process::exit(1);
    }
}
