#![forbid(unsafe_code)]

use structopt::StructOpt;

// argument parser and configuation
pub mod cli;
pub mod manifest;
pub mod status;

// command implementations
pub mod add;
pub mod bench;
pub mod check;
pub mod debug;
pub mod doc;
pub mod new;
pub mod publish;
pub mod repl;
pub mod run;
pub mod test;
pub mod update;

use crate::{cli::Cli, status::Status};

// TODO: handle this kikkoscript side
pub const MANIFEST: &str = "Umibudo.toml";
pub const SOURCE: &str = "src";
pub const ENTRYPOINT: &str = "main.kk";

fn main() {
    let subcommand = Cli::from_args();

    let result = match subcommand {
        Cli::New(package) => new::new(package.path),
        Cli::Check(package) => check::check(package.path),
        Cli::Test(package) => test::test(package.path),
        Cli::Run(package) => run::run(package.path),
        Cli::Repl => repl::repl(),
    };

    if let Err(r) = result {
        Status::fatal().log(&r)
    }
}
