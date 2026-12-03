use std::{env::current_dir, ffi::OsStr, path::PathBuf};

use structopt::StructOpt;

pub fn package_dir(path: &OsStr) -> PathBuf {
    return if path == "." {
        current_dir().expect("Can not determine package directory")
    } else {
        PathBuf::from(path)
    };
}

#[derive(StructOpt, Debug)]
pub struct Package {
    #[structopt(default_value = ".", parse(from_os_str = package_dir))]
    pub path: PathBuf,
}

#[derive(StructOpt, Debug)]
#[structopt(name = "kk", bin_name = "kk", about)]
pub enum Cli {
    /// Creates a new KikkoScript package
    New(Package),
    /// Statically type-checks a `.kk` file or package
    Check(Package),
    /// Runs KikkoScript tests in a `.kk` file or package
    Test(Package),
    /// Runs the specified `.kk` file or package
    Run(Package),
    /// Starts an interactive KikkoScript REPL with condition debugging
    Repl,
}
