use kikkoscript_derive::Inject;

#[derive(Inject)]
#[inject(crate = ::kikkoscript_common, nominal = "not-title-case")]
enum BadNominal {
    A,
}

fn main() {}
