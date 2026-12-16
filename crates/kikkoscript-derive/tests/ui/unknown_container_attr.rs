use kikkoscript_derive::Inject;

#[derive(Inject)]
#[inject(crtae = ::kikkoscript_common)]
pub struct MisspelledCrate {
    pub x: i64,
}
