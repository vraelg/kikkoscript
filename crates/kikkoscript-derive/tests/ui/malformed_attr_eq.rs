use kikkoscript_derive::Inject;

#[derive(Inject)]
#[inject = "bad"]
pub struct MalformedAttr {
    pub x: i64,
}
