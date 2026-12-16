use kikkoscript_derive::Effect;

#[derive(Effect)]
#[inject(crate = ::kikkoscript_common)]
#[effect(foo = "bar")]
pub struct BadEffectAttr(pub i64);
