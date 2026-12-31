use crate::{
    common::{
        Builtin,
        EffectRow, EffectTag, FieldRow, RecordConstraint, Ty, VarKind,
    },
    compat::*,
};

use super::Unifier;

impl Unifier {
    /// Instantiates a fresh polymorphic curried function type for a built-in
    /// VM primitive. Multi-argument primitives take operation/config parameters
    /// first and the data subject last, with any `Condition` effect attached to
    /// the final arrow so partial application remains pure.
    pub(super) fn infer_builtin(&mut self, builtin: Builtin) -> Ty {
        self.record_session_builtin_ref(builtin.name());
        let pure_fn = |u: &mut Self, arg: Ty, ret: Ty| Ty::Function {
            arg: Box::new(arg),
            ret: Box::new(ret),
            effect: u.fresh_effect_row(),
        };
        let curried_fn = |u: &mut Self, args: Vec<Ty>, ret: Ty, final_eff: Option<EffectRow>| {
            let mut result = ret;
            let mut eff = final_eff;
            for arg in args.into_iter().rev() {
                let effect = eff.take().unwrap_or_else(|| u.fresh_effect_row());
                result = Ty::Function {
                    arg: Box::new(arg),
                    ret: Box::new(result),
                    effect,
                };
            }
            result
        };
        match builtin {
            Builtin::MapEmpty => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Unit, Ty::Map(Box::new(k), Box::new(v)))
            }
            Builtin::MapFrom => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let arg = Ty::List(Box::new(Ty::Tuple(vec![k.clone(), v.clone()])));
                pure_fn(self, arg, Ty::Map(Box::new(k), Box::new(v)))
            }
            Builtin::MapGet => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let opt = self.option_ty(v.clone());
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v));
                curried_fn(self, vec![k, map_ty], opt, None)
            }
            Builtin::MapGetIn => {
                // Sound 1-level HM fallback scheme (`List[k] -> Map[k, v] -> Option[v]`)
                // for built-in stdlib definitions; user-code call sites use static
                // literal-path peeling in `try_infer_std_map_path_call`.
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let opt = self.option_ty(v.clone());
                let path_ty = Ty::List(Box::new(k.clone()));
                let map_ty = Ty::Map(Box::new(k), Box::new(v));
                curried_fn(self, vec![path_ty, map_ty], opt, None)
            }
            Builtin::MapAssoc => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v.clone()));
                curried_fn(self, vec![k, v, map_ty.clone()], map_ty, None)
            }
            Builtin::MapAssocIn => {
                // Sound 1-level HM fallback scheme (`List[k] -> v -> Map[k, v] -> Map[k, v]`)
                // for built-in stdlib definitions; user-code call sites use static
                // literal-path widening in `try_infer_std_map_path_call`.
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let path_ty = Ty::List(Box::new(k.clone()));
                let map_ty = Ty::Map(Box::new(k), Box::new(v.clone()));
                curried_fn(self, vec![path_ty, v, map_ty.clone()], map_ty, None)
            }
            Builtin::MapDissoc => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v));
                curried_fn(self, vec![k, map_ty.clone()], map_ty, None)
            }
            Builtin::MapMerge => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k), Box::new(v));
                curried_fn(self, vec![map_ty.clone(), map_ty.clone()], map_ty, None)
            }
            Builtin::MapDeepMerge => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::DeepMergeClosed);
                let map_ty = Ty::Map(Box::new(k), Box::new(v));
                curried_fn(self, vec![map_ty.clone(), map_ty.clone()], map_ty, None)
            }
            Builtin::MapHas => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v));
                curried_fn(self, vec![k, map_ty], Ty::Bool, None)
            }
            Builtin::MapCount => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Map(Box::new(k), Box::new(v)), Ty::Int)
            }
            Builtin::MapKeys => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k.clone()), Box::new(v)),
                    Ty::List(Box::new(k)),
                )
            }
            Builtin::MapVals => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k), Box::new(v.clone())),
                    Ty::List(Box::new(v)),
                )
            }
            Builtin::MapEntries => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k.clone()), Box::new(v.clone())),
                    Ty::List(Box::new(Ty::Tuple(vec![k, v]))),
                )
            }
            Builtin::SetEmpty => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Unit, Ty::Set(Box::new(a)))
            }
            Builtin::SetFrom => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::List(Box::new(a.clone())), Ty::Set(Box::new(a)))
            }
            Builtin::SetConj | Builtin::SetDisj => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a.clone()));
                curried_fn(self, vec![a, set_ty.clone()], set_ty, None)
            }
            Builtin::SetHas => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a.clone()));
                curried_fn(self, vec![a, set_ty], Ty::Bool, None)
            }
            Builtin::SetCount => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Set(Box::new(a)), Ty::Int)
            }
            Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDiff => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a));
                curried_fn(self, vec![set_ty.clone(), set_ty.clone()], set_ty, None)
            }
            Builtin::SetToList => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Set(Box::new(a.clone())), Ty::List(Box::new(a)))
            }
            Builtin::StrLen
            | Builtin::StrByteLen
            | Builtin::StrScalarLen
            | Builtin::StrDisplayWidth => pure_fn(self, Ty::String, Ty::Int),
            Builtin::StrSplit => curried_fn(
                self,
                vec![Ty::String, Ty::String],
                Ty::List(Box::new(Ty::String)),
                None,
            ),
            Builtin::StrJoin => curried_fn(
                self,
                vec![Ty::String, Ty::List(Box::new(Ty::String))],
                Ty::String,
                None,
            ),
            Builtin::StrTrim
            | Builtin::StrTrimStart
            | Builtin::StrTrimEnd
            | Builtin::StrUpper
            | Builtin::StrLower
            | Builtin::StrFoldCase
            | Builtin::StrNfc
            | Builtin::StrNfd
            | Builtin::StrNfkc
            | Builtin::StrNfkd => pure_fn(self, Ty::String, Ty::String),
            Builtin::StrIsNfc => pure_fn(self, Ty::String, Ty::Bool),
            Builtin::StrContains
            | Builtin::StrStartsWith
            | Builtin::StrEndsWith
            | Builtin::StrCanonEq => {
                curried_fn(self, vec![Ty::String, Ty::String], Ty::Bool, None)
            }
            Builtin::StrCompare | Builtin::StrCanonCmp => {
                curried_fn(self, vec![Ty::String, Ty::String], Ty::Int, None)
            }
            Builtin::StrIndexOf
            | Builtin::StrByteIndexOf
            | Builtin::StrLastIndexOf
            | Builtin::StrByteLastIndexOf => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::String, Ty::String], opt, None)
            }
            Builtin::StrIndexOfFrom
            | Builtin::StrByteIndexOfFrom
            | Builtin::StrLastIndexOfFrom
            | Builtin::StrByteLastIndexOfFrom => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::String, Ty::Int, Ty::String], opt, None)
            }
            Builtin::StrStripPrefix | Builtin::StrStripSuffix => {
                curried_fn(self, vec![Ty::String, Ty::String], Ty::String, None)
            }
            Builtin::StrSplitOnce | Builtin::StrRsplitOnce => {
                let opt = self.option_ty(Ty::Tuple(vec![Ty::String, Ty::String]));
                curried_fn(self, vec![Ty::String, Ty::String], opt, None)
            }
            Builtin::StrGraphemeAt => {
                let opt = self.option_ty(Ty::String);
                curried_fn(self, vec![Ty::Int, Ty::String], opt, None)
            }
            Builtin::StrReplace => curried_fn(
                self,
                vec![Ty::String, Ty::String, Ty::String],
                Ty::String,
                None,
            ),
            Builtin::StrScalars | Builtin::StrGraphemes => {
                pure_fn(self, Ty::String, Ty::List(Box::new(Ty::String)))
            }
            Builtin::StrCodepoints => {
                pure_fn(self, Ty::String, Ty::List(Box::new(Ty::Int)))
            }
            Builtin::StrFromCodepoints => {
                let res = self.result_ty(Ty::String, Ty::String);
                pure_fn(self, Ty::List(Box::new(Ty::Int)), res)
            }
            Builtin::StrSlice | Builtin::StrScalarSlice => {
                curried_fn(self, vec![Ty::Int, Ty::Int, Ty::String], Ty::String, None)
            }
            Builtin::StrByteSlice => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::Int, Ty::Int, Ty::String],
                    Ty::String,
                    Some(eff),
                )
            }
            Builtin::StrByteSliceOpt => {
                let opt = self.option_ty(Ty::String);
                curried_fn(self, vec![Ty::Int, Ty::Int, Ty::String], opt, None)
            }
            Builtin::StrRepeat => curried_fn(self, vec![Ty::Int, Ty::String], Ty::String, None),
            Builtin::ParseIntRadix => {
                let res = self.result_ty(Ty::Int, Ty::String);
                curried_fn(self, vec![Ty::Int, Ty::String], res, None)
            }
            Builtin::StrConcat => {
                pure_fn(self, Ty::List(Box::new(Ty::String)), Ty::String)
            }
            Builtin::SmartMatch => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Tuple(vec![a.clone(), a]), Ty::Bool)
            }
            Builtin::ModEuclid => {
                let n = self.fresh_ty_var(VarKind::Numeric);
                pure_fn(self, Ty::Tuple(vec![n.clone(), n.clone()]), n)
            }
            Builtin::Inspect | Builtin::PrimToString => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, a, Ty::String)
            }
            Builtin::PrimEq => {
                let a = self.fresh_ty_var(VarKind::Any);
                curried_fn(self, vec![a.clone(), a], Ty::Bool, None)
            }
            Builtin::OpaqueScopeNew => pure_fn(self, Ty::Unit, Ty::Int),
            Builtin::SealOpaqueRecord | Builtin::SealOpaqueLabel => {
                let a = self.fresh_ty_var(VarKind::Any);
                curried_fn(self, vec![Ty::String, Ty::Int, a.clone()], a, None)
            }
            Builtin::InspectScoped => {
                let a = self.fresh_ty_var(VarKind::Any);
                curried_fn(
                    self,
                    vec![Ty::List(Box::new(Ty::Int)), a],
                    Ty::String,
                    None,
                )
            }
            Builtin::Abs => {
                let n = self.fresh_ty_var(VarKind::Numeric);
                pure_fn(self, n.clone(), n)
            }
            Builtin::Min | Builtin::Max => {
                let n = self.fresh_ty_var(VarKind::Numeric);
                curried_fn(self, vec![n.clone(), n.clone()], n, None)
            }
            Builtin::Clamp => {
                let n = self.fresh_ty_var(VarKind::Numeric);
                curried_fn(self, vec![n.clone(), n.clone(), n.clone()], n, None)
            }
            Builtin::Floor | Builtin::Ceil | Builtin::Round | Builtin::FloatToInt => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::Float),
                    ret: Box::new(Ty::Int),
                    effect: eff,
                }
            }
            Builtin::Sqrt
            | Builtin::Exp
            | Builtin::Ln
            | Builtin::Sin
            | Builtin::Cos
            | Builtin::Tan => pure_fn(self, Ty::Float, Ty::Float),
            Builtin::IntToFloat => pure_fn(self, Ty::Int, Ty::Float),
            Builtin::DivEuclid | Builtin::RemEuclid => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Int, Some(eff))
            }
            Builtin::IsNan | Builtin::IsInf | Builtin::IsFinite => {
                pure_fn(self, Ty::Float, Ty::Bool)
            }
            Builtin::ParseInt => {
                let res = self.result_ty(Ty::Int, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::ParseFloat => {
                let res = self.result_ty(Ty::Float, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::ParseRat => {
                let res = self.result_ty(Ty::Rat, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::BitAnd
            | Builtin::BitOr
            | Builtin::BitXor
            | Builtin::BitShl
            | Builtin::BitShr => curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Int, None),
            Builtin::BitNot => pure_fn(self, Ty::Int, Ty::Int),
            Builtin::RecordKeys => {
                let rec = self.fresh_record_var(RecordConstraint::any());
                pure_fn(self, rec, Ty::List(Box::new(Ty::String)))
            }
            Builtin::RecordHas => {
                let rec = self.fresh_record_var(RecordConstraint::any());
                curried_fn(self, vec![Ty::String, rec], Ty::Bool, None)
            }
            Builtin::RecordToMap => {
                let v = self.fresh_ty_var(VarKind::Any);
                let rec = self.fresh_record_var(RecordConstraint::homogeneous(v.clone()));
                pure_fn(self, rec, Ty::Map(Box::new(Ty::String), Box::new(v)))
            }
            Builtin::RatNew => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Rat, Some(eff))
            }
            Builtin::RatFromInt => pure_fn(self, Ty::Int, Ty::Rat),
            Builtin::RatNum | Builtin::RatDen => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::Rat),
                    ret: Box::new(Ty::Int),
                    effect: eff,
                }
            }
            Builtin::RatToFloat => pure_fn(self, Ty::Rat, Ty::Float),
            Builtin::BytesEmpty => pure_fn(self, Ty::Unit, Ty::Bytes),
            Builtin::BytesFromList => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::List(Box::new(Ty::Int))),
                    ret: Box::new(Ty::Bytes),
                    effect: eff,
                }
            }
            Builtin::BytesToList => pure_fn(self, Ty::Bytes, Ty::List(Box::new(Ty::Int))),
            Builtin::BytesFromStr => pure_fn(self, Ty::String, Ty::Bytes),
            Builtin::BytesToStr => {
                let res = self.result_ty(Ty::String, Ty::String);
                pure_fn(self, Ty::Bytes, res)
            }
            Builtin::BytesLen => pure_fn(self, Ty::Bytes, Ty::Int),
            Builtin::BytesGet => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::Int, Ty::Bytes], opt, None)
            }
            Builtin::BytesSet => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::Int, Ty::Int, Ty::Bytes],
                    Ty::Bytes,
                    Some(eff),
                )
            }
            Builtin::BytesPush => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Int, Ty::Bytes], Ty::Bytes, Some(eff))
            }
            Builtin::BytesSlice => {
                curried_fn(self, vec![Ty::Int, Ty::Int, Ty::Bytes], Ty::Bytes, None)
            }
            Builtin::BytesXor => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Bytes, Ty::Bytes], Ty::Bytes, Some(eff))
            }
            Builtin::BytesCtEq => {
                curried_fn(self, vec![Ty::Bytes, Ty::Bytes], Ty::Bool, None)
            }
            Builtin::BytesToHex => pure_fn(self, Ty::Bytes, Ty::String),
            Builtin::BytesFromHex => {
                let res = self.result_ty(Ty::Bytes, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::Base64Encode => pure_fn(self, Ty::Bytes, Ty::String),
            Builtin::Base64Decode => {
                let res = self.result_ty(Ty::Bytes, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::BytesReadU16Be
            | Builtin::BytesReadU16Le
            | Builtin::BytesReadU32Be
            | Builtin::BytesReadU32Le
            | Builtin::BytesReadU64Be
            | Builtin::BytesReadU64Le => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::Int, Ty::Bytes], opt, None)
            }
            Builtin::BytesWriteU16Be
            | Builtin::BytesWriteU16Le
            | Builtin::BytesWriteU32Be
            | Builtin::BytesWriteU32Le => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::Int),
                    ret: Box::new(Ty::Bytes),
                    effect: eff,
                }
            }
            Builtin::BytesWriteU64Be | Builtin::BytesWriteU64Le => {
                pure_fn(self, Ty::Int, Ty::Bytes)
            }
            Builtin::BytesReadF32Be
            | Builtin::BytesReadF32Le
            | Builtin::BytesReadF64Be
            | Builtin::BytesReadF64Le => {
                let opt = self.option_ty(Ty::Float);
                curried_fn(self, vec![Ty::Int, Ty::Bytes], opt, None)
            }
            Builtin::BytesWriteF32Be
            | Builtin::BytesWriteF32Le
            | Builtin::BytesWriteF64Be
            | Builtin::BytesWriteF64Le => pure_fn(self, Ty::Float, Ty::Bytes),
            Builtin::BytesIndexOf | Builtin::BytesLastIndexOf => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::Bytes, Ty::Bytes], opt, None)
            }
            Builtin::BytesIndexOfFrom | Builtin::BytesLastIndexOfFrom => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::Bytes, Ty::Int, Ty::Bytes], opt, None)
            }
            Builtin::BytesIndexOfByte | Builtin::BytesLastIndexOfByte => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::Int, Ty::Bytes], opt, None)
            }
            Builtin::SecretFromBytes => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                pure_fn(self, Ty::Bytes, sec)
            }
            Builtin::SecretFromStr => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                pure_fn(self, Ty::String, sec)
            }
            Builtin::SecretExpose => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                pure_fn(self, sec, Ty::Bytes)
            }
            Builtin::SecretLen => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                pure_fn(self, sec, Ty::Int)
            }
            Builtin::SecretCtEq => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                curried_fn(self, vec![sec.clone(), sec], Ty::Bool, None)
            }
            Builtin::Sha256Bytes | Builtin::Sha512Bytes | Builtin::Blake3Bytes => {
                pure_fn(self, Ty::Bytes, Ty::Bytes)
            }
            Builtin::Sha256Hex | Builtin::Sha512Hex | Builtin::Blake3Hex => {
                pure_fn(self, Ty::Bytes, Ty::String)
            }
            Builtin::HmacSha256 | Builtin::HmacSha512 => {
                curried_fn(self, vec![Ty::Bytes, Ty::Bytes], Ty::Bytes, None)
            }
            Builtin::Blake2bBytes => {
                let res = self.result_ty(Ty::Bytes, Ty::String);
                curried_fn(self, vec![Ty::Int, Ty::Bytes], res, None)
            }
            Builtin::Blake2bHex => {
                let res = self.result_ty(Ty::String, Ty::String);
                curried_fn(self, vec![Ty::Int, Ty::Bytes], res, None)
            }
            Builtin::Blake2bKeyed => {
                let res = self.result_ty(Ty::Bytes, Ty::String);
                curried_fn(self, vec![Ty::Int, Ty::Bytes, Ty::Bytes], res, None)
            }
            Builtin::Blake3Keyed => {
                let res = self.result_ty(Ty::Bytes, Ty::String);
                curried_fn(self, vec![Ty::Bytes, Ty::Bytes], res, None)
            }
            Builtin::Blake3DeriveKey => {
                curried_fn(self, vec![Ty::String, Ty::Bytes], Ty::Bytes, None)
            }
            Builtin::Ed25519Verify => {
                curried_fn(self, vec![Ty::Bytes, Ty::Bytes, Ty::Bytes], Ty::Bool, None)
            }
            Builtin::HmacSha256Secret | Builtin::HmacSha512Secret => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                curried_fn(self, vec![sec, Ty::Bytes], Ty::Bytes, None)
            }
            Builtin::Blake2bKeyedSecret => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                let res = self.result_ty(Ty::Bytes, Ty::String);
                curried_fn(self, vec![Ty::Int, sec, Ty::Bytes], res, None)
            }
            Builtin::Blake3KeyedSecret => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                let res = self.result_ty(Ty::Bytes, Ty::String);
                curried_fn(self, vec![sec, Ty::Bytes], res, None)
            }
            Builtin::Blake3DeriveKeySecret => {
                let sec = Ty::Named(String::from("Secret-Bytes"), Vec::new());
                let res = self.result_ty(sec.clone(), Ty::String);
                curried_fn(self, vec![Ty::String, sec], res, None)
            }
            Builtin::F64Zeros => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::Int),
                    ret: Box::new(Ty::FloatArray),
                    effect: eff,
                }
            }
            Builtin::F64FromList => pure_fn(self, Ty::List(Box::new(Ty::Float)), Ty::FloatArray),
            Builtin::F64ToList => pure_fn(self, Ty::FloatArray, Ty::List(Box::new(Ty::Float))),
            Builtin::F64Len => pure_fn(self, Ty::FloatArray, Ty::Int),
            Builtin::F64Get => {
                let opt = self.option_ty(Ty::Float);
                curried_fn(self, vec![Ty::Int, Ty::FloatArray], opt, None)
            }
            Builtin::F64Set => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::Int, Ty::Float, Ty::FloatArray],
                    Ty::FloatArray,
                    Some(eff),
                )
            }
            Builtin::F64Push => {
                curried_fn(self, vec![Ty::Float, Ty::FloatArray], Ty::FloatArray, None)
            }
            Builtin::F64Slice => curried_fn(
                self,
                vec![Ty::Int, Ty::Int, Ty::FloatArray],
                Ty::FloatArray,
                None,
            ),
            Builtin::F64Sum => pure_fn(self, Ty::FloatArray, Ty::Float),
            Builtin::F64Dot => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::FloatArray, Ty::FloatArray],
                    Ty::Float,
                    Some(eff),
                )
            }
            Builtin::F64Add => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::FloatArray, Ty::FloatArray],
                    Ty::FloatArray,
                    Some(eff),
                )
            }
            Builtin::F64Scale => {
                curried_fn(self, vec![Ty::Float, Ty::FloatArray], Ty::FloatArray, None)
            }
            Builtin::ListGet => {
                let a = self.fresh_ty_var(VarKind::Any);
                let opt = self.option_ty(a.clone());
                curried_fn(self, vec![Ty::Int, Ty::List(Box::new(a))], opt, None)
            }
            Builtin::ListSlice => {
                let a = self.fresh_ty_var(VarKind::Any);
                let list = Ty::List(Box::new(a));
                curried_fn(self, vec![Ty::Int, Ty::Int, list.clone()], list, None)
            }
            Builtin::ListSet => {
                let a = self.fresh_ty_var(VarKind::Any);
                let list = Ty::List(Box::new(a.clone()));
                let opt = self.option_ty(list.clone());
                curried_fn(self, vec![Ty::Int, a, list], opt, None)
            }
            Builtin::ListReverse => {
                let a = self.fresh_ty_var(VarKind::Any);
                let list = Ty::List(Box::new(a));
                pure_fn(self, list.clone(), list)
            }
            Builtin::ListLen => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::List(Box::new(a)), Ty::Int)
            }
            Builtin::JsonParse
            | Builtin::JsonParseExact
            | Builtin::JsonParseStrict
            | Builtin::JsonParseExactStrict => {
                let json_ty = self.named_or_fresh("Json");
                let res = self.result_ty(json_ty, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::JsonStringify | Builtin::JsonStringifyPretty => {
                let json_ty = self.named_or_fresh("Json");
                pure_fn(self, json_ty, Ty::String)
            }
            Builtin::JsonStringifyStrict | Builtin::JsonStringifyPrettyStrict => {
                let json_ty = self.named_or_fresh("Json");
                let res = self.result_ty(Ty::String, Ty::String);
                pure_fn(self, json_ty, res)
            }
            Builtin::IIParse => {
                let ii_ty = self.named_or_fresh("II");
                let res = self.result_ty(ii_ty, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::IIStringify | Builtin::IIStringifyPretty => {
                let ii_ty = self.named_or_fresh("II");
                pure_fn(self, ii_ty, Ty::String)
            }
            Builtin::IITryStringify | Builtin::IITryStringifyPretty => {
                let ii_ty = self.named_or_fresh("II");
                let res = self.result_ty(Ty::String, Ty::String);
                pure_fn(self, ii_ty, res)
            }
            Builtin::IIFormat => {
                let res = self.result_ty(Ty::String, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::U64Add
            | Builtin::U64Sub
            | Builtin::U64Mul
            | Builtin::U64Shr
            | Builtin::U64Rotl
            | Builtin::U64Rotr => curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Int, None),
            Builtin::U64Div | Builtin::U64Rem => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Int, Some(eff))
            }
            Builtin::U64Lt | Builtin::U64Le => {
                curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Bool, None)
            }
            Builtin::U64ToString => pure_fn(self, Ty::Int, Ty::String),
            Builtin::RegexCompile => {
                let res = self.result_ty(Ty::Regex, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::RegexMatch => {
                let mut m_fields = BTreeMap::new();
                m_fields.insert("text".to_string(), Ty::String);
                m_fields.insert("start".to_string(), Ty::Int);
                m_fields.insert("end".to_string(), Ty::Int);
                m_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                let opt_str = self.option_ty(Ty::String);
                m_fields.insert("pos".to_string(), Ty::List(Box::new(opt_str)));
                let match_rec = Ty::Record(FieldRow::from_fields(m_fields, None));
                let opt = self.option_ty(match_rec);
                curried_fn(self, vec![Ty::Regex, Ty::String], opt, None)
            }
            Builtin::RegexMatchAt | Builtin::RegexMatchFrom => {
                let mut m_fields = BTreeMap::new();
                m_fields.insert("text".to_string(), Ty::String);
                m_fields.insert("start".to_string(), Ty::Int);
                m_fields.insert("end".to_string(), Ty::Int);
                m_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                let opt_str = self.option_ty(Ty::String);
                m_fields.insert("pos".to_string(), Ty::List(Box::new(opt_str)));
                let match_rec = Ty::Record(FieldRow::from_fields(m_fields, None));
                let opt = self.option_ty(match_rec);
                curried_fn(self, vec![Ty::Regex, Ty::Int, Ty::String], opt, None)
            }
            Builtin::RegexFindAll => {
                let mut m_fields = BTreeMap::new();
                m_fields.insert("text".to_string(), Ty::String);
                m_fields.insert("start".to_string(), Ty::Int);
                m_fields.insert("end".to_string(), Ty::Int);
                m_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                let opt_str = self.option_ty(Ty::String);
                m_fields.insert("pos".to_string(), Ty::List(Box::new(opt_str)));
                let match_rec = Ty::Record(FieldRow::from_fields(m_fields, None));
                curried_fn(
                    self,
                    vec![Ty::Regex, Ty::String],
                    Ty::List(Box::new(match_rec)),
                    None,
                )
            }
            Builtin::RegexReplace => curried_fn(
                self,
                vec![Ty::Regex, Ty::String, Ty::String],
                Ty::String,
                None,
            ),
            Builtin::GrammarParse => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let mut s_fields = BTreeMap::new();
                s_fields.insert("rule".to_string(), Ty::String);
                s_fields.insert("text".to_string(), Ty::String);
                s_fields.insert("start".to_string(), Ty::Int);
                s_fields.insert("end".to_string(), Ty::Int);
                s_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                s_fields.insert(
                    "subrules".to_string(),
                    Ty::Map(
                        Box::new(Ty::String),
                        Box::new(Ty::List(Box::new(Ty::String))),
                    ),
                );
                let summary_rec = Ty::Record(FieldRow::from_fields(s_fields, None));
                let opt = self.option_ty(summary_rec);
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![g_rec, Ty::String, Ty::String], opt, Some(eff))
            }
            Builtin::GrammarParseTree => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let node_ty = self.named_or_fresh("Parse-Node");
                let opt = self.option_ty(node_ty);
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![g_rec, Ty::String, Ty::String], opt, Some(eff))
            }
            Builtin::GrammarParseResult => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let node_ty = self.named_or_fresh("Parse-Node");
                let err_ty = self.parse_error_ty();
                let res = self.result_ty(node_ty, err_ty);
                curried_fn(self, vec![g_rec, Ty::String, Ty::String], res, None)
            }
            Builtin::GrammarParseSpans => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let span_ty = self.named_or_fresh("Span-Node");
                let err_ty = self.parse_error_ty();
                let res = self.result_ty(span_ty, err_ty);
                curried_fn(self, vec![g_rec, Ty::String, Ty::String], res, None)
            }
            Builtin::GrammarParseOpts => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let opts_rec = self.grammar_opts_ty();
                let node_ty = self.named_or_fresh("Parse-Node");
                let err_ty = self.parse_error_ty();
                let res = self.result_ty(node_ty, err_ty);
                curried_fn(
                    self,
                    vec![opts_rec, g_rec, Ty::String, Ty::String],
                    res,
                    None,
                )
            }
            Builtin::GrammarParseSpansOpts => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let opts_rec = self.grammar_opts_ty();
                let span_ty = self.named_or_fresh("Span-Node");
                let err_ty = self.parse_error_ty();
                let res = self.result_ty(span_ty, err_ty);
                curried_fn(
                    self,
                    vec![opts_rec, g_rec, Ty::String, Ty::String],
                    res,
                    None,
                )
            }
            Builtin::GrammarScanSpans => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let span_ty = self.scan_span_ty();
                let err_ty = self.parse_error_ty();
                let res = self.result_ty(Ty::List(Box::new(span_ty)), err_ty);
                curried_fn(self, vec![g_rec, Ty::String, Ty::String], res, None)
            }
            Builtin::GrammarScanSpansOpts => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let opts_rec = self.grammar_opts_ty();
                let span_ty = self.scan_span_ty();
                let err_ty = self.parse_error_ty();
                let res = self.result_ty(Ty::List(Box::new(span_ty)), err_ty);
                curried_fn(
                    self,
                    vec![opts_rec, g_rec, Ty::String, Ty::String],
                    res,
                    None,
                )
            }
            Builtin::RecordMerge => {
                // Unreachable when reached via `infer` (blocked at `Base::Builtin(RecordMerge)`);
                // handled directly in `infer_call` with Leijen Scoped Labels row merging.
                let r1 = self.fresh_record_var(RecordConstraint::any());
                let r2 = self.fresh_record_var(RecordConstraint::any());
                let ro = self.fresh_field_row();
                curried_fn(self, vec![r1, r2], Ty::Record(ro), None)
            }
            Builtin::GrammarReduceFlat | Builtin::GrammarReduceFlatOpts => {
                // Unreachable when reached via `infer` (blocked at `Base::Builtin`);
                // handled directly in `infer_call` via `try_infer_grammar_reduce_flat_call`.
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let red_rec = self.fresh_record_var(RecordConstraint::any());
                let plan_ty = self.fresh_ty_var(VarKind::Any);
                let ret_val = self.fresh_ty_var(VarKind::Any);
                let err_ty = self.parse_error_ty();
                let res = self.result_ty(ret_val, err_ty);
                let mut params = Vec::new();
                if builtin == Builtin::GrammarReduceFlatOpts {
                    params.push(self.grammar_opts_ty());
                }
                params.extend([g_rec, Ty::String, red_rec, plan_ty, Ty::String]);
                curried_fn(self, params, res, None)
            }
            Builtin::GrammarTrace | Builtin::GrammarTraceOpts => {
                let g_rec = self.fresh_record_var(RecordConstraint::homogeneous(Ty::Regex));
                let mut s_fields = BTreeMap::new();
                s_fields.insert("rule".to_string(), Ty::String);
                s_fields.insert("text".to_string(), Ty::String);
                s_fields.insert("start".to_string(), Ty::Int);
                s_fields.insert("end".to_string(), Ty::Int);
                s_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                s_fields.insert(
                    "subrules".to_string(),
                    Ty::Map(
                        Box::new(Ty::String),
                        Box::new(Ty::List(Box::new(Ty::String))),
                    ),
                );
                let summary_rec = Ty::Record(FieldRow::from_fields(s_fields, None));
                let opt = self.option_ty(summary_rec);
                let mut ev_fields = BTreeMap::new();
                ev_fields.insert("kind".to_string(), Ty::String);
                ev_fields.insert("rule".to_string(), Ty::String);
                ev_fields.insert("depth".to_string(), Ty::Int);
                ev_fields.insert("offset".to_string(), Ty::Int);
                ev_fields.insert("end".to_string(), Ty::Int);
                ev_fields.insert("detail".to_string(), Ty::String);
                ev_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                let ev_rec = Ty::Record(FieldRow::from_fields(ev_fields, None));
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                let mut params = Vec::new();
                if builtin == Builtin::GrammarTraceOpts {
                    params.push(self.grammar_opts_ty());
                }
                params.extend([g_rec, Ty::String, Ty::String]);
                curried_fn(
                    self,
                    params,
                    Ty::Tuple(vec![opt, Ty::List(Box::new(ev_rec))]),
                    Some(eff),
                )
            }
            Builtin::IsUnit
            | Builtin::IsInt
            | Builtin::IsFloat
            | Builtin::IsRat
            | Builtin::IsBool
            | Builtin::IsString
            | Builtin::IsKeyword
            | Builtin::IsList
            | Builtin::IsRecord
            | Builtin::IsMap
            | Builtin::IsSet
            | Builtin::IsBytes
            | Builtin::IsSecretBytes
            | Builtin::IsFloatArray
            | Builtin::IsRegex => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, a, Ty::Bool)
            }
            Builtin::KeywordName => pure_fn(self, Ty::Keyword, Ty::String),
            Builtin::KeywordNs => {
                let opt_str = self.option_ty(Ty::String);
                pure_fn(self, Ty::Keyword, opt_str)
            }
            Builtin::KeywordFrom => {
                let opt_str = self.option_ty(Ty::String);
                let res_kw = self.result_ty(Ty::Keyword, Ty::String);
                curried_fn(self, vec![opt_str, Ty::String], res_kw, None)
            }
            Builtin::KeywordQualify => {
                let res_kw = self.result_ty(Ty::Keyword, Ty::String);
                curried_fn(self, vec![Ty::Keyword, Ty::Keyword], res_kw, None)
            }
            Builtin::InvokeRestart => {
                let arg = self.fresh_ty_var(VarKind::Any);
                let ret = self.fresh_ty_var(VarKind::Any);
                curried_fn(self, vec![Ty::Keyword, arg], ret, None)
            }
            Builtin::TryRestart => {
                let arg = self.fresh_ty_var(VarKind::Any);
                let ret = self.fresh_ty_var(VarKind::Any);
                curried_fn(self, vec![Ty::Keyword, arg, ret.clone()], ret, None)
            }
            _ => self.fresh_ty_var(VarKind::Any),
        }
    }

    /// Resolves the canonical built-in nominal `Adt` or `Record` definition for
    /// `name` with exact arity `expected_params` strictly from
    /// `canonical_type_defs`, never consulting `type_defs` for user shadows or
    /// renamed imports. Records a canonical dependency on active session
    /// capture frames when found, or overflows active capture frames
    /// fail-closed when the canonical definition is absent or mismatched.
    fn lookup_session_tracked_builtin_type_qname(
        &mut self,
        name: &str,
        expected_params: usize,
    ) -> Option<String> {
        if let Some(def) = self.scopes.canonical_type_defs.get(name) {
            let qname = def.qualified_name();
            let valid_nominal = match def {
                super::TypeDef::Adt(adt) => adt.param_count == expected_params,
                super::TypeDef::Record(rec) => rec.param_count == expected_params,
                super::TypeDef::Alias { .. } | super::TypeDef::Contract { .. } => false,
            };
            if valid_nominal
                && qname == name
                && !qname.contains(crate::common::NOMINAL_PROVENANCE_SEP)
            {
                Self::record_session_canonical_dep_lookup_on(
                    &mut self.scopes.session_dep_capture_stack,
                    def,
                );
                return Some(name.to_string());
            }
        }
        if !self.scopes.session_dep_capture_stack.is_empty() {
            self.mark_session_dep_capture_overflow();
        }
        None
    }

    /// Nominal `Option a` when canonically declared in `canonical_type_defs`
    /// (standard prelude), falling back to a structural variant only for bare
    /// prelude-less compiler unit tests.
    pub(super) fn option_ty(&mut self, inner: Ty) -> Ty {
        if let Some(qname) = self.lookup_session_tracked_builtin_type_qname("Option", 1) {
            Ty::Named(qname, vec![inner])
        } else {
            let mut fields = BTreeMap::new();
            fields.insert("Some".to_string(), inner);
            fields.insert("None".to_string(), Ty::Unit);
            let tail = Some(self.fresh_field_row_var());
            Ty::Variant(FieldRow::from_fields(fields, tail))
        }
    }

    /// Nominal `Result a e` when canonically declared in `canonical_type_defs`
    /// (standard prelude), falling back to a structural variant only for bare
    /// prelude-less compiler unit tests.
    pub(super) fn result_ty(&mut self, ok: Ty, err: Ty) -> Ty {
        if let Some(qname) = self.lookup_session_tracked_builtin_type_qname("Result", 2) {
            Ty::Named(qname, vec![ok, err])
        } else {
            let mut fields = BTreeMap::new();
            fields.insert("Ok".to_string(), ok);
            fields.insert("Err".to_string(), err);
            let tail = Some(self.fresh_field_row_var());
            Ty::Variant(FieldRow::from_fields(fields, tail))
        }
    }

    pub(super) fn named_or_fresh(&mut self, name: &str) -> Ty {
        if let Some(qname) = self.lookup_session_tracked_builtin_type_qname(name, 0) {
            Ty::Named(qname, Vec::new())
        } else {
            Ty::Named(format!("__kikko_unloaded::{}", name), Vec::new())
        }
    }

    pub(super) fn parse_error_ty(&mut self) -> Ty {
        if let Some(qname) = self.lookup_session_tracked_builtin_type_qname("Parse-Error", 0) {
            return Ty::Named(qname, Vec::new());
        }
        let mut err_fields = BTreeMap::new();
        err_fields.insert("kind".to_string(), Ty::String);
        err_fields.insert("offset".to_string(), Ty::Int);
        err_fields.insert("line".to_string(), Ty::Int);
        err_fields.insert("col".to_string(), Ty::Int);
        err_fields.insert("rule".to_string(), Ty::String);
        err_fields.insert("expected".to_string(), Ty::List(Box::new(Ty::String)));
        err_fields.insert("found".to_string(), Ty::String);
        err_fields.insert("committed".to_string(), Ty::Bool);
        err_fields.insert("message".to_string(), Ty::String);
        Ty::Record(FieldRow::from_fields(err_fields, None))
    }

    pub(super) fn grammar_opts_ty(&mut self) -> Ty {
        if let Some(qname) = self.lookup_session_tracked_builtin_type_qname("Grammar-Opts", 0) {
            return Ty::Named(qname, Vec::new());
        }
        let mut opt_fields = BTreeMap::new();
        opt_fields.insert("max-depth".to_string(), Ty::Int);
        opt_fields.insert("max-steps".to_string(), Ty::Int);
        opt_fields.insert("max-bytes".to_string(), Ty::Int);
        Ty::Record(FieldRow::from_fields(opt_fields, None))
    }

    pub(super) fn scan_span_ty(&mut self) -> Ty {
        if let Some(qname) = self.lookup_session_tracked_builtin_type_qname("Scan-Span", 0) {
            return Ty::Named(qname, Vec::new());
        }
        let mut span_fields = BTreeMap::new();
        span_fields.insert("rule".to_string(), Ty::String);
        span_fields.insert("depth".to_string(), Ty::Int);
        span_fields.insert("start".to_string(), Ty::Int);
        span_fields.insert("end".to_string(), Ty::Int);
        Ty::Record(FieldRow::from_fields(span_fields, None))
    }
}
