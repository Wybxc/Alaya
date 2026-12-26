import Alaya.Syntax.Raw

/-! Diagnostics shared by the type checker, library linker and proof checker. -/

namespace Alaya

inductive Error where
  | unbound (index : Nat)
  | typeParam (index bound : Nat)
  | unknownType (id : Id)
  | unknownConst (id : Id)
  | unknownFact (id : Id)
  | arity (id : Id) (expected actual : Nat)
  | notFunction (actual : RawTy)
  | mismatch (expected actual : RawTy)
  | conflict (id : Id)
  | badNative (id : Id)
  | opaqueDefinition (id : Id)
  | expectedCall (id : Id)
  | targetMismatch
  | roundTrip
  deriving Repr, DecidableEq, BEq

abbrev Result := Except Error

end Alaya
