import Alaya.Syntax.Type

/-! Declarations available to the type checker. -/

namespace Alaya

/-- The type of a constant, universally quantified over `params` type variables. -/
structure Scheme (S : TypeSig) where
  params : Nat
  body : Ty S params
  deriving DecidableEq

/-- A constant described by its ID, display name, optional Lean binding and type scheme. -/
structure Decl (S : TypeSig) where
  id : Id
  name : String
  native : Option String
  scheme : Scheme S
  deriving DecidableEq

/-- The type constructors and constants available in an object language. -/
structure Signature where
  types : TypeSig
  consts : List (Decl types)

abbrev ConstKey (s : Signature) := { d : Decl s.types // d ∈ s.consts }

end Alaya
