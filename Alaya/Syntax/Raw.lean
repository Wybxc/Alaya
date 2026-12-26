import Std

/-! Unchecked syntax for building, exchanging and inspecting expressions. -/

namespace Alaya

/-- The identifier used to look up a type constructor or a constant in a signature. -/
abbrev Id := String

mutual
/-- Type parameters are numbered from zero. Constructor arguments are explicit. -/
inductive RawTy where
  | param (index : Nat)
  | ctor (id : Id) (args : RawArgs)
  | prop
  | arr (dom cod : RawTy)
  deriving Repr, DecidableEq
inductive RawArgs where
  | nil
  | cons (head : RawTy) (tail : RawArgs)
  deriving Repr, DecidableEq
end

/- The mutual BEq derivation generates partial auxiliaries. Reuse the
structural decision procedure so the kernel can inspect the comparison. -/
instance instBEqRawTy : BEq RawTy := instBEqOfDecidableEq
instance instBEqRawArgs : BEq RawArgs := instBEqOfDecidableEq

def RawTy.con (id : Id) (args : List RawTy := []) : RawTy :=
  .ctor id (args.foldr RawArgs.cons .nil)

def RawArgs.list : RawArgs → List RawTy
  | .nil => []
  | .cons a as => a :: as.list

/-- A de Bruijn term. Variable zero refers to the innermost binder. -/
inductive Raw where
  | var (index : Nat)
  | const (id : Id) (args : List RawTy := [])
  | app (fn arg : Raw)
  | lam (dom : RawTy) (body : Raw)
  deriving Repr, DecidableEq, BEq

/-- Encode a nonrecursive let as an application of a lambda. -/
def Raw.letE (dom : RawTy) (x body : Raw) : Raw := .app (.lam dom body) x

end Alaya
