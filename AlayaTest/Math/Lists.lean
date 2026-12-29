import Validation.Math.Reduction
import AlayaTest.Math.Inputs
import Alaya.Library.Prelude
import Alaya.Module.Fact
import Alaya.Typing.Checker

namespace AlayaTest.Math
open Alaya
open Prelude

def mapped := readTerm sig 0 [] Inputs.sample (list bool) (by decide +kernel)

theorem map_even : closed I mapped = [true, false, true] := by
  run_tac Validation.Math.byReduction

def assocTerm := readTerm sig 1 [] (Inputs.assoc (.param 0)) .prop (by decide +kernel)

attribute [local irreducible] assocTerm

theorem assoc_correspondence (η : TyEnv 1) :
    denote I η Env.empty assocTerm ↔
      ∀ xs ys zs : List (η 0), (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  run_tac Validation.Math.byReduction

def appendAssoc : Fact I where
  id := "List.append_assoc"
  params := 1
  statement := assocTerm
  proof η := (assoc_correspondence η).mpr (@List.append_assoc (η 0))

theorem assocNat : ∀ xs ys zs : List Nat, (xs ++ ys) ++ zs = xs ++ (ys ++ zs) :=
  (assoc_correspondence (fun _ => Nat)).mp (appendAssoc.proof (fun _ => Nat))
theorem assocBool : ∀ xs ys zs : List Bool, (xs ++ ys) ++ zs = xs ++ (ys ++ zs) :=
  (assoc_correspondence (fun _ => Bool)).mp (appendAssoc.proof (fun _ => Bool))

/-- An independent proof with no access to the registered fact. -/
theorem assocByInduction {A : Type} (xs ys zs : List A) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

end AlayaTest.Math
