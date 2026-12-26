import Alaya.Module.Linking

/-! Closed theorems over an interpretation, with explicit type parameters. -/

namespace Alaya

/-- The theorem environment is separate from the constants. Each entry proves
    its own checked statement uniformly over all object-type parameters. -/
structure Fact {s : Signature} (J : Interpretation s) where
  id : Id
  params : Nat
  statement : Term s params [] .prop
  proof : ∀ η : TyEnv params, denote J η Env.empty statement

variable {s t : Signature} {I : Interpretation s} {J : Interpretation t}

/-- Compare the exact syntax of a statement. Use `replayFact` to obtain proof evidence. -/
def Fact.matches (f : Fact I) (goal : Raw) : Bool :=
  f.statement.erase == goal

variable {S : TypeSig}

/-- Reuse a theorem under an extension of a common type table’s constants. -/
def Fact.promote {xs ys : List (Decl S)} (h : xs ⊆ ys)
    (J : Interpretation ⟨S, ys⟩) (f : Fact (restrict h J)) : Fact J where
  id := f.id
  params := f.params
  statement := f.statement.promote h
  proof η := (denote_promote h J η f.statement (Env.empty (I := J) (η := η))
    (Env.empty (I := restrict h J) (η := η)) (fun v => nomatch v)).mpr (f.proof η)

/-- Transport a theorem across a compatible embedding using `denote_lift`. -/
def Fact.lift (e : Embedding s t) (hc : Compatible e I J) (f : Fact I) : Fact J where
  id := f.id
  params := f.params
  statement := f.statement.lift e
  proof η := by
    have h := denote_lift e I J hc η (Env.empty (I := I) (η := η))
      (Env.empty (I := J) (η := η)) (fun v => nomatch v) f.statement
    exact Eq.mpr h (f.proof η)

end Alaya
