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

/-- Compare the exact syntax of a statement. Use `replay` to obtain proof evidence. -/
def Fact.matches (f : Fact I) (goal : Raw) : Bool :=
  f.statement.erase == goal

/-- Keep the statement and transport the existing proof. The proof's derivation
may use more lemmas than the statement mentions. It must remain available. -/
def Fact.transport {K : Interpretation s} (f : Fact I)
    (h : AgreeOn I K f.statement.support) : Fact K where
  id := f.id
  params := f.params
  statement := f.statement
  proof η := (denote_congr (η := η) f.statement h Env.empty Env.empty
    (fun v => nomatch v)).mpr (f.proof η)

variable {S : TypeSig}

/-- Reuse a theorem under an extension of a common type table’s constants. -/
def Fact.promote {xs ys : List (Decl S)} (h : xs ⊆ ys)
    (J : Interpretation ⟨S, ys⟩) (f : Fact (restrict h J)) : Fact J where
  id := f.id
  params := f.params
  statement := f.statement.promote h
  proof η := (denote_promote h J η f.statement (Env.empty (I := J) (η := η))
    (Env.empty (I := restrict h J) (η := η)) (fun v => nomatch v)).mpr (f.proof η)

/-- Lift a theorem with agreement restricted to the support of its statement. -/
def Fact.liftOn (f : Fact I) (e : Embedding s t)
    (hc : CompatibleOn e I J f.statement.support) : Fact J where
  id := f.id
  params := f.params
  statement := f.statement.lift e
  proof η := by
    have h := denote_lift_on e I J f.statement hc η Env.empty Env.empty (fun v => nomatch v)
    exact Eq.mpr h (f.proof η)

/-- Transport a theorem across a compatible embedding using `denote_lift`. -/
def Fact.lift (e : Embedding s t) (hc : Compatible e I J) (f : Fact I) : Fact J :=
  f.liftOn e (hc.on _)

end Alaya
