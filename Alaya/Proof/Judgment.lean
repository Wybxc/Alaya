import Alaya.Proof.Derivation
import Alaya.Module.Fact
import Alaya.Typing.Checker

/-! Open judgments over the same types and environments used for terms. -/

namespace Alaya.Proof

structure Judgment (s : Signature) (n : Nat) where
  vars : Ctx s n
  assumptions : List (Term s n vars .prop)
  conclusion : Term s n vars .prop

variable {s : Signature} {n : Nat}

def Judgment.holds (j : Judgment s n) (I : Interpretation s) : Prop :=
  ∀ (η : TyEnv n) (ρ : Env I η j.vars),
    (∀ p ∈ j.assumptions, denote I η ρ p) → denote I η ρ j.conclusion

/-- A finished library fact is a judgment with empty local contexts. -/
def ofFact {I : Interpretation s} (f : Fact I) : Judgment s f.params :=
  ⟨[], [], f.statement⟩

theorem ofFact_holds {I : Interpretation s} (f : Fact I) : (ofFact f).holds I := by
  intro η ρ _
  have h : @ρ = @Env.empty s f.params I η := by
    funext a v
    exact nomatch v
  rw [h]
  exact f.proof η

/-- Both stacks use index zero for the newest entry. Term and hypothesis
indices are separate namespaces. -/
structure LocalContext where
  vars : List RawTy := []
  hypotheses : List Raw := []
  deriving Repr

def LocalContext.extend (ctx : LocalContext) : Extension → LocalContext
  | .variableOf a => ⟨a :: ctx.vars, ctx.hypotheses.map (shift 1 0)⟩
  | .assumption p => ⟨ctx.vars, p :: ctx.hypotheses⟩

def LocalContext.check (ctx : LocalContext) (r : Resolver s) (n : Nat) (goal : Raw) :
    Result (Judgment s n) := do
  let Γ ← ctx.vars.mapM (RawTy.checkUsing r.types n)
  let read := fun p => (r.checkAs n Γ p .prop).map Subtype.val
  return ⟨Γ, ← ctx.hypotheses.mapM read, ← read goal⟩

/-- The closed statement to submit to the native backend. -/
def LocalContext.close (ctx : LocalContext) (goal : Raw) : Raw :=
  let body := ctx.hypotheses.foldl (fun p h => binary "Imp" h p) goal
  ctx.vars.foldl (fun p a => all a p) body

end Alaya.Proof
