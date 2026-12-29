import Svr.Logic.Symbolic.Composition
import BorrowTest.Resource.Effect

/-! Replacement for verification, including framed state. No equality of
executions or private choices is needed. The replacement has its own
operational adequacy proof in Effect. -/
namespace BorrowTest.Resource.Effect
open Svr
open Svr.Logic Svr.Spec
open BorrowTest.Borrow
open scoped Noel.Logic

variable {A B : Type}

def Refines (new old : Effect A) : Prop :=
  ∀ s K, checks old s K → checks new s K

namespace Refines

theorem refl (c : Effect A) : Refines c c := fun _ _ => id

theorem trans {a b c : Effect A} (ab : Refines a b) (bc : Refines b c) :
    Refines a c := fun s K h => ab s K (bc s K h)

theorem provider {run₁ run₂ : Machine A} {spec : Contract State (A × State)}
    (new : Provides run₂ spec) (old : Provides run₁ spec) :
    Refines (call run₂ spec new) (call run₁ spec old) := by
  intro s K h
  exact (checks_call ..).mpr ((checks_call ..).mp h)

/-- Congruence on either side of a bind. The second premise is
universal in the returned value, including abstract borrowed names. -/
theorem bind {a b : Effect A} {k l : A → Effect B}
    (first : Refines a b) (rest : ∀ v, Refines (k v) (l v)) :
    Refines (a.bind k) (b.bind l) := by
  intro s K h
  rw [checks_bind] at h ⊢
  apply first
  exact wp_mono _ h fun ⟨v,t⟩ => rest v t K

theorem branch (p : Prop) [Decidable p] {a b c d : Effect A}
    (yes : Refines a b) (no : Refines c d) :
    Refines (Effect.branch p a c) (Effect.branch p b d) := by
  intro s K h
  rw [checks_branch] at h ⊢
  exact ⟨fun hp => yes s K (h.1 hp), fun hn => no s K (h.2 hn)⟩

/-- The replacement must make its actual transition. A client keeps its
outside frame and receives the postcondition on that actual result. -/
theorem framed {a b : Effect A} (replace : Refines a b)
    {s : State} {K : A → State → Prop} (checked : checks b s K) (F : Authority.Spatial) :
    Authority.own s ∗ₙ F ⊢ₙ spatial a s (fun x => delivered s K x ∗ₙ F) :=
  Effect.frame (replace s K checked) F

run_meta Alaya.Language.audit [``refl, ``trans, ``provider, ``bind, ``branch, ``framed]
#print axioms bind
#print axioms framed

end Refines
end BorrowTest.Resource.Effect
