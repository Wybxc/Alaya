import Alaya.Proof.Context
import Alaya.Language.Audit

namespace AlayaTest.ProofLanguage
open Alaya.Proof (Plan)

-- Coverage is stronger than the validity of the root. A required child
-- cannot be omitted even if the reconstruction ignores its result.
private def mandatory : Plan (fun b : Bool => b = true) true :=
  .refine (fun _ : Unit => false) (fun _ => rfl) (fun _ => .need false)

example : ¬ mandatory.Covered := fun h => Bool.false_ne_true (h ())

-- One mandatory sibling may itself be unprovable. Changing the
-- selected subtree can never erase the sibling from the package.
private def SideGoal (ok : Bool) := ok = true

private def withSibling (other : Bool) : Plan.Context SideGoal true true :=
  .under (inferInstanceAs (DecidableEq Bool))
    (fun i => if i then true else other) (fun _ => rfl)
    true .here (fun _ _ => .need _)

example (p : Plan SideGoal true) :
    ¬ ((withSibling false).plug p).Covered := by
  intro h
  have rest := ((Plan.Context.coverage _ _).mp h).2
  have missing := rest.2 false Bool.false_ne_true
  simp [Plan.Covered, SideGoal] at missing

example (p q : Plan SideGoal true) (old : ((withSibling true).plug p).Covered)
    (new : q.Covered) : ((withSibling true).plug q).Covered :=
  ((withSibling true).replace p q old new).1

run_meta Alaya.Language.audit [
  ``Plan.Context.coverage, ``Plan.Context.replace, ``Plan.sound, ``Plan.sound_judgment]

end AlayaTest.ProofLanguage
