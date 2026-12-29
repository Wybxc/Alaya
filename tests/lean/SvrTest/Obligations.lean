import Svr.VC.Rules
import Alaya.Language.Audit

namespace SvrTest.Obligations
open Svr.Semantics Svr.Rust Svr.VC

variable (s : Values) (e : Edge) (pc : Point)

private def accept : Condition := fun _ _ => True
private def reject : Condition := fun _ _ => False

-- Neither a trivial suffix nor a trivial external postcondition can hide a failed check.
example : ¬ actionVC [] 1 [accept] s (fun _ => True) (.guard (.num 0) e) :=
  fun h => (by decide : (0 : Int) ≠ 1) h.1
example : ¬ focus pc s True [(.auto, some (.num 0))] := by
  simp [focus, Goal, Assertion, Scalar.eval]
example (steps : Steps) : ¬ focus pc s False steps := fun h => focus_next h

-- Return ignores successors and delivers its own result. Fault and absent edges fail.
example : actionVC [] 1 [reject] s (fun t => t 0 = 5) (.ret [.num 5]) := rfl
example : ¬actionVC [] 1 [accept] s (fun _ => True)
    (.assign 0 [⟨⟨1,1⟩,false,.tag 8⟩] (.fields [.num 8]) e) := by
  intro h
  exact (by decide : ¬(8 : Int) ≤ 7) h.1.2.1
example : ¬ actionVC [] 1 [] s (fun _ => True) .fault := id
example : ¬ actionVC [] 1 [] s (fun _ => True) (.jump e) := id
example : ¬ actionVC [] 1 [accept] s (fun _ => True) (.call 0 [] ⟨[],0,[],.direct e⟩) := id

-- A failing untaken arm is harmless. A missing default cannot discharge an unmatched key.
example : actionVC [] 1 [accept, reject] s (fun _ => True) (.switch (.num 3) [(3,e)] e) :=
  ⟨fun _ => trivial, fun ne => (ne rfl).elim⟩
example : ¬ casesVC 4 [3] [accept] s (fun _ => True) :=
  fun h => h.2 (by decide)

run_meta Alaya.Language.audit [``focus_next, ``Svr.Logic.Provides.call]

end SvrTest.Obligations
