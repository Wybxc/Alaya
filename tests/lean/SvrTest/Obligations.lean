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
example : ¬ focus pc s True [.math .auto (some (.num 0))] := by
  simp [focus, Goal, Assertion, Scalar.eval]
example : ¬ focus pc s True [.spatial ⟨.pure (.num 0)⟩] := by
  simp [focus, Svr.Spec.Formula.holds, Scalar.eval]

open Svr.Logic Svr.Logic.Spatial

-- Interpret each field as emp. A rule valid in every BI must still
-- preserve the arithmetic facts when ownership carries no information.
private theorem preserves {p q : Svr.Spec.SpatialFormula}
    (rule : Checkpoint.Entails p q) (ok : p.balanced = true) (hp : p.holds s) :
    q.holds s := by
  let cell : Nat → Int → Noel.Assertion Memory.Piece := fun _ _ => Noel.Connectives.emp
  have empty (keys : List Nat) : View.bundle cell s keys = Noel.Connectives.emp := by
    induction keys with
    | nil => rfl
    | cons i xs ih => rw [View.bundle, ih, Noel.BI.sep_emp.to_eq]
  have h := Noel.Complete.trans (rule _ _ cell s) (View.facts cell s q)
  rw [View.realize cell s ok hp, empty] at h
  exact h ⟨Noel.RA.unit,Noel.RA.unit_ok⟩ trivial

example {b : Body} {c : Control} (steps : Steps) (ok : Supported b c steps)
    (rules : Derivable steps) : ¬ focus pc s False steps := by
  intro h
  induction steps with
  | nil => exact h
  | cons step more ih =>
    have tail : Supported b c more := fun a mem => ok a (.tail _ mem)
    cases step with
    | proved _ _ _ _ _ => exact ih tail rules.2 (h.2 (applyGiven (rules.1 s) h.1))
    | checkpoint _ _ => exact h
    | math how cut =>
      cases cut with
      | none => exact ih tail rules (by simpa only [focus, Goal] using h)
      | some _ =>
        simp only [focus, Goal, Svr.VC.Assertion] at h
        exact ih tail rules (h.2 h.1)
    | spatial _ => exact ih tail rules (h.2 h.1)
    | via p q _ =>
      have fit := ok _ (.head _)
      exact ih tail rules.2 (h.2 (preserves s rules.1 fit.1.1 h.1))

-- Return ignores successors and delivers its own result. Fault and absent edges fail.
example : actionVC [] 1 [reject] s (fun t => t 0 = 5) (.ret [.num 5]) := rfl
example : ¬actionVC [] 1 [accept] s (fun _ => True)
    (.assign 0 [⟨⟨1,1⟩,false,.tag 8⟩] (.fields [.num 8]) e) := by
  intro h
  exact (by decide : ¬(8 : Int) ≤ 7) h.1.2.1
example : ¬ actionVC [] 1 [] s (fun _ => True) .fault := id
example : ¬ actionVC [] 1 [] s (fun _ => True) (.jump e) := id
example : ¬ actionVC [] 1 [accept] s (fun _ => True) (.call 0 [] {loans := [], dest := 0, result := [], resume := .direct e}) := id

-- A failing untaken arm is harmless. A missing default cannot discharge an unmatched key.
example : actionVC [] 1 [accept, reject] s (fun _ => True) (.switch (.num 3) [(3,e)] e) :=
  ⟨fun _ => trivial, fun ne => (ne rfl).elim⟩
example : ¬ casesVC 4 [3] [accept] s (fun _ => True) :=
  fun h => h.2 (by decide)

run_meta Alaya.Language.audit [``preserves, ``focus_next, ``Svr.Logic.Provides.call]

end SvrTest.Obligations
