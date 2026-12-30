import Svr.Logic.Program.View

/-! Open the requested cells at a local assertion or a loop header.
The execution guard temporarily gives up precisely those claims.
Restoring it consumes the assertion that was actually established. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Spec Noel Jingle.Std
open scoped Noel.Logic

structure Checkpoint where
  formula : SpatialFormula
  deriving Lean.ToExpr

namespace Checkpoint
open Memory

def Fits (p : Checkpoint) (b : Body) (c : Control) : Prop :=
  p.formula.balanced = true ∧ AvailableAt b c p.formula.keys

instance (p b c) : Decidable (Fits p b c) := by
  unfold Fits
  infer_instance

def input (p : Checkpoint) (s : Values) : LocalAssertion := fun f F c gs m =>
  let xs := (chooseFields f.fields p.formula.keys).getD []
  let piece := Piece.fields xs (p.formula.keys.map s.get)
  letI : Model := m
  owns (grant F piece) c.heap gs ∗ₙ
    View.denote (View.atSlot (f.fields[·]?)) s p.formula ∗ₙ Memory.owns resources Piece.unit

variable {b : Body} {c : Control} {f : Frame} {s : Values} {h : Radium.Heap}
  {F : Footprint} {p : Checkpoint} {i : Image} {loans : Schedule}
  {ps : LifetimeLogic.Permissions} {K : Values → Prop} {n : Nat}

private theorem access (fit : p.Fits b c) (ok : p.formula.holds s)
    (ready : Holds b f h c s) (outer : Framed F h f) (cfg : Config) (gs : Accounts) (m : Model) :
    letI : Model := m
    let view := p.input s f F ⟨cfg,h⟩ gs m
    (owns F h gs ⊢ₙ BasicUpdate.upd view) ∧ (view ⊢ₙ BasicUpdate.upd (owns F h gs)) := by
  letI : Model := m
  obtain ⟨xs,sel,exposed⟩ := project ready outer fit.2
  have eq := View.fields_eq (m := m) (f.fields[·]?) s sel.1 sel.2
  rw [← View.realize _ _ fit.1 ok] at eq
  simp only [input,choose_iff.mpr sel,Option.getD_some,← eq]
  exact ⟨exposed.expose,exposed.collect⟩

/-- Entry, including every back edge, must reestablish the assertion
using the current observation and the actual initialized frame. -/
theorem establish (fit : p.Fits i.body c) (ok : p.formula.holds s)
    (next : StmtWP loans i c ps s K n (p.input s)) :
    StmtWP loans i c ps s K n := by
  intro f h k gs F ready room outer
  exact Fragment.enter (fun m => (access fit ok ready outer _ _ m).1)
    (next f h k gs F ready room outer)

/-- Recover pure facts from the open BI assertion. The same occurrence
is needed again to collect the loan, even when a pure fact suffices for
the subsequent arithmetic proof. -/
theorem use (fit : p.Fits i.body c)
    (next : p.formula.holds s → StmtWP loans i c ps s K n) :
    StmtWP loans i c ps s K n (p.input s) := by
  intro f h k gs F ready room outer
  constructor
  intro m E Q R cont
  refine Alaya.BI.localCut (r := R) Complete.refl ?_
  refine BI.pure_elim (p.formula.holds s) ?_ fun fact => ?_
  · exact Complete.trans Jingle.BI.sep_elim_left
      (Complete.trans Jingle.BI.sep_elim_right (Complete.trans Jingle.BI.sep_elim_left
        (View.facts (View.atSlot (f.fields[·]?)) s p.formula)))
  · exact (Fragment.enter (fun m => (access fit fact ready outer _ _ m).2)
      (next fact f h k gs F ready room outer)).run E Q R cont

end Checkpoint
end Svr.Logic.Spatial
