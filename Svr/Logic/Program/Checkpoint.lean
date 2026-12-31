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
  {ps : LifetimeLogic.Permissions} {K : Values → Prop} {n : Nat} {scope : Scope}

theorem access (fit : p.Fits b c) (ok : p.formula.holds s)
    (ready : Holds b f h c s) (outer : External F f.fields) (cfg : Config) (gs : Accounts) (m : Model) :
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
    (next : StmtWP loans i c ps s K n (p.input s) scope) :
    StmtWP loans i c ps s K n privateFrame scope := by
  intro f h k gs F ready room outer
  exact Fragment.enter (fun m => (access fit ok ready outer.free _ _ m).1)
    (next f h k gs F ready room outer)

/-- An application of an Alaya lemma must be valid for the actual
assertions, uniformly in the interpretation of each address. -/
def Entails (before after : SpatialFormula) : Prop :=
  ∀ (A : Type) (b : Noel.BI A) (cell : Nat → Int → A) (s : Values),
    Alaya.BI.entails b (@View.denote A b cell s before) (@View.denote A b cell s after)

theorem Entails.refl (q : SpatialFormula) : Entails q q :=
  fun _ b _ _ => Alaya.BI.refl b _

private theorem localFacts {A : Type} [BI A] [Jingle.BIAffine A] {G U R : A}
    (cell : Nat → Int → A) (s : Values) (p : SpatialFormula) :
    (G ∗ₙ View.denote cell s p ∗ₙ U) ∗ₙ R ⊢ₙ Connectives.pure (p.holds s) :=
  Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_right (Complete.trans Jingle.BI.sep_elim_left
      (View.facts cell s p)))

/-- The submitted entailment changes the assertion available to the
continuation. Its footprint has to be restored even for an affine BI. -/
theorem localRule {A : Type} [b : BI A] [Jingle.BIAffine A] {G U R goal : A}
    (cell : Nat → Int → A) (s : Values) {src dst : SpatialFormula}
    (left : src.balanced = true) (right : dst.balanced = true) (same : src.keys.Perm dst.keys)
    (proof : Entails src dst)
    (next : src.holds s → dst.holds s → (G ∗ₙ View.denote cell s src ∗ₙ U) ∗ₙ R ⊢ₙ goal) :
    (G ∗ₙ View.denote cell s src ∗ₙ U) ∗ₙ R ⊢ₙ goal := by
  refine BI.pure_elim _ (localFacts cell s src) fun entry => ?_
  refine Alaya.BI.localCut (r := R) (BI.sep_mono_left (BI.sep_mono_right
    (BI.sep_mono_left (proof A b cell s)))) ?_
  refine BI.pure_elim _ (localFacts cell s dst) fun fact => ?_
  rw [View.realize _ _ right fact, ← View.perm _ _ same, ← View.realize _ _ left entry]
  exact next entry fact

theorem applyRule {dst : SpatialFormula} (fit : p.Fits i.body c)
    (balanced : dst.balanced = true) (same : p.formula.keys.Perm dst.keys)
    (proof : Entails p.formula dst)
    (next : dst.holds s → StmtWP loans i c ps s K n privateFrame scope) :
    StmtWP loans i c ps s K n (p.input s) scope := by
  intro f h k gs F ready room outer
  constructor
  intro m E Q R stage ok cont
  refine localRule (View.atSlot (f.fields[·]?)) s fit.1 balanced same proof fun entry fact => ?_
  exact (Fragment.enter (fun m => (access fit entry ready outer.free _ _ m).2)
    (next fact f h k gs F ready room outer)).run E Q R stage ok cont

/-- Automatic assertions and explicit lemma applications share the cut. -/
theorem use (fit : p.Fits i.body c)
    (next : p.formula.holds s → StmtWP loans i c ps s K n privateFrame scope) :
    StmtWP loans i c ps s K n (p.input s) scope :=
  p.applyRule fit fit.1 (.refl _) (.refl _) next

end Checkpoint
end Svr.Logic.Spatial
