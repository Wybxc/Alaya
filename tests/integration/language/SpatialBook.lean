import Alaya.Language.Linking.Archive
import Alaya.BI.Basis
import Svr.Logic.MutRef.Field
import Svr.Logic.Program.Access
import Svr.DependencyAudit
import Noel.Carol.Tactics

/-! Check independent BI statements against the elaborated Rust book, then
instantiate them at a concrete SVR borrow across a physical store. -/
namespace SpatialBook
open Alaya.Language Noel
open scoped Noel.Logic
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

run_meta do
  let profile := Alaya.BI.profile
  let .ok refl := lookupRule profile.env "BI.refl" | throwError "missing BI.refl"
  let goal : Law := {id := "my_refl", params := refl.params, args := [], ensures := refl.statement}
  let .ok _ := Input.check {basis := profile} goal | throwError "cannot state reflexivity"
  -- Neither an imported alias nor a replacement under the same public
  -- name inherits the logical status assigned to the built-in rule.
  for rule in [{refl with id := "other::refl"}, {refl with theoremName := `Other.refl}] do
    let stripped := profile.env.rules.filter (·.id != "BI.refl")
    let bad := {profile with env := {profile.env with rules := rule :: stripped}}
    let .error reason := Input.check {basis := bad} goal | throwError "goal alias accepted"
    unless reason == s!"link: direct goal alias {rule.id}" do throwError "{reason}"

run_meta do
  let provider : Archive.Request :=
    ⟨include_str "provider.json", `SpatialBook.Checked, "resources", "provider"⟩
  let client : Archive.Request :=
    ⟨include_str "valid.json", `SpatialBook.User, "client", "client"⟩
  let altered := {client with text := include_str "altered.json"}
  let saved ← Lean.saveState
  let message ← try
    discard <| Archive.linkMany Alaya.BI.profile [provider,altered]
    pure ""
  catch ex => ex.toMessageData.toString
  saved.restore
  unless message.contains "wrong premise" do
    throwError "a different proof with the same public interface must be rechecked: {message}"
  discard <| Archive.linkMany Alaya.BI.profile [provider,client]
  Svr.DependencyAudit.check [`SpatialBook.User.move_one] [`SpatialBook.Checked.map_frame] []

section
variable {A : Type} [b : Noel.BI A] (p q r s : A)

theorem mapFrame (step : p ⊢ₙ q) : p ∗ₙ r ⊢ₙ q ∗ₙ r :=
  Checked.map_frame A b p q r step

theorem forward (step : p ⊢ₙ q) : s ∗ₙ r ∗ₙ p ⊢ₙ s ∗ₙ q ∗ₙ r :=
  Checked.forward A b p q r s step

theorem close : p ∗ₙ r ∗ₙ (p -∗ₙ q) ⊢ₙ q ∗ₙ r :=
  Checked.close A b p q r

theorem postpone : p ⊢ₙ q -∗ₙ q ∗ₙ p :=
  Checked.postpone A b p q

theorem branch (l : p ⊢ₙ q) (h : r ⊢ₙ q) : s ∗ₙ (p ∨ₙ r) ⊢ₙ q ∗ₙ s :=
  Checked.branch A b p q r s l h

theorem keepFact (φ : Prop) (h : φ) : p ⊢ₙ p ∗ₙ Connectives.pure φ :=
  Checked.keep_fact A b p φ h

theorem useFact (φ : Prop) (step : φ → p ⊢ₙ q) :
    p ∗ₙ Connectives.pure φ ⊢ₙ q ∗ₙ Connectives.pure φ :=
  Checked.use_fact A b p q φ step

open LifetimeLogic.Borrow

variable {V : Type} (ticket child : A) (P Q U : V → A) (v : V)

theorem prepare (next : V → A) (before : p ⊢ₙ q ∗ₙ r)
    (after : ∀ x, P x ∗ₙ r ⊢ₙ next x) :
    p ⊢ₙ Alaya.BI.obligations b q P next :=
  Checked.prepare V A b p q r P next before after

theorem applyRule (op : (V → A) → A) (next : V → A)
    (spec : Alaya.BI.satisfies b q P op) (before : p ⊢ₙ q ∗ₙ r)
    (after : ∀ x, P x ∗ₙ r ⊢ₙ next x) : p ⊢ₙ op next :=
  Alaya.BI.discharge spec (prepare p q r P next before after)

theorem finish : ticket ∗ₙ during ticket P Q v ⊢ₙ Q v :=
  Checked.finish V A b ticket P Q v

theorem release : during Connectives.emp P Q v ⊢ₙ Q v :=
  Checked.release V A b P Q v

theorem reborrow (focus : P v ⊢ₙ during child U P v) :
    during ticket P Q v ⊢ₙ during child U (during ticket P Q) v :=
  Checked.reborrow V A b ticket child Q P U v focus

theorem distribute : r ∗ₙ someOf P ⊢ₙ someOf (fun v => P v ∗ₙ r) :=
  Checked.distribute V A b P r

end

open Svr.Logic.Spatial Svr.Logic.Memory Svr.Semantics

theorem lendField [Model] {xs : Fields} {vs : List Int} {i : Nat} {x : Field} {v : Int}
    (atField : xs[i]? = some x) (read : vs[i]? = some v) (r : SpatialProp) :
    fields resources xs vs ∗ₙ r ⊢ₙ
      LifetimeLogic.Borrow.during Connectives.emp (field resources x)
        (fun z => fields resources xs (vs.set i z)) v ∗ₙ r :=
  mapFrame _ _ _ (lend atField read)

open Svr.Semantics.Boundary Noel.Carol Jingle.BI Jingle.Std

theorem writeBack [Model] {xs : Fields} {vs : List Int} {i : Nat} {x : Field} {v : Int}
    (atField : xs[i]? = some x) (initial : vs[i]? = some v)
    (w : Int) (fits : x.type.lo ≤ w ∧ w ≤ x.type.hi) (n : Nat) (E : CoPset) :
    fields resources xs vs ∗ₙ space n ⊢ₙ twp world E (.write x w)
        (fun _ => fields resources xs (vs.set i w) ∗ₙ space n) := by
  refine Complete.trans (lendField atField initial _) ?_
  simp only [LifetimeLogic.Borrow.during]
  iintro ⟨⟨Hfield, Hrestore⟩, Hspace⟩
  wp_apply (Svr.Logic.Spatial.write (x := x) (v := v) (n := n) (E := E) w fits)
    using [Hspace Hfield] as r ⟨%_, Hspace, Hfield⟩
  iframe Hspace
  iapply (release (field resources x) (fun z => fields resources xs (vs.set i z)) w)
  isimp only [LifetimeLogic.Borrow.during]
  iframe

run_meta do
  Svr.DependencyAudit.check [``writeBack]
    [``Checked.release, ``Checked.finish, ``Checked.map_frame, ``lend, ``Svr.Logic.Spatial.write]
    [``LifetimeLogic.Borrow.finish, ``LifetimeLogic.Borrow.release]
  Svr.DependencyAudit.check [``reborrow] [``Checked.reborrow, ``Alaya.BI.arbitrary]
    [``LifetimeLogic.Borrow.reborrow]

run_meta Alaya.Language.audit [``prepare, ``applyRule, ``mapFrame, ``forward, ``close, ``postpone, ``branch, ``keepFact, ``useFact,
  ``finish, ``release, ``reborrow, ``distribute, ``writeBack, ``lendField, ``Checked.map_frame.accounted, ``Checked.copy_with]

end SpatialBook
