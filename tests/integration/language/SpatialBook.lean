import Alaya.Language.Checking.Module
import Svr.ProofMode.Basis
import Svr.Logic.MutRef.Field
import Svr.Logic.Program.World

/-! Check independent BI statements against the elaborated Rust book, then
instantiate one at a concrete SVR borrow. -/
namespace SpatialBook
open Alaya.Language Noel
open scoped Noel.Logic
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

run_meta do
  let _ ← explicitBook {basis := Svr.ProofMode.profile}
    (include_str "spatial.json") `SpatialBook.Checked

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

end

open Svr.Logic.Spatial Svr.Logic.Memory Svr.Semantics

theorem lendField [Model] {xs : Fields} {vs : List Int} {i : Nat} {x : Field} {v : Int}
    (atField : xs[i]? = some x) (read : vs[i]? = some v) (r : SpatialProp) :
    fields resources xs vs ∗ₙ r ⊢ₙ
      LifetimeLogic.Borrow.during Connectives.emp (field resources x)
        (fun z => fields resources xs (vs.set i z)) v ∗ₙ r :=
  mapFrame _ _ _ (lend atField read)

run_meta Alaya.Language.audit [``mapFrame, ``forward, ``close, ``postpone, ``branch, ``keepFact,
  ``lendField, ``Checked.map_frame.accounted, ``Checked.copy_with]

end SpatialBook
