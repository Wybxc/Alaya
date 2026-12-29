import Svr.Logic.Observation
import Svr.Semantics.Run

/-! A checked call interface relates the input positions of the public
signature to the by-value and borrowed parts of a physical frame. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

variable {ts us : List ScalarType} {ids : List Nat} {s : Values} {n : Nat}

instance {α : Type} [DecidableEq α] (xs ys : List α) (is : List Nat) :
    Decidable (Selects xs is ys) :=
  decidable_of_iff (is.mapM (xs[·]?) = some ys) traverse

theorem fits_iff :
    fits s n ts ↔ ∀ (i : Nat) t, ts[i]? = some t → t.lo ≤ s (n+i) ∧ s (n+i) ≤ t.hi := by
  induction ts generalizing n with
  | nil => simp [fits]
  | cons t ts ih =>
    rw [fits,ih]
    constructor
    · rintro ⟨a,b,later⟩ (_|i) u eq
      · cases eq; exact ⟨a,b⟩
      · simpa only [show n+(i+1)=n+1+i by omega] using later i u eq
    · intro all
      have hd := all 0 t rfl
      exact ⟨hd.1,hd.2, fun i u h => by simpa only [show n+(i+1)=n+1+i by omega] using all (i+1) u h⟩

theorem Selects.fits (sel : Selects ts ids us) (ok : fits s 0 ts) :
    fits (gather s ids) 0 us := by
  refine fits_iff.mpr ?_
  intro j ty ht
  have hj := (List.getElem?_eq_some_iff.mp ht).choose
  rw [sel.1] at hj
  have src := List.getElem?_eq_getElem hj
  have valid := fits_iff.mp ok _ _ ((sel.2 _ _ src).trans ht)
  simpa [get_gather,src] using valid

theorem fits_take (ok : fits s 0 ts) (eq : ts.take n = us) :
    fits (ofFields (s.data.take n)) 0 us := by
  subst us
  refine fits_iff.mpr ?_
  intro j ty ht
  have hj := (List.getElem?_eq_some_iff.mp ht).choose
  simp only [List.length_take] at hj
  have lt : j < n := by omega
  simp [lt] at ht
  simpa [ofFields,Values.get,lt] using fits_iff.mp ok j ty ht

theorem outputs_eq (sg : Signature) : sg.outputs = sg.resultTypes ++ sg.ownedTypes := by
  simp [Signature.outputs,Signature.ownedTypes,Signature.owners,objectTypes,List.flatMap_map]

theorem objects_eq (b : Body) :
    objectTypes b.cfg.objects = b.cfg.signature.valueTypes ++ objectTypes b.cfg.privateObjects := by
  simp [CFG.objects,objectTypes,Signature.valueTypes]

/-- These finite checks are performed on the target layout, independent
of the user-supplied precondition. -/
def WellFormed (b : Body) : Prop :=
  (∀ t ∈ b.cfg.objects, Native t) ∧ (∀ t ∈ b.cfg.signature.owners, Native t) ∧
    Selects b.cfg.signature.inputs b.cfg.signature.tail b.cfg.signature.ownedTypes ∧
    Selects b.cfg.signature.inputs b.cfg.signature.byValue b.cfg.signature.valueTypes ∧
    Representable b.cfg.signature.inputs ∧ Representable b.cfg.signature.outputs

instance (b : Body) : Decidable (WellFormed b) := by
  unfold WellFormed
  infer_instance

def Enough (image : Image) : Prop :=
  Room .empty (objectCost image.body.cfg.signature.owners + image.cost)

instance (image : Image) : Decidable (Enough image) := by unfold Enough Room; infer_instance

theorem cost_eq (image : Image) :
    image.cost = objectCost image.body.cfg.objects + image.body.height * importsCost image.targets := by
  cases image; rw [Image.cost]; rfl

theorem import_bound {image : Image} {targets : List Image} (mem : image ∈ targets) :
    image.cost ≤ importsCost targets := by
  induction targets with
  | nil => contradiction
  | cons target ts ih =>
    rw [importsCost]
    rcases List.mem_cons.mp mem with rfl | m
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih m) (Nat.le_max_right ..)

theorem Room.after {h t : Radium.Heap} {m : Nat}
    (space : Room h (n+m)) (spent : t.high ≤ h.high + n) : Room t m := by
  unfold Room at *
  omega

end Svr.Logic.Memory
