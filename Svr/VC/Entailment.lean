import Svr.VC.Cuts

/-! Introduction rules for the premises at a Rust action. These rules
use no affinity and cannot perform an actual load or store. In particular
a write asks for a continuation that takes the *new* points-to occurrence. -/
namespace Svr.VC.Resource
open Svr.Rust Svr.Semantics Svr.Logic.Spatial Noel
open scoped Noel.Logic

section
variable {A : Type} [b : BI A] {P Q R : A}

theorem guardIntro (φ : Prop) (ok : φ) (next : P ⊢ₙ Q) : P ⊢ₙ require φ Q :=
  Complete.trans BI.emp_sep.mpr (BI.sep_mono (Alaya.BI.emptyIntro b φ ok) next)

theorem byCondition (φ : Prop) [Decidable φ] (yes : φ → P ⊢ₙ Q) (no : ¬φ → P ⊢ₙ R) :
    P ⊢ₙ (if φ then Q else R) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem takeYes (φ : Prop) [Decidable φ] (h : φ) : P ⊢ₙ (if φ then P else Q) := by
  rw [ite_eq_left h]

theorem takeNo (φ : Prop) [Decidable φ] (h : ¬φ) : Q ⊢ₙ (if φ then P else Q) := by
  rw [ite_eq_right h]

theorem casesFrame {S : A} (φ : Prop) [Decidable φ] (X : A)
    (split : P ⊢ₙ (if φ then X else S) ∗ₙ R)
    (yes : φ → X ∗ₙ R ⊢ₙ Q) (no : ¬φ → S ∗ₙ R ⊢ₙ Q) : P ⊢ₙ Q := by
  refine Complete.trans split ?_
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem absurd (h : False) : P ⊢ₙ Q := False.elim h

theorem allocating (cell : Cells A) (ty : ScalarType) (n : Int) (k : Int → A)
    (after : ∀ key, freshAddress key →
      cell (.array ty []) key n ∗ₙ P ⊢ₙ k key) : P ⊢ₙ allocateBuffer cell ty n k := by
  refine BI.forall_intro fun key => BI.wand_intro (Complete.trans BI.sep_symm ?_)
  exact Complete.trans BI.sep_assoc.mp (Alaya.BI.emptyElim b _ _ _ (after key))

theorem copying {S : A} (cell : Cells A) (ty : ScalarType) (src dst n a c : Int) (xs : List Int)
    (count : n = xs.length) (space : n ≤ c)
    (dest : P ⊢ₙ cell (.array ty []) dst c ∗ₙ R)
    (source : R ⊢ₙ cell (.array ty xs) src a ∗ₙ S)
    (after : cell (.array ty xs) dst c ∗ₙ cell (.array ty xs) src a ∗ₙ S ⊢ₙ Q) :
    P ⊢ₙ copyBuffer cell ty src dst n Q := by
  refine Complete.trans ?_ (Alaya.BI.witness b _ (Transfer.mk a c xs))
  refine guardIntro _ ⟨count,space⟩ (Complete.trans dest (BI.sep_mono_right ?_))
  refine Complete.trans source (BI.sep_mono_right (BI.wand_intro ?_))
  exact Complete.trans BI.sep_symm (Complete.trans BI.sep_assoc.mp after)

theorem freeing (cell : Cells A) (ty : ScalarType) (key n : Int) (xs : List Int)
    (split : P ⊢ₙ cell (.array ty xs) key n ∗ₙ R)
    (after : R ⊢ₙ Q) : P ⊢ₙ releaseBuffer cell ty key n Q := by
  refine Complete.trans ?_ (Alaya.BI.witness b _ xs)
  exact Complete.trans split (BI.sep_mono_right after)

theorem creating (cell : Cells A) (ty : ScalarType) (z : Int) (k : Int → A)
    (after : ∀ key, (ScalarType.address false).lo ≤ key ∧ key ≤ (ScalarType.address false).hi →
      blockCells b cell ty key z ∗ₙ P ⊢ₙ k key) : P ⊢ₙ create cell ty z k := by
  refine BI.forall_intro fun key => BI.wand_intro (Complete.trans BI.sep_symm ?_)
  exact Complete.trans BI.sep_assoc.mp (Alaya.BI.emptyElim b _ _ _ (after key))

theorem disposing {S : A} (cell : Cells A) (ty : ScalarType) (key z : Int)
    (ticket : P ⊢ₙ cell (.allocation ty) key 0 ∗ₙ R)
    (bytes : R ⊢ₙ cell (.member 0 ty) key z ∗ₙ S)
    (after : S ⊢ₙ Q) : P ⊢ₙ dispose cell ty key Q := by
  refine Complete.trans ticket (Complete.trans (BI.sep_mono_right
    (Complete.trans bytes (BI.sep_mono_right after))) ?_)
  exact Complete.trans BI.sep_assoc.mpr (Alaya.BI.witness b
    (fun value => blockCells b cell ty key value ∗ₙ Q) z)

theorem reading (cell : Int → A) (ty : ScalarType) (next : Int → A) (v : Int)
    (focus : P ⊢ₙ cell v ∗ₙ R)
    (after : ty.lo ≤ v ∧ v ≤ ty.hi → cell v ∗ₙ R ⊢ₙ next v) :
    P ⊢ₙ read cell ty next := by
  refine Complete.trans focus (Complete.trans ?_ (Alaya.BI.witness b _ v))
  refine BI.sep_mono_right ?_
  exact BI.wand_intro (BI.pure_imp_intro fun valid => Complete.trans BI.sep_symm (after valid))

theorem writing (cell : Int → A) (v z : Int)
    (focus : P ⊢ₙ cell v ∗ₙ R) (after : cell z ∗ₙ R ⊢ₙ Q) :
    P ⊢ₙ write cell z Q := by
  refine Complete.trans focus (Complete.trans ?_ (Alaya.BI.witness b _ v))
  refine BI.sep_mono_right ?_
  exact BI.wand_intro (Complete.trans BI.sep_symm after)

theorem readSingle (cell : Cells A) (key i : Int) (ty : ScalarType) (next : Int → A)
    (use : P ⊢ₙ read (cell (.buffer key ty) i) ty next) :
    P ⊢ₙ rawRead cell key i ty next := by
  refine Complete.trans ?_ (Alaya.BI.witness b _ (none : Option ReadRange))
  exact use

theorem writeSingle (cell : Cells A) (key i : Int) (ty : ScalarType) (z : Int)
    (use : P ⊢ₙ write (cell (.buffer key ty) i) z Q) :
    P ⊢ₙ rawWrite cell key i ty z Q := by
  refine Complete.trans ?_ (Alaya.BI.witness b _ (none : Option WriteRange))
  exact use

theorem atBase (ty : ScalarType) (key i : Int) (xs : List Int) (h : i = xs.length) :
    AtIndex ty key key i xs.length := Or.inl ⟨rfl,h⟩

theorem atOffset (ty : ScalarType) (base key i : Int) (xs : List Int)
    (h : i = 0 ∧ key = base + (xs.length : Int) * ty.layout.size) :
    AtIndex ty base key i xs.length := Or.inr h

theorem lending (cell : Cells A) (ty : ScalarType) (key i : Int) (next : Int → A)
    (cap : Int) (xs : List Int) (inside : i < (xs.length : Int))
    (focus : P ⊢ₙ cell (.array ty xs) key cap ∗ₙ R)
    (after : let addr := key + i * ty.layout.size
             (ScalarType.address false).lo ≤ addr ∧ addr ≤ (ScalarType.address false).hi →
               cell (.array ty xs) key cap ∗ₙ R ⊢ₙ next addr) :
    P ⊢ₙ borrowBuffer cell ty key i next := by
  refine Complete.trans ?_ (Alaya.BI.witness b _ cap)
  refine Complete.trans ?_ (Alaya.BI.witness b _ xs)
  refine guardIntro _ inside (Complete.trans focus (BI.sep_mono_right ?_))
  exact BI.wand_intro (BI.pure_imp_intro fun valid => Complete.trans BI.sep_symm (after valid))

theorem readingRange (cell : Cells A) (base key i : Int) (ty : ScalarType) (next : Int → A)
    (cap : Int) (xs : List Int) (v : Int) (ys : List Int) (keep : Bool)
    (offset : AtIndex ty base key i xs.length)
    (focus : P ⊢ₙ cell (.array ty (xs ++ v :: ys)) base cap ∗ₙ R)
    (after : ty.lo ≤ v ∧ v ≤ ty.hi →
      cell (.array ty (retainedPrefix keep xs v ys)) base cap ∗ₙ R ⊢ₙ next v) :
    P ⊢ₙ rawRead cell key i ty next := by
  refine Complete.trans ?_ (Alaya.BI.witness b _ (some (ReadRange.mk base cap xs v ys keep)))
  refine guardIntro _ offset (Complete.trans focus (BI.sep_mono_right ?_))
  exact BI.wand_intro (BI.pure_imp_intro fun valid => Complete.trans BI.sep_symm (after valid))

theorem writingRange (cell : Cells A) (base key i : Int) (ty : ScalarType) (z cap : Int)
    (xs ys : List Int) (offset : AtIndex ty base key i xs.length) (space : (xs.length : Int) < cap)
    (focus : P ⊢ₙ cell (.array ty (xs ++ ys)) base cap ∗ₙ R)
    (after : cell (.array ty (xs ++ z :: ys.tail)) base cap ∗ₙ R ⊢ₙ Q) :
    P ⊢ₙ rawWrite cell key i ty z Q := by
  refine Complete.trans ?_ (Alaya.BI.witness b _ (some (WriteRange.mk base cap xs ys)))
  refine guardIntro _ (And.intro offset space) (Complete.trans focus (BI.sep_mono_right ?_))
  exact BI.wand_intro (Complete.trans BI.sep_symm after)

theorem appending (cell : Cells A) (key i : Int) (ty : ScalarType) (z cap : Int)
    (xs : List Int) (offset : i = xs.length) (space : i < cap)
    (focus : P ⊢ₙ cell (.array ty xs) key cap ∗ₙ R)
    (after : cell (.array ty (xs ++ [z])) key cap ∗ₙ R ⊢ₙ Q) :
    P ⊢ₙ rawWrite cell key i ty z Q :=
  writingRange cell key key i ty z cap xs [] (Or.inl ⟨rfl,offset⟩) (by omega) (by rw [List.append_nil]; exact focus) after

/-- Rules for a call are checked under the caller's own frame. The
continuation gets the actual observation, including its ABI bounds. -/
theorem preparing (proc : Procedure) (views : Cells A) (input : Values) (k : Values → A)
    (g : proc.Ghost)
    (split : P ⊢ₙ (proc.family g A b).pre views input ∗ₙ R)
    (next : ∀ r, Observed proc.signature r → (proc.family g A b).post views input r ∗ₙ R ⊢ₙ k r) :
    P ⊢ₙ pending b proc views input k g := by
  unfold pending
  refine Alaya.BI.prepare split fun r => ?_
  exact Complete.trans BI.sep_assoc.mp (Alaya.BI.emptyElim b _ _ _ (next r))

theorem calling (proc : Procedure) (views : Cells A) (input : Values) (k : Values → A)
    (g : proc.Ghost)
    (split : P ⊢ₙ (proc.family g A b).pre views input ∗ₙ R)
    (next : ∀ r, Observed proc.signature r → (proc.family g A b).post views input r ∗ₙ R ⊢ₙ k r) :
    P ⊢ₙ invoke b proc views input k := by
  exact Complete.trans (preparing proc views input k g split next)
    (Alaya.BI.witness b (pending b proc views input k) g)

theorem unpackFrame {X : Type} (f : X → A)
    (split : P ⊢ₙ Alaya.BI.existsOf b f ∗ₙ R)
    (after : ∀ x, f x ∗ₙ R ⊢ₙ Q) : P ⊢ₙ Q :=
  Complete.trans split (Complete.trans BI.sep_exists_right.mp (BI.exists_elim after))

theorem both {X Y : Type} (F : X × Y → A)
    (proof : P ⊢ₙ Alaya.BI.existsOf b fun x => Alaya.BI.existsOf b fun y => F (x,y)) :
    P ⊢ₙ Alaya.BI.existsOf b F :=
  Complete.trans proof (BI.exists_elim fun x => BI.exists_elim fun y => BI.exists_intro (x,y))

theorem unit (F : Unit → A) (proof : P ⊢ₙ F ()) :
    P ⊢ₙ Alaya.BI.existsOf b F := Complete.trans proof (BI.exists_intro ())

end
run_meta Alaya.Language.audit [``creating, ``disposing, ``reading, ``writing, ``calling, ``unpackFrame, ``both,
  ``byCondition, ``takeYes, ``takeNo, ``casesFrame]
end Svr.VC.Resource
