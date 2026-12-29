import Alaya.Calculus
import Noel.Core.BI.Base

/-! BI as an instance of the contextual calculus. A law is parametric
in the carrier and operations, with no program or memory model fixed. -/
namespace Alaya.BI
section
variable {A : Type}

/-- The BI is an ordinary logical value in an Alaya signature. -/
def entails (b : Noel.BI A) (p q : A) := @Jingle.OrderOps.entails A b.toOrderOps p q
def sep (b : Noel.BI A) (p q : A) := @Jingle.Connectives.sep A b.toConnectives p q
def wand (b : Noel.BI A) (p q : A) := @Jingle.Connectives.wand A b.toConnectives p q
def emp (b : Noel.BI A) := @Jingle.Connectives.emp A b.toConnectives
def pureFact (b : Noel.BI A) (φ : Prop) := @Jingle.Connectives.pure A b.toConnectives φ
def either (b : Noel.BI A) (p q : A) := @Jingle.Connectives.or A b.toConnectives p q

def calculus (b : Noel.BI A) : Calculus A := by
  letI := b
  exact {
    derives := entails b
    unit := emp b
    join := sep b
    hyp := fun _ => Noel.Complete.refl
    cut := Noel.Complete.trans
    pair := Noel.BI.sep_mono }

variable (b : Noel.BI A)

theorem refl (p : A) : entails b p p := (calculus b).hyp p

theorem trans (p q r : A) : entails b p q → entails b q r → entails b p r :=
  (calculus b).cut

theorem mono (p q r s : A) : entails b p q → entails b r s →
    entails b (sep b p r) (sep b q s) := by
  intro left right
  let c := calculus b
  exact c.bind (x := p) (y := r) (p := q) (c.hyp _) left (c.pair (c.hyp q) right)

theorem swap (p q : A) : entails b (sep b p q) (sep b q p) := by
  letI := b
  exact Noel.BI.sep_symm

theorem assoc (p q r : A) : entails b (sep b (sep b p q) r) (sep b p (sep b q r)) := by
  letI := b
  exact Noel.BI.sep_assoc.mp

theorem unassoc (p q r : A) : entails b (sep b p (sep b q r)) (sep b (sep b p q) r) := by
  letI := b
  exact Noel.BI.sep_assoc.mpr

theorem exchange (p q r : A) : entails b (sep b p (sep b q r)) (sep b q (sep b p r)) := by
  letI := b
  exact Noel.BI.sep_left_comm.mp

theorem addUnit (p : A) : entails b p (sep b (emp b) p) := by
  letI := b
  exact Noel.BI.emp_sep.mpr

theorem removeUnit (p : A) : entails b (sep b (emp b) p) p := by
  letI := b
  exact Noel.BI.emp_sep.mp

theorem curryWand (p q r : A) : entails b (sep b p q) r → entails b p (wand b q r) := by
  letI := b
  exact Noel.BI.wand_intro

theorem useWand (p q : A) : entails b (sep b (wand b p q) p) q := by
  letI := b
  exact Noel.BI.wand_elim_left

theorem embed (φ : Prop) : φ → entails b (emp b) (pureFact b φ) := by
  letI := b
  exact Noel.BI.pure_intro

/-- A pure assertion can justify a reusable mathematical premise. Keep
the assertion as well. General BI does not assume affine weakening. -/
theorem learn (φ : Prop) (p q : A) :
    (φ → entails b (sep b (pureFact b φ) p) q) → entails b (sep b (pureFact b φ) p) q := by
  letI := b
  exact Noel.BI.pure_elim φ (Jingle.BI.sep_elim_left (P := Noel.Connectives.pure φ))

theorem casesOf (p q r : A) :
    entails b p r → entails b q r → entails b (either b p q) r := by
  letI := b
  exact Noel.BI.or_elim

theorem distribute (p q r : A) :
    entails b (sep b (either b p q) r) (either b (sep b p r) (sep b q r)) := by
  letI := b
  exact Noel.BI.sep_or_right.mp

end

section
variable {A X : Type}

def forAll (b : Noel.BI A) (f : X → A) :=
  @Noel.all A b.toOrderOps b.toQuantifiers X f

def existsOf (b : Noel.BI A) (f : X → A) :=
  @Noel.someOf A b.toOrderOps b.toQuantifiers X f

variable (b : Noel.BI A)

/-- The witness lives in the mathematical context. The quantified
assertion it instantiates is still a single spatial occurrence. -/
theorem specialize (f : X → A) (x : X) : entails b (forAll b f) (f x) := by
  letI := b
  exact Noel.BI.forall_elim x

theorem arbitrary (p : A) (f : X → A) :
    (∀ x, entails b p (f x)) → entails b p (forAll b f) := by
  letI := b
  exact Noel.BI.forall_intro

theorem witness (f : X → A) (x : X) : entails b (f x) (existsOf b f) := by
  letI := b
  exact Noel.BI.exists_intro x

theorem unpack (f : X → A) (q : A) :
    (∀ x, entails b (f x) q) → entails b (existsOf b f) q := by
  letI := b
  exact Noel.BI.exists_elim

theorem unpackWith (f : X → A) (r q : A) :
    (∀ x, entails b (sep b (f x) r) q) → entails b (sep b (existsOf b f) r) q := by
  letI := b
  exact fun h => Noel.Complete.trans Noel.BI.sep_exists_right.mp (Noel.BI.exists_elim h)

end

/-- A program rule quantifies over the result and the client's continuation.
Only an implementation of the operation can justify this premise. -/
def satisfies {A X : Type} (b : Noel.BI A) (pre : A) (post : X → A)
    (op : (X → A) → A) : Prop :=
  ∀ (r : A) (k : X → A),
    (∀ x, entails b (sep b (post x) r) (k x)) → entails b (sep b pre r) (op k)

theorem applySpec {A X : Type} (b : Noel.BI A) (pre : A) (post : X → A)
    (op : (X → A) → A) (r : A) (k : X → A) :
    satisfies b pre post op →
    (∀ x, entails b (sep b (post x) r) (k x)) → entails b (sep b pre r) (op k) :=
  fun spec => spec r k

/-- Package just the proof obligations of an open call. This interpretation
neither runs the operation nor constructs a postcondition from its input. -/
def obligations {A X : Type} (b : Noel.BI A) (pre : A) (post k : X → A) :=
  sep b pre (forAll b fun x => wand b (post x) (k x))

theorem package {A X : Type} (b : Noel.BI A) (pre : A) (post : X → A) :
    satisfies b pre post (obligations b pre post) := by
  letI := b
  intro r k next
  exact Noel.BI.sep_mono_right (Noel.BI.forall_intro fun x => Noel.BI.wand_intro
    (Noel.Complete.trans Noel.BI.sep_symm (next x)))

end Alaya.BI
