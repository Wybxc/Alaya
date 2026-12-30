import Noel.Core.BI.Base

/-! The laws below use Noel BI directly. Each law is parametric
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
def emptyFact (b : Noel.BI A) (φ : Prop) :=
  @Jingle.Connectives.and A b.toConnectives (pureFact b φ) (emp b)
def either (b : Noel.BI A) (p q : A) := @Jingle.Connectives.or A b.toConnectives p q

variable (b : Noel.BI A)

theorem refl (p : A) : entails b p p := by
  letI := b
  exact Noel.Complete.refl

theorem ofEq (p q : A) (h : p = q) : entails b p q := by
  subst q
  exact refl b p

theorem trans (p q r : A) : entails b p q → entails b q r → entails b p r := by
  letI := b
  exact Noel.Complete.trans

theorem mono (p q r s : A) : entails b p q → entails b r s →
    entails b (sep b p r) (sep b q s) := by
  letI := b
  exact Noel.BI.sep_mono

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

theorem emptyIntro (φ : Prop) : φ → entails b (emp b) (emptyFact b φ) := by
  letI := b
  exact fun h => Noel.BI.and_intro (Noel.BI.pure_intro h) Noel.Complete.refl

/-- The additive conjunction with emp is essential. Only a selected
empty assertion can be exchanged for an unrestricted mathematical fact. -/
theorem emptyElim (φ : Prop) (r q : A) :
    (φ → entails b r q) → entails b (sep b (emptyFact b φ) r) q := by
  letI := b
  intro k
  refine Noel.BI.pure_elim φ (Noel.Complete.trans (Noel.BI.sep_mono_left Noel.BI.and_elim_l)
    (Jingle.BI.sep_elim_left (P := Noel.Connectives.pure φ))) fun h => ?_
  exact Noel.Complete.trans (Noel.BI.sep_mono_left Noel.BI.and_elim_r)
    (Noel.Complete.trans Noel.BI.emp_sep.mp (k h))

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

/-- Keep the result-dependent continuation as a single spatial occurrence.
    A successful split grants it once, even if several results are possible. -/
def saved {A X : Type} (b : Noel.BI A) (post k : X → A) :=
  forAll b fun x => wand b (post x) (k x)

def obligations {A X : Type} (b : Noel.BI A) (pre : A) (post k : X → A) :=
  sep b pre (saved b post k)

section
variable {A X : Type} [b : Noel.BI A] {g p r : A} {q k : X → A}

/-- The same cut is used for local assertions, morphisms and program boundaries.
The premises mention no instruction. The host supplies its own execution rule. -/
theorem prepare (split : entails b g (sep b p r))
    (next : ∀ x, entails b (sep b (q x) r) (k x)) :
    entails b g (obligations b p q k) :=
  trans b _ _ _ split (mono b _ _ _ _ (refl b p) (arbitrary b _ _ fun x =>
    curryWand b _ _ _ (trans b _ _ _ (swap b _ _) (next x))))

theorem resume (q k : X → A) (x : X) :
    entails b (sep b (q x) (saved b q k)) (k x) :=
  trans b _ _ _ (swap b _ _) (trans b _ _ _
    (mono b _ _ _ _ (specialize b _ x) (refl b _)) (useWand b _ _))

theorem obligations_iff :
    entails b g (obligations b p q k) ↔
      ∃ r, entails b g (sep b p r) ∧ ∀ x, entails b (sep b (q x) r) (k x) :=
  ⟨fun h => ⟨_,h,resume q k⟩,fun ⟨_,h,f⟩ => prepare h f⟩

theorem discharge {op : (X → A) → A}
    (rule : satisfies b p q op) (proof : entails b g (obligations b p q k)) :
    entails b g (op k) :=
  trans b _ _ _ proof (applySpec b p q op (saved b q k) k rule (resume q k))

/-- A spatial cut at a fixed point. The instruction and the world are unchanged. -/
theorem localCut {goal : A} (split : entails b g (sep b p r))
    (next : entails b (sep b p r) goal) : entails b g goal :=
  trans b _ _ _ (prepare (q := fun _ : Unit => p) (k := fun _ => goal) split (fun _ => next))
    (resume (fun _ : Unit => p) (fun _ => goal) ())

end

end Alaya.BI
