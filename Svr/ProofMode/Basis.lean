import Alaya.Language.Basis
import Noel.Core.BI.Base

/-! An optional interpretation for Alaya modules about separation logic.
The carrier and its BI operations are parameters of each law. A public
theorem therefore works for the caller's model, including extensions of
the ghost signature. No protocol for spatial evidence is required. -/

namespace Svr.ProofMode
open Alaya Alaya.Proof Alaya.Language

section
variable {A : Type}

/-- The BI is an ordinary logical value in an Alaya signature. -/
def entails (b : Noel.BI A) (p q : A) := @Jingle.OrderOps.entails A b.toOrderOps p q
def sep (b : Noel.BI A) (p q : A) := @Jingle.Connectives.sep A b.toConnectives p q
def wand (b : Noel.BI A) (p q : A) := @Jingle.Connectives.wand A b.toConnectives p q
def emp (b : Noel.BI A) := @Jingle.Connectives.emp A b.toConnectives
def pureFact (b : Noel.BI A) (φ : Prop) := @Jingle.Connectives.pure A b.toConnectives φ
def either (b : Noel.BI A) (p q : A) := @Jingle.Connectives.or A b.toConnectives p q

variable (b : Noel.BI A)

theorem refl (p : A) : entails b p p := by
  letI := b
  exact Noel.Complete.refl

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

def decl : TypeDecl := ⟨"BI", 1, "Noel.BI"⟩
def types := decl :: Integers.types
def model := Integers.model.extend decl (fun η => Noel.BI (η ⟨0, by decide⟩))
theorem compatible : TypeCompatible (S := Integers.types) (T := types)
    (List.subset_cons_of_subset _ (List.Subset.refl _)) Integers.model model :=
  TypeInterp.extend_compatible _ _ (by decide)

private def propTy : Ty types 1 := .param 0
private def biTy : Ty types 1 := .con ⟨decl, by decide⟩ (tabulate _ (fun _ => propTy))
private def binaryTy := biTy ⇒ᵀ propTy ⇒ᵀ propTy ⇒ᵀ propTy
private def quantifierTy : Ty types 2 :=
  let a := Ty.param 0
  let b := Ty.con ⟨decl, by decide⟩ (tabulate _ (fun _ => a))
  b ⇒ᵀ (.param 1 ⇒ᵀ a) ⇒ᵀ a

def library : Library model := ⟨[
  ⟨⟨"BI.entails", "entails", "Svr.ProofMode.entails", 1,
       biTy ⇒ᵀ propTy ⇒ᵀ propTy ⇒ᵀ .prop⟩, fun η => @entails (η 0)⟩,
  ⟨⟨"BI.sep", "sep", "Svr.ProofMode.sep", 1, binaryTy⟩, fun η => @sep (η 0)⟩,
  ⟨⟨"BI.wand", "wand", "Svr.ProofMode.wand", 1, binaryTy⟩, fun η => @wand (η 0)⟩,
  ⟨⟨"BI.either", "either", "Svr.ProofMode.either", 1, binaryTy⟩, fun η => @either (η 0)⟩,
  ⟨⟨"BI.emp", "emp", "Svr.ProofMode.emp", 1, biTy ⇒ᵀ propTy⟩, fun η => @emp (η 0)⟩,
  ⟨⟨"BI.pure", "pure", "Svr.ProofMode.pureFact", 1,
       biTy ⇒ᵀ .prop ⇒ᵀ propTy⟩, fun η => @pureFact (η 0)⟩,
  ⟨⟨"BI.all_of", "all_of", "Svr.ProofMode.forAll", 2,
       quantifierTy⟩, fun η => @forAll (η 0) (η 1)⟩,
  ⟨⟨"BI.some_of", "some_of", "Svr.ProofMode.existsOf", 2,
       quantifierTy⟩, fun η => @existsOf (η 0) (η 1)⟩
] ++ Standard.library.entries.map (Entry.lift compatible)⟩

def rules : List Rule := [
  rule%[library] "BI.refl" refl,
  rule%[library] "BI.trans" trans,
  rule%[library] "BI.mono" mono,
  rule%[library] "BI.swap" swap,
  rule%[library] "BI.assoc" assoc,
  rule%[library] "BI.unassoc" unassoc,
  rule%[library] "BI.exchange" exchange,
  rule%[library] "BI.add_unit" addUnit,
  rule%[library] "BI.remove_unit" removeUnit,
  rule%[library] "BI.wand_intro" curryWand,
  rule%[library] "BI.wand_elim" useWand,
  rule%[library] "BI.pure_intro" embed,
  rule%[library] "BI.learn" learn,
  rule%[library] "BI.cases" casesOf,
  rule%[library] "BI.distribute" distribute,
  rule%[library] "BI.specialize" specialize,
  rule%[library] "BI.arbitrary" arbitrary,
  rule%[library] "BI.witness" witness,
  rule%[library] "BI.unpack" unpack,
  rule%[library] "BI.unpack_with" unpackWith]

def profile : Basis := { Standard.profile with
  interpretation := "alaya/bi/1"
  inferences := rules.map (fun r => (r.id, r.theoremName))
  env := ⟨types, model, library, ``library, rules ++ Standard.available⟩ }

run_meta Alaya.Language.audit (rules.map (·.theoremName))

end Svr.ProofMode
