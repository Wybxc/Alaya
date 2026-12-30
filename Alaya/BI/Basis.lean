import Alaya.Language.Basis
import Alaya.BI.Logic

/-! An optional interpretation for Alaya modules about separation logic.
The carrier and its BI operations are parameters of each law. A public
theorem therefore works for the caller's model, including extensions of
the ghost signature. No protocol for spatial evidence is required. -/

namespace Alaya.BI
open Alaya Alaya.Proof Alaya.Language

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

private def specTy : Ty types 2 :=
  let a := Ty.param 0
  let b := Ty.con ⟨decl, by decide⟩ (tabulate _ (fun _ => a))
  let post := Ty.arr (.param 1) a
  b ⇒ᵀ a ⇒ᵀ post ⇒ᵀ (post ⇒ᵀ a) ⇒ᵀ .prop

def library : Library model := ⟨[
  ⟨⟨"BI.entails", "entails", "Alaya.BI.entails", 1,
       biTy ⇒ᵀ propTy ⇒ᵀ propTy ⇒ᵀ .prop⟩, fun η => @entails (η 0)⟩,
  ⟨⟨"BI.sep", "sep", "Alaya.BI.sep", 1, binaryTy⟩, fun η => @sep (η 0)⟩,
  ⟨⟨"BI.wand", "wand", "Alaya.BI.wand", 1, binaryTy⟩, fun η => @wand (η 0)⟩,
  ⟨⟨"BI.either", "either", "Alaya.BI.either", 1, binaryTy⟩, fun η => @either (η 0)⟩,
  ⟨⟨"BI.emp", "emp", "Alaya.BI.emp", 1, biTy ⇒ᵀ propTy⟩, fun η => @emp (η 0)⟩,
  ⟨⟨"BI.pure", "pure", "Alaya.BI.pureFact", 1,
       biTy ⇒ᵀ .prop ⇒ᵀ propTy⟩, fun η => @pureFact (η 0)⟩,
  ⟨⟨"BI.empty", "empty", "Alaya.BI.emptyFact", 1,
       biTy ⇒ᵀ .prop ⇒ᵀ propTy⟩, fun η => @emptyFact (η 0)⟩,
  ⟨⟨"BI.all_of", "all_of", "Alaya.BI.forAll", 2,
       quantifierTy⟩, fun η => @forAll (η 0) (η 1)⟩,
  ⟨⟨"BI.some_of", "some_of", "Alaya.BI.existsOf", 2,
       quantifierTy⟩, fun η => @existsOf (η 0) (η 1)⟩,
  ⟨⟨"BI.satisfies", "satisfies", "Alaya.BI.satisfies", 2, specTy⟩,
      fun η => @satisfies (η 0) (η 1)⟩
] ++ Standard.library.entries.map (Entry.lift compatible)⟩

def rules : List Rule := [
  rule%[library] "BI.refl" refl,
  rule%[library] "BI.of_eq" ofEq,
  rule%[library] "BI.empty_intro" emptyIntro,
  rule%[library] "BI.empty_elim" emptyElim,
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
  rule%[library] "BI.unpack_with" unpackWith,
  rule%[library] "BI.apply_spec" applySpec]

def profile : Basis := { Standard.profile with
  interpretation := "alaya/bi/1"
  inferences := rules.map (fun r => (r.id, r.theoremName))
  env := ⟨types, model, library, ``library, rules ++ Standard.available⟩ }

run_meta Alaya.Language.audit (rules.map (·.theoremName))

end Alaya.BI
