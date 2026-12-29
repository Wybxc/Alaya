import Laws.Stlc.Rules
import Alaya.Language.Basis

/-! An external signature, interpretation and registered eliminators.
Only syntax, reductions, typing rules, renaming infrastructure and inversion
are imported. Neither substitution typing nor preservation is available. -/
namespace Laws.Stlc.Registry
open Alaya Alaya.Proof Alaya.Language

def tpD : TypeDecl := ⟨"Tp", 0, "Laws.Stlc.Tp"⟩
def tmD : TypeDecl := ⟨"Tm", 0, "Laws.Stlc.Tm"⟩

abbrev baseTypes := Integers.types
abbrev baseModel := Integers.model
def tpTypes := tpD :: baseTypes
def types := tmD :: tpTypes
def withTp : TypeInterp tpTypes := baseModel.extend tpD (fun _ => Tp)
def model : TypeInterp types := withTp.extend tmD (fun _ => Tm)

theorem compat₁ : TypeCompatible (S := baseTypes) (T := tpTypes)
    (List.subset_cons_of_subset _ (List.Subset.refl _)) baseModel withTp :=
  TypeInterp.extend_compatible _ _ (by decide)
theorem compat₂ : TypeCompatible (S := tpTypes) (T := types)
    (List.subset_cons_of_subset _ (List.Subset.refl _)) withTp model :=
  TypeInterp.extend_compatible _ _ (by decide)

def tm {n : Nat} : Ty types n := .con ⟨tmD, by simp [types]⟩ Fin.elim0
def tp {n : Nat} : Ty types n := .con ⟨tpD, by simp [types, tpTypes]⟩ Fin.elim0
def nat {n : Nat} : Ty types n :=
  .con ⟨Arithmetic.natD, by decide⟩ Fin.elim0
def ctx {n : Nat} : Ty types n :=
  .con ⟨Lists.listD, by decide⟩ (tabulate _ (fun _ => tp))
def fn {n : Nat} : Ty types n := nat ⇒ᵀ tm

def bindings : List (Entry model) := [
  ⟨⟨"Tp.base", "base", "Laws.Stlc.Tp.base", 0, tp⟩, fun _ => Tp.base⟩,
  ⟨⟨"Tp.arr", "arr", "Laws.Stlc.Tp.arr", 0, tp ⇒ᵀ tp ⇒ᵀ tp⟩, fun _ => Tp.arr⟩,
  ⟨⟨"Tm.var", "var", "Laws.Stlc.Tm.var", 0, nat ⇒ᵀ tm⟩, fun _ => Tm.var⟩,
  ⟨⟨"Tm.abs", "abs", "Laws.Stlc.Tm.abs", 0, tp ⇒ᵀ tm ⇒ᵀ tm⟩, fun _ => Tm.abs⟩,
  ⟨⟨"Tm.app", "app", "Laws.Stlc.Tm.app", 0, tm ⇒ᵀ tm ⇒ᵀ tm⟩, fun _ => Tm.app⟩,
  ⟨⟨"Tm.up", "up", "Laws.Stlc.up", 0, fn ⇒ᵀ fn⟩, fun _ => up⟩,
  ⟨⟨"Tm.sub", "sub", "Laws.Stlc.sub", 0, fn ⇒ᵀ tm ⇒ᵀ tm⟩, fun _ => sub⟩,
  ⟨⟨"Tm.single", "single", "Laws.Stlc.single", 0, tm ⇒ᵀ fn⟩, fun _ => single⟩,
  ⟨⟨"Typing.lookup", "lookup", "Laws.Stlc.lookup", 0, ctx ⇒ᵀ nat ⇒ᵀ tp ⇒ᵀ .prop⟩,
    fun _ => lookup⟩,
  ⟨⟨"Typing.typed", "typed", "Laws.Stlc.Typed", 0, ctx ⇒ᵀ tm ⇒ᵀ tp ⇒ᵀ .prop⟩,
    fun _ => Typed⟩,
  ⟨⟨"Typing.env", "env", "Laws.Stlc.Env", 0, ctx ⇒ᵀ ctx ⇒ᵀ fn ⇒ᵀ .prop⟩,
    fun _ => Stlc.Env⟩,
  ⟨⟨"Step.step", "step", "Laws.Stlc.Step", 0, tm ⇒ᵀ tm ⇒ᵀ .prop⟩, fun _ => Step⟩
]

def library : Library model :=
  ⟨bindings ++ Standard.library.entries.map (fun e => (e.lift compat₁).lift compat₂)⟩

def rules : List Rule := [
  rule%[library] "Tm.induction" Stlc.induction,
  rule%[library] "Tm.sub_var" subVar,
  rule%[library] "Tm.sub_abs" subAbs,
  rule%[library] "Tm.sub_app" subApp,
  rule%[library] "Typing.var_inv" varInv,
  rule%[library] "Typing.abs_inv" absInv,
  rule%[library] "Typing.app_inv" appInv,
  rule%[library] "Typing.arrow_inv" arrowInv,
  rule%[library] "Typing.cast_term" castTm,
  rule%[library] "Typing.cast_type" castTp,
  rule%[library] "Typing.image" image,
  rule%[library] "Typing.abstract_term" makeAbs,
  rule%[library] "Typing.apply_term" makeApp,
  rule%[library] "Typing.lift" liftEnv,
  rule%[library] "Typing.singleton" singletonEnv,
  rule%[library] "Step.no_var" noVar,
  rule%[library] "False.elim" absurdCase,
  rule%[library] "Step.body" bodyStep,
  rule%[library] "Step.application" appCases
]

def profile : Basis := {
  Standard.profile with
  interpretation := "svr/stlc/1"
  env := ⟨types, model, library, ``library, rules ++ Standard.profile.env.rules⟩
  families := ⟨"Tm", "Tm.induction", [
    ⟨"Var", "Tm.var", 1, []⟩, ⟨"Abs", "Tm.abs", 2, [1]⟩, ⟨"App", "Tm.app", 2, [0,1]⟩]⟩ ::
      Standard.profile.families
  covers := ⟨"Step.application", 1, [("Beta", 2), ("Function", 1), ("Argument", 1)]⟩ ::
      Standard.profile.covers
  defaults := ["Tm.sub_var", "Tm.sub_abs", "Tm.sub_app"] }

end Laws.Stlc.Registry
