import Alaya
import Alaya.Examples.Definitions
import AlayaTest.Support
import Lean.Util.CollectAxioms

namespace AlayaTest.Spec
open Alaya

def identitySpec : SpecFn where
  id := "id"
  typeParams := 1
  args := [.param 0]
  result := .param 0
  body := .var 0

def idDef := identitySpec.read Arithmetic.lib.sig
def library := Arithmetic.lib.define idDef
def call : Raw := .app (.const "id" [.con "Nat"]) (.const "Nat.zero")
def checked := readTerm library.sig 0 [] call Arithmetic.nat

example : closed library.interp checked = (0 : Nat) := rfl
#guard (Arithmetic.lib.unfoldCall idDef checked).toOption.map (fun t =>
  (t.normalize 1).term.erase) == some (.const "Nat.zero")
#guard matchesError (identitySpec.check library.sig) (.conflict "id")
#guard matchesError (({ identitySpec with body := .var 1 }).check Arithmetic.lib.sig) (.unbound 1)
#guard matchesError (({ identitySpec with body := .const "id" [.param 0] }).check Arithmetic.lib.sig)
  (.unknownConst "id")
#guard matchesError (({ identitySpec with result := .param 1 }).check Arithmetic.lib.sig)
  (.typeParam 1 1)
#guard matchesError (idDef.expand (.const "id")) (.arity "id" 1 0)
#guard matchesError (idDef.expand (.const "Nat.zero")) (.expectedCall "id")

-- A fixed caller obtains its meaning from the chosen dependency.
private def observe : SpecFn where
  id := "observe"
  args := [.con "Nat"]
  result := .con "Nat"
  body := .var 0

private def getZero : SpecFn where
  id := "getZero"
  result := .con "Nat"
  body := .app (.const "observe") (.const "Nat.zero")

private def next := {observe with body := Raw.app (.const "Nat.succ") (.var 0)}

private def observed (d : SpecFn) : Option Nat :=
  (Arithmetic.lib.interpret [d] getZero Arithmetic.nat).toOption

#guard observed observe == some 0
#guard observed next == some 1
#guard matchesError (Arithmetic.lib.interpret [] getZero Arithmetic.nat) (.unknownConst "observe")
#guard (Arithmetic.lib.interpret [observe] getZero .prop).toOption.isNone
#guard matchesError (Arithmetic.lib.interpret [observe, next] getZero Arithmetic.nat) (.conflict "observe")

def hidden := { identitySpec with transparency := .opaque }
def hiddenDef := hidden.read HOL.lib.sig
#guard matchesError (hiddenDef.expand call) (.opaqueDefinition "id")
#guard (hiddenDef.expand call (explicit := true)).toOption ==
  some (.app (.lam (.con "Nat") (.var 0)) (.const "Nat.zero"))

-- An opaque, partially applied function references an earlier polymorphic
-- definition. Its first argument is a variable in the caller's context.
def withId := HOL.lib.define hiddenDef
def first : SpecFn where
  id := "first"
  typeParams := 2
  args := [.param 0, .param 1]
  result := .param 0
  body := .app (.const "id" [.param 0]) (.var 1)
  transparency := .opaque

def firstDef := first.read withId.sig
def withFirst := withId.define firstDef
def partialCall := readTerm withFirst.sig 1 [.param 0]
  (.app (.const "first" [.param 0, .prop]) (.var 0)) (.prop ⇒ᵀ .param 0)
def expanded := readTerm withFirst.sig 1 [.param 0]
  (.app (.lam (.param 0) (.lam .prop (.app (.const "id" [.param 0]) (.var 1)))) (.var 0))
  (.prop ⇒ᵀ .param 0)

#guard matchesError (withId.unfoldCall firstDef partialCall) (.opaqueDefinition "first")

example (η : TyEnv 1) (ρ : Env withFirst.interp η [.param 0]) :
    denote withFirst.interp η ρ expanded = denote withFirst.interp η ρ partialCall :=
  withId.unfoldCall_sound firstDef rfl partialCall expanded true rfl η ρ

run_meta do
  for ax in ← Lean.collectAxioms ``Alaya.Library.unfoldCall_sound do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in unfoldCall_sound: {ax}"

def toggle : Equations where
  id := "toggle"
  result := .con "Bool"
  branches := [⟨"Bool.false", .const "Bool.true"⟩, ⟨"Bool.true", .const "Bool.false"⟩]

#guard (toggle.check Booleans.lib.sig Booleans.casesView).toOption.isSome
#guard (toggle.lower Booleans.lib.sig Booleans.casesView).toOption.map SpecFn.body ==
  some (.app (.app (.app (.const "Bool.cases" [.con "Bool"]) (.const "Bool.false"))
    (.const "Bool.true")) (.var 0))

open Alaya.Trees

#guard (sizeEquations.lower sig foldView).toOption.map SpecFn.body ==
  some (.app sizeIR (.var 0))
#guard (sizeEquations.check sig foldView).toOption.isSome
def boolLeaf : Raw := .app (.const "Tree.leaf" [Inputs.B]) (.const "Bool.true")
def treeSize : Raw := .app (.const "Tree.size" [Inputs.B]) boolLeaf
#guard (match withSize with
  | .ok extended => (typeOf extended.sig treeSize).toOption == some Inputs.N
  | .error _ => false)
#guard matchesError (typeOf sig treeSize) (.unknownConst "Tree.size")
#guard ({ sizeEquations with branches := sizeEquations.branches.reverse }.check sig foldView).toOption.isSome

private def rejects (branches : List Equation) (reason : EquationError) : Bool :=
  match { sizeEquations with branches }.check sig foldView with
  | .error actual => actual == reason
  | .ok _ => false

def leaf : Equation := ⟨"Tree.leaf", Inputs.num 1⟩
def node (body : Raw) : Equation := ⟨"Tree.node", body⟩

#guard rejects [leaf] (.missingBranch "Tree.node")
#guard rejects [leaf, leaf] (.duplicateBranch "Tree.leaf")
#guard rejects [⟨"Tree.other", .var 0⟩] (.unknownBranch "Tree.other")
#guard rejects [leaf, node (.var 0)] (.needsOriginalField 0)
#guard rejects [leaf, node (.app (.const "Tree.size" [.param 0]) (Inputs.num 1))]
  (.invalidRecursion "Tree.size")
#guard rejects [leaf, node (.lam Inputs.N (.app (.const "Tree.size" [.param 0]) (.var 0)))]
  (.invalidRecursion "Tree.size")
#guard rejects [leaf, node (.var 2)] (.typing (.unbound 2))

end AlayaTest.Spec
