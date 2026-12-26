import Bench.Reflection
import Alaya.Protocol.Proof

/-! Synthetic workloads for the full proof checker. All proof steps are
reachable from the conclusion and the DAG is balanced to keep proof depth
independent of the scheduling order of the rewrites. -/
namespace ProofBench
open Alaya Alaya.Proof

structure Input where
  claim : Claim
  cert : Proof.Certificate

private def n := RawTy.con "Nat"
private def zero := Raw.const "Nat.zero"
private def x := Raw.var 0
private def add (a b : Raw) := binary "Nat.add" a b
private def succ (a : Raw) := Raw.app (.const "Nat.succ") a

/-- Join a nonempty list of equalities by transitivity. For the polymorphic
workload the statements have different types, so pair them and project. -/
private def join (steps : Array Step) (ids : Array StepId) (trans := true) :
    Proof.Certificate := _root_.Id.run do
  let mut nodes := steps
  let mut current := ids
  for _ in [:ids.size] do
    if current.size ≤ 1 then break
    let mut next := #[]
    for i in [:current.size:2] do
      if let some j := current[i+1]? then
        if trans then
          nodes := nodes.push ⟨0,.trans current[i]! j⟩
        else
          nodes := nodes.push ⟨0,.pair current[i]! j⟩
          nodes := nodes.push ⟨0,.first (nodes.size - 1)⟩
        next := next.push (nodes.size - 1)
      else next := next.push current[i]!
    current := next
  return ⟨#[],nodes,current[0]!⟩

/-- A fixed-size goal and a long chain of explicit contextual rewrites.
Forward and reverse uses share one specialization under the root binder. -/
def rewrites (size : Nat) : Input := _root_.Id.run do
  let a := succ (add zero x)
  let b := succ x
  let mut steps : Array Step := #[⟨0, .fact "Nat.zero_add"⟩,⟨0,.specialize 0 [x]⟩]
  let mut ids : Array StepId := #[]
  for i in [:size] do
    ids := ids.push steps.size
    let op := if i % 2 == 0 then Inference.rewrite 1 .forward [.arg] a b
      else Inference.rewrite 1 .backward [.arg] b a
    steps := steps.push ⟨0, op⟩
  let goal : Claim := {name := "rewrites", allowed := ["Nat.zero_add"], context := {vars := [n]}
                       target := equality n a (if size % 2 == 0 then a else b)}
  return {claim := goal, cert := join steps ids}

/-- Every leaf uses the same previously proved nontrivial equality. -/
def sharing (size : Nat) : Input :=
  let a := add zero x
  let steps : Array Step := #[⟨0,.fact "Nat.zero_add"⟩,⟨0,.specialize 0 [x]⟩,⟨0,.symm 1⟩]
  let goal : Claim := {name := "shared", allowed := ["Nat.zero_add"], context := {vars := [n]}
                       target := equality n a (if size % 2 == 0 then a else x)}
  {claim := goal, cert := join steps ((Array.range size).map fun i => 1 + i%2)}

def polymorphic (size : Nat) : Input :=
  let list := RawTy.con "List" [n]
  let p := equality list (.app (.app (.const "List.append" [n]) (.const "List.nil" [n])) x) x
  let goal : Claim := {name := "poly", allowed := ["List.nil_append"], target := all list p}
  let steps := (Array.range size).map fun i =>
    Step.mk 0 (.fact "List.nil_append" [if i%2 == 0 then n else RawTy.con "Bool"])
  {claim := goal, cert := join steps (Array.range size) false}

def binders (size : Nat) : Input := _root_.Id.run do
  let scopes := (Array.range size).map fun i => Scope.mk i (.variableOf n)
  let outer := Raw.var (size-1)
  let mut steps : Array Step := #[⟨size,.refl outer⟩]
  let mut target := equality n outer outer
  for i in [:size] do
    steps := steps.push ⟨size-1-i,.intro i⟩
    target := all n target
  return {claim := {name := "binders",target},cert := ⟨scopes,steps,size⟩}

def world (size : Nat) : Proof.Environment :=
  let (base, name) := match size with
    | 100 => (smallLibrary, ``smallLibrary)
    | 1000 => (mediumLibrary, ``mediumLibrary)
    | _ => (largeLibrary, ``largeLibrary)
  {Catalog.standard with base, baseName := name}

def registry : Input :=
  { claim := {name := "registry", target := .const "True", allowed := ["True.intro"]}
    cert := ⟨#[],#[⟨0,.fact "True.intro"⟩],0⟩ }

end ProofBench
