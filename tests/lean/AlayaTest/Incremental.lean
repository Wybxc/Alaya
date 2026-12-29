import Alaya.Spec.Local
import Alaya.Library.Arithmetic
import AlayaTest.Math.Inputs
import AlayaTest.Support

/-! A client of the public APIs, with a fixed Prelude and topologically ordered inputs.
All scheduling decisions and the cache live here, outside Alaya. -/

namespace AlayaTest.Incremental
open Alaya Laws.Math.Inputs AlayaTest.Inputs

abbrev Registry := ValidRegistry Arithmetic.model

structure Cached where
  body : CheckedDefinition Arithmetic.types
  implementation : Entry Arithmetic.model

structure Cache where
  items : Std.TreeMap Id Cached := ∅
  users : Std.TreeMap Id IdSet := ∅

inductive Work where
  | check | bind | reuse
  deriving Repr, BEq

structure Build where
  registry : Registry
  cache : Cache := {}
  dirty : IdSet := ∅
  work : List (Id × Work) := []

def Cache.save (old : Cache) (item : Cached) : Cache :=
  let id := item.body.source.id
  let users := item.body.deps.foldl (fun m d =>
    m.insert d.id ((m.getD d.id ∅).insert id)) old.users
  ⟨old.items.insert id item, users⟩

private def recheck (r : Registry) (f : SpecFn) : Result (Cached × Work) :=
  match f.checkLocal r with
  | .error err => .error err
  | .ok d => do return (⟨d, ← d.instantiate r⟩, .check)

/-- An unchanged source can still have changed imports. Check the interface
before considering an old implementation. Only a dirty dependency needs rebinding. -/
private def load (prev : Cache) (b : Build) (f : SpecFn) : Result (Cached × Work) := do
  let some item := prev.items[f.id]? | return ← recheck b.registry f
  unless f == item.body.source do return ← recheck b.registry f
  match b.registry.link item.body.deps with
  | .error _ => recheck b.registry f
  | .ok imports =>
    if b.dirty.contains f.id then
      return (⟨item.body, item.body.checked.entry imports.registry.interp⟩, .bind)
    else return (item, .reuse)

private def visit (prev : Cache) (b : Build) : List SpecFn → Result Build
  | [] => .ok { b with work := b.work.reverse }
  | f :: fs => do
    let (item, work) ← load prev b f
    let next ← b.registry.insert item.implementation
    let dirty := if work == .reuse then b.dirty else b.dirty ∪ prev.users.getD f.id ∅
    visit prev ⟨next, b.cache.save item, dirty, (f.id, work) :: b.work⟩ fs

def build (prev : Cache) (program : List SpecFn) : Result Build := do
  visit prev { registry := ← ValidRegistry.ofLibrary Arithmetic.lib } program

def run (b : Build) (id : Id) (x : Nat) : Result Nat := do
  let t ← b.registry.resolver.checkAs 0 [] (.app (.const id) (num x)) Arithmetic.nat
  return closed b.registry.interp t.val

def unary (id : Id) (body : Raw) : SpecFn := ⟨id, 0, [N], N, body, .transparent⟩

def f (n : Nat) := unary "f" (bin "Nat.add" (.var 0) (num n))
def g := unary "g" (bin "Nat.mul" (.app (.const "f") (.var 0)) (num 2))
def h := unary "h" (bin "Nat.add" (.var 0) (num 10))
def k := unary "k" (bin "Nat.add" (.app (.const "g") (.var 0)) (num 3))
def z := unary "z" (.var 0)

def initial := build {} [f 1, g, h, k]

def updated (program : List SpecFn) := initial.bind fun old => build old.cache program

def steps (program : List SpecFn) : List (Id × Work) :=
  ((updated program).toOption.map Build.work).getD []

#guard (match initial with
  | .error _ => false
  | .ok b => (run b "k" 4).toOption == some 13 &&
    (b.cache.items["k"]?.map fun e => e.body.deps.map Decl.id) ==
      some ["Nat.add", "Nat.succ", "Nat.zero", "g"])

-- Insertion, reordering and deletion do not force global rechecking.
#guard steps [h, f 1, z, g, k] ==
  [("h", .reuse), ("f", .reuse), ("z", .check), ("g", .reuse), ("k", .reuse)]
#guard steps [f 1, g, k] == [("f", .reuse), ("g", .reuse), ("k", .reuse)]
#guard steps [f 2, g, h, k] == [("f", .check), ("g", .bind), ("h", .reuse), ("k", .bind)]
#guard (match updated [f 2, g, h, k] with
  | .ok b => (run b "k" 4).toOption == some 15 && (run b "h" 4).toOption == some 14
  | .error _ => false)

-- A changed interface forces rechecking g, which now receives Bool instead of Nat.
#guard matchesError (updated [{ f 1 with result := B, body := .const "Bool.true" }, g, h, k])
  (.mismatch N B)
#guard matchesError (updated [h, g, k]) (.unknownConst "f")
#guard matchesError (updated [f 1, f 1]) (.conflict "f")

end AlayaTest.Incremental
