import Svr.Semantics.Run

/-! One entry in the surrounding environment holds a complete Radium
heap. Instructions update that very entry, including intermediate states
and suspended calls. A returned projection keeps its original address. -/
namespace Svr.Semantics.Boundary
open Svr.Rust

structure Allocation where
  allocation : Nat
  generation : Nat
  deriving DecidableEq, Repr

abbrev Values := Svr.Semantics.Values

structure Owner where
  generation : Nat
  fields : Fields
  heap : Radium.Heap
  pending : Option Nat
  deriving DecidableEq, Repr

structure MemoryOps (M : Type) where
  lookup : M → Nat → Option Owner
  set : M → Nat → Option Owner → M

structure Port where
  key : Allocation
  signature : Signature
  owners : Owners

def port (key : Allocation) (image : Image) (input : Values) : Port :=
  let sg := image.body.cfg.signature
  ⟨key,sg,(ownInputs sg input).getD ⟨[],.empty⟩⟩

def Port.retains (p : Port) := !p.signature.roots.isEmpty
def Port.before (p : Port) : Owner := ⟨p.key.generation, p.owners.fields, p.owners.heap, none⟩

/-- Execution needs only the addresses to retain and the return mode.
The heap lives exclusively in the environment. -/
structure Arena where
  key : Allocation
  fields : Fields
  retain : Bool
  returnsRef : Bool

def Port.arena (p : Port) (id : Nat) : Arena :=
  ⟨⟨id,p.key.generation⟩,p.owners.fields,p.retains,p.signature.returnsRef⟩

def Arena.active (a : Arena) (h : Radium.Heap) : Owner :=
  ⟨a.key.generation, a.fields, h, none⟩

def pending (returnsRef : Bool) (r : Values) : Option Nat :=
  if returnsRef then some (r 0).toNat else none

def Arena.finish (a : Arena) (r : Values) (h : Radium.Heap) : Option Owner :=
  if a.retain then some ⟨a.key.generation,a.fields,h,pending a.returnsRef r⟩ else none

def readField (xs : List Int) (i : Nat) : Values :=
  ofFields (xs[i]?.getD 0 :: xs)

inductive Expr where
  | begin (key : Allocation) (image : Image) (s : Values)
  | active (a : Arena) (c : Config)
  | read (key : Allocation) (index : Nat)
  | write (key : Allocation) (index : Nat) (z : Int)
  | release (key : Allocation) (index : Nat)
  | value (r : Values)

def toVal : Expr → Option Values
  | .value r => some r
  | _ => none

inductive Physical {M : Type} (mem : MemoryOps M) : Expr → M → Expr → M → List Expr → Prop where
  | beginPure {key image s m env id} :
      (port key image s).retains = false → image.launch s = some m →
      mem.lookup env id = none →
      Physical mem (.begin key image s) env
        (.active ((port key image s).arena id) m.config)
        (mem.set env id (some (((port key image s).arena id).active m.heap))) []
  | beginOwned {key image s m env} :
      (port key image s).retains = true → image.launch s = some m →
      mem.lookup env key.allocation = some (port key image s).before →
      Physical mem (.begin key image s) env
        (.active ((port key image s).arena key.allocation) m.config)
        (mem.set env key.allocation (some (((port key image s).arena key.allocation).active m.heap))) []
  | compute {a : Arena} {c h es d env} :
      mem.lookup env a.key.allocation = some (a.active h) → Step ⟨c,h⟩ es d →
      Physical mem (.active a c) env (.active a d.config)
        (mem.set env a.key.allocation (some (a.active d.heap))) []
  | finish {a : Arena} {r env h} :
      mem.lookup env a.key.allocation = some (a.active h) →
      Physical mem (.active a (.returning r [])) env (.value r)
        (mem.set env a.key.allocation (a.finish r h)) []
  | read {key : Allocation} {i fields h z env} :
      mem.lookup env key.allocation = some ⟨key.generation,fields,h,some i⟩ →
      Fields.load h fields i = some z →
      Physical mem (.read key i) env (.value (ofFields [z])) env []
  | write {key : Allocation} {i fields h x t z env} :
      mem.lookup env key.allocation = some ⟨key.generation,fields,h,some i⟩ →
      fields[i]? = some (x : Field) → x.store h z = some t →
      Physical mem (.write key i z) env (.value (ofFields [z]))
        (mem.set env key.allocation (some ⟨key.generation,fields,t,some i⟩)) []
  | release {key : Allocation} {i fields h xs env} :
      mem.lookup env key.allocation = some ⟨key.generation,fields,h,some i⟩ →
      loadFields h fields = some xs → i < xs.length →
      Physical mem (.release key i) env (.value (readField xs i))
        (mem.set env key.allocation (some ⟨key.generation,fields,h,none⟩)) []

end Svr.Semantics.Boundary
