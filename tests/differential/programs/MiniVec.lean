import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! Restate the vector API independently of the Rust proof module and
exercise its linked code on an allocation with a poisoned suffix. -/
namespace MiniVecChecks
open Noel Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
open Alaya.BI (sep emptyFact)
open Svr.Verification.Assertions (Realizes)
set_option maxRecDepth 24000
set_option maxHeartbeats 260000000

namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/mini_vec/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/mini_vec/example.json" (some `MiniVecChecks.Clients)

private def ty : ScalarType := ⟨⟨2,2⟩,false,.integer⟩

private def room {A : Type} (b : BI A) (xs : List Int) (cell : Cells A) (s : Values) :=
  sep b (emptyFact b ((s 1 = xs.length ∧ s 1 < s 2) ∧ s 2 < 4611686018427387904))
    (cell (.array ty xs) (s 0) (s 2))

private def present {A : Type} (b : BI A) (xs : List Int) (x : Int) (cell : Cells A) (s : Values) :=
  sep b (emptyFact b ((s 1 = xs.length + (1 : Int) ∧ s 1 ≤ s 2) ∧ s 2 < 4611686018427387904))
    (cell (.array ty (xs ++ [x])) (s 0) (s 2))

def add (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨room b xs,fun cell s r => sep b (emptyFact b ((r 0 = s 0 ∧ r 1 = s 1 + 1) ∧ r 2 = s 2))
    (cell (.array ty (xs ++ [s 3])) (s 0) (s 2))⟩

def remove (xs : List Int) (x : Int) : Resource.Contract := fun _ b =>
  ⟨present b xs x,fun cell s r =>
    sep b (emptyFact b (((r 1 = s 0 ∧ r 2 = s 1 - 1) ∧ r 3 = s 2) ∧ r 0 = x))
      (cell (.array ty xs) (s 0) (s 2))⟩

def roundTrip (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨room b xs,fun cell s r =>
    sep b (emptyFact b (((r 1 = s 0 ∧ r 2 = s 1) ∧ r 3 = s 2) ∧ r 0 = s 3))
      (cell (.array ty xs) (s 0) (s 2))⟩

def replace (xs : List Int) (x : Int) : Resource.Contract := fun _ b =>
  ⟨present b xs x,fun cell s r =>
    sep b (emptyFact b (((r 1 = s 0 ∧ r 2 = s 1) ∧ r 3 = s 2) ∧ r 0 = x))
      (cell (.array ty (xs ++ [s 3])) (s 0) (s 2))⟩

theorem push (xs : List Int) : Realizes checked.«mini_vec::push».image (add xs) :=
  checked.«mini_vec::push».spatial xs

theorem pop (xs : List Int) (x : Int) : Realizes checked.«mini_vec::pop».image (remove xs x) :=
  checked.«mini_vec::pop».spatial xs x

theorem pushPop (xs : List Int) : Realizes checked.«mini_vec::push_pop».image (roundTrip xs) :=
  checked.«mini_vec::push_pop».spatial xs

theorem replaceLast (xs : List Int) (x : Int) :
    Realizes checked.«mini_vec::replace_last».image (replace xs x) :=
  checked.«mini_vec::replace_last».spatial xs x

run_meta do
  Svr.DependencyAudit.check [``Clients.checked.«mini_vec::push_pop».cfg] [``Resource.calling]
    [``checked.«mini_vec::pop».provides, ``checked.«mini_vec::push».provides]
  Svr.DependencyAudit.check [``pushPop] [``Executes.call, ``Executes.loadBuffer, ``Executes.storeBuffer,
    ``Resource.readingRange, ``Resource.appending] []
  Svr.DependencyAudit.check [``replaceLast] [``Resource.writingRange] []
  Alaya.Language.audit [``push, ``pop, ``pushPop, ``replaceLast]

private def exercise : Option (Int × Int × List Int) := do
  let image := checked.«mini_vec::push_pop».image
  let (base,h) ← Radium.Heap.empty.reserve .heap ⟨8,1⟩
  let data : Fields := (List.range 4).map fun i : Nat => ⟨base.shift (2*i),ty⟩
  let (roots,h) ← reserveObjects h image.body.cfg.signature.owners
  let p := Radium.Handle.observe base
  let t ← storeFields h (roots ++ data.take 2) [p,2,4,11,22]
  let (.returned r,u) := image.runIn 800 t roots (ofFields [p,2,4,99]) | none
  guard ((← loadFields u roots) == [p,2,4])
  let change := checked.«mini_vec::replace_last».image
  let (.returned s,v) := change.runIn 400 u roots (ofFields [p,2,4,44]) | none
  guard ((← loadFields v roots) == [p,2,4])
  guard ((data[3]?.bind (·.load v)).isNone)
  return (r 0,s 0,← loadFields v (data.take 3))

-- The previous last cell still contains 99 but has left the typed prefix.
#guard exercise == some (99,22,[11,44,99])

def create : Resource.Contract := fun _ b =>
  ⟨fun _ s => emptyFact b (0 < s 0 ∧ s 0 < 4611686018427387904),
    fun cell s r => sep b (emptyFact b ((0 < r 0 ∧ r 1 = 0) ∧ r 2 = s 0))
      (cell (.array ty []) (r 0) (r 2))⟩

def dispose (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b (emptyFact b (0 < s 2 ∧ s 2 < 4611686018427387904))
      (cell (.array ty xs) (s 0) (s 2)),
    fun _ _ _ => emptyFact b ((0 : Nat) = 0)⟩

def identitySpec : Resource.Contract := fun _ b =>
  ⟨fun _ s => emptyFact b (0 < s 0 ∧ s 0 < 4611686018427387904),
    fun _ s r => emptyFact b (r 0 = s 1)⟩

theorem withCapacity : Realizes checked.«mini_vec::with_capacity».image create .total (.heap 9223372036854776027) :=
  checked.«mini_vec::with_capacity».spatial

theorem dropRecord (xs : List Int) :
    Realizes checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».image (dispose xs) .total (.heap 0) :=
  checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».spatial xs

theorem destroy (xs : List Int) :
    Realizes checked.«mini_vec::destroy».image (dispose xs) .total (.heap 0) :=
  checked.«mini_vec::destroy».spatial xs

theorem allocateAndUse :
    Realizes checked.«mini_vec::round_trip».image identitySpec .total ⟨9223372036854776106,some 9223372036854776409⟩ :=
  checked.«mini_vec::round_trip».spatial

run_meta do
  Svr.DependencyAudit.check [``Clients.checked.«mini_vec::round_trip».cfg,
    ``Clients.checked.«mini_vec::destroy».cfg] [``Resource.calling]
    [``checked.«mini_vec::with_capacity».provides, ``checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».provides]
  Svr.DependencyAudit.check [``destroy, ``allocateAndUse] [``checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».provides] []
  Svr.DependencyAudit.check [``allocateAndUse] [``Executes.allocArray, ``Executes.freeArray,
    ``Executes.createBlock, ``Executes.freeBlock, ``Resource.allocating, ``Resource.freeing] []
  Alaya.Language.audit [``withCapacity, ``dropRecord, ``destroy, ``allocateAndUse]

private def live (h : Radium.Heap) := h.blocks.countP (·.contents.isSome)

private def lifecycle : Option (Nat × Nat × Result × Result) := do
  let create := checked.«mini_vec::with_capacity».image
  let release := checked.«mini_vec::destroy».image
  let (.returned r,t) := create.runIn 300 .empty [] (ofFields [5]) | none
  guard (0 < r 0 && r 1 == 0 && r 2 == 5)
  let field : Field := ⟨Radium.Handle.location (r 0),ty⟩
  guard (field.load t).isNone
  let wrong := release.runIn 200 t [] (ofFields [r 0,0,4])
  let (.returned _,u) := release.runIn 200 t [] r | none
  return (live t,live u,wrong.1,(release.runIn 200 u [] r).1)

#guard lifecycle == some (1,0,.fault,.fault)

private def use (n : Int) : Result × Nat :=
  let (r,h) := checked.«mini_vec::round_trip».image.runIn 1500 .empty [] (ofFields [n,33])
  (r,live h)

#guard (use 0).1 == .fault
#guard (use 4611686018427387904).1 == .fault
#guard (match use 5 with | (.returned vs,0) => vs 0 == 33 | _ => false)

def extend (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b
     (emptyFact b ((((0 < s 2 ∧ s 1 = xs.length) ∧ s 1 ≤ s 2) ∧ s 2 < s 3) ∧ s 3 < 4611686018427387904))
     (cell (.array ty xs) (s 0) (s 2)),
   fun cell s r => sep b (emptyFact b ((0 < r 0 ∧ r 1 = s 1) ∧ r 2 = s 3))
     (cell (.array ty xs) (r 0) (r 2))⟩

theorem grow (xs : List Int) :
    Realizes checked.«mini_vec::grow».image (extend xs) .total ⟨9223372036854776245,some 9223372036854776344⟩ :=
  checked.«mini_vec::grow».spatial xs

run_meta do
  Svr.DependencyAudit.check [``Clients.checked.«mini_vec::grow».cfg]
    [``Resource.calling, ``Resource.copying] [``checked.«mini_vec::with_capacity».provides]
  Svr.DependencyAudit.check [``grow] [``checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».provides,
    ``Executes.allocArray, ``Executes.copyArray, ``Executes.freeArray,
    ``Svr.Logic.Memory.Buffer.copy, ``HeapStep.source] []
  Alaya.Language.audit [``grow]

private def resize (vs : List Int) : Option (List Int) := do
  let image := checked.«mini_vec::grow».image
  let (p,h) ← Radium.Heap.empty.reserve .heap (ty.layout.physical.array 3)
  let fields (atBase : Radium.Loc) : Fields :=
    (List.range vs.length).map fun i : Nat => ⟨atBase.offset ty.layout.physical i,ty⟩
  let (roots,h) ← reserveObjects h image.body.cfg.signature.owners
  let v := [Radium.Handle.observe p,Int.ofNat vs.length,3]
  let h ← storeFields h (roots ++ fields p) (v ++ vs)
  let (.returned _,t) := image.runIn 1000 h roots (ofFields (v ++ [8])) | none
  let [key,n,cap] ← loadFields t roots | none
  let q := Radium.Handle.location key
  guard (0 < key && key != Radium.Handle.observe p && n == vs.length && cap == 8)
  guard (!(t.alive p) && t.alive q && live t == live h)
  let spare : Field := ⟨q.offset ty.layout.physical n,ty⟩
  guard (spare.load t).isNone
  loadFields t (fields q)

#guard resize [] == some []
#guard resize [33,44] == some [33,44]
#guard resize [33,44,55] == some [33,44,55]

def get (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b
      (emptyFact b ((s 1 = xs.length ∧ s 1 ≤ s 2) ∧ s 2 < 4611686018427387904))
      (cell (.array ty xs) (s 0) (s 2)),
    fun cell s r => sep b
      (emptyFact b (((r 1 = s 0 ∧ r 2 = s 1) ∧ r 3 = s 2) ∧
        (((s 3 < s 1 ∧ 0 < r 0) ∧ r 0 = s 0 + s 3 * 2) ∨ (s 1 ≤ s 3 ∧ r 0 = 0))))
      (cell (.array ty xs) (s 0) (s 2))⟩

def update (xs : List Int) (x : Int) (ys : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b
      (emptyFact b (((s 3 = xs.length ∧ s 1 = (xs ++ x :: ys).length) ∧ s 1 ≤ s 2) ∧
        s 2 < 4611686018427387904))
      (cell (.array ty (xs ++ x :: ys)) (s 0) (s 2)),
    fun cell s r => sep b
      (emptyFact b (((r 1 = s 0 ∧ r 2 = s 1) ∧ r 3 = s 2) ∧ r 0 = x))
      (cell (.array ty (xs ++ s 4 :: ys)) (s 0) (s 2))⟩

theorem getMut (xs : List Int) : Realizes checked.«mini_vec::get_mut».image (get xs) :=
  checked.«mini_vec::get_mut».spatial xs

theorem replaceAt (xs : List Int) (x : Int) (ys : List Int) :
    Realizes checked.«mini_vec::replace_at».image (update xs x ys) :=
  checked.«mini_vec::replace_at».spatial xs x ys

run_meta do
  Svr.DependencyAudit.check [``Clients.checked.«mini_vec::replace_at».cfg]
    [``Resource.calling, ``Resource.atOffset] [``checked.«mini_vec::get_mut».provides]
  Svr.DependencyAudit.check [``replaceAt] [``Resource.lending, ``Executes.formIndex,
    ``Svr.Logic.Memory.Buffer.readAt, ``Executes.loadBuffer, ``Executes.storeBuffer] []
  Alaya.Language.audit [``getMut, ``replaceAt]

private def element (vs : List Int) (i : Nat) : Option (Int × List Int) := do
  let lend := checked.«mini_vec::get_mut».image
  let (p,h) ← Radium.Heap.empty.reserve .heap (ty.layout.physical.array 4)
  let data : Fields := (List.range vs.length).map fun j : Nat => ⟨p.offset ty.layout.physical j,ty⟩
  let (roots,h) ← reserveObjects h lend.body.cfg.signature.owners
  let v := [Radium.Handle.observe p,Int.ofNat vs.length,4]
  let h ← storeFields h (roots ++ data) (v ++ vs)
  let (.returned r,t) := lend.runIn 600 h roots (ofFields (v ++ [Int.ofNat i])) | none
  guard ((← loadFields t roots) == v && (← loadFields t data) == vs)
  if i ≥ vs.length then
    guard (r 0 == 0)
    return (0,vs)
  guard (Radium.Handle.location (r 0) == p.offset ty.layout.physical i)
  let change := checked.«mini_vec::replace_at».image
  let (.returned old,u) := change.runIn 1200 t roots (ofFields (v ++ [Int.ofNat i,77])) | none
  guard ((← loadFields u roots) == v && live u == live h)
  return (old 0,← loadFields u data)

#guard element [] 0 == some (0,[])
#guard element [10,20,30] 1 == some (20,[10,77,30])
#guard element [10,20,30] 3 == some (0,[10,20,30])
#guard element [10,20,30,40] 3 == some (40,[10,20,30,77])

private def observed (n raised : Int) :=
  (n = 0 ∧ raised = 1) ∨ (0 < n ∧ raised = 0)

def checkLength : Resource.Contract := fun _ b =>
  ⟨fun _ _ => Alaya.BI.emp b,
   fun _ s r => emptyFact b (observed (s 0) (r 0) ∧ r 1 = s 0)⟩

def discard (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b (emptyFact b (0 < s 2 ∧ s 2 < 4611686018427387904))
      (cell (.array ty xs) (s 0) (s 2)),
    fun _ s r => emptyFact b (observed (s 1) (r 0) ∧ r 1 = s 1)⟩

theorem requirePresent :
    Realizes checked.«mini_vec::require_present».image checkLength :=
  checked.«mini_vec::require_present».spatial

theorem discardChecked (xs : List Int) :
    Realizes checked.«mini_vec::discard_checked».image (discard xs) .total (.heap 0) :=
  checked.«mini_vec::discard_checked».spatial xs

run_meta do
  Svr.DependencyAudit.check [``Clients.checked.«mini_vec::discard_checked».cfg]
    [``Resource.calling] [``checked.«mini_vec::require_present».provides,
      ``checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».provides]
  Svr.DependencyAudit.check [``discardChecked] [``Executes.freeArray,
    ``checked.«mini_vec::require_present».provides,
    ``checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».provides] []
  Alaya.Language.audit [``requirePresent, ``discardChecked]

-- Both the assertion failure and normal return must destroy the object.
private def disposeOnExit (vs : List Int) : Option (Int × Int × Nat) := do
  let image := checked.«mini_vec::discard_checked».image
  guard image.body.cfg.signature.mayUnwind
  let (p,h) ← Radium.Heap.empty.reserve .heap (ty.layout.physical.array 4)
  let data : Fields := (List.range vs.length).map fun j : Nat => ⟨p.offset ty.layout.physical j,ty⟩
  let h ← storeFields h data vs
  let args := ofFields [Radium.Handle.observe p, Int.ofNat vs.length, 4]
  let (.returned r,t) := image.runIn 1200 h [] args | none
  guard (!t.alive p)
  guard (r.data.length == 2)
  return (r 0,r 1,live t)

#guard disposeOnExit [] == some (1,0,0)
#guard disposeOnExit [42,96] == some (0,2,0)

def batchContract (xs ys : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b
      (sep b (emptyFact b (0 < s 2 ∧ s 2 < 4611686018427387904))
        (cell (.array ty xs) (s 0) (s 2)))
      (sep b (emptyFact b (0 < s 6 ∧ s 6 < 4611686018427387904))
        (cell (.array ty ys) (s 4) (s 6))),
    fun _ s r => emptyFact b (observed (s 5) (r 0))⟩

theorem disposeBatch (xs ys : List Int) :
    Realizes checked.«mini_vec::discard_batch».image (batchContract xs ys) .total (.heap 0) :=
  checked.«mini_vec::discard_batch».spatial xs ys

theorem disconnect (xs ys : List Int) :
    Realizes checked.«mini_vec::disconnect».image (batchContract xs ys) .total (.heap 0) :=
  checked.«mini_vec::disconnect».spatial xs ys

run_meta do
  Svr.DependencyAudit.check [``disconnect] [``Executes.freeArray,
    ``checked.«mini_vec::<Channel as std::ops::Drop>::drop».provides,
    ``checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».provides] []
  Svr.DependencyAudit.check [``disposeBatch] [``Executes.freeArray,
    ``checked.«mini_vec::require_present».provides,
    ``checked.«mini_vec::<MiniVec<T> as std::ops::Drop>::drop».provides] []
  Alaya.Language.audit [``disposeBatch, ``disconnect]

-- The stack layout and physical field offsets need not follow declaration
-- order. Both allocations must disappear even if the first was moved
-- explicitly or the call unwinds. A third allocation is framed.
private def disposePair (image : Image) (flag : Bool) (n : Nat) : Option (Int × Nat) := do
  let (p,h) ← Radium.Heap.empty.reserve .heap (ty.layout.physical.array 2)
  let (q,h) ← h.reserve .heap (ty.layout.physical.array 3)
  let (f,h) ← h.reserve .heap ty.layout.physical
  let h ← storeFields h [⟨q,ty⟩,⟨f,ty⟩] [81,97]
  let args := ofFields [Radium.Handle.observe p,0,2,if flag then 1 else 0,
    Radium.Handle.observe q,Int.ofNat n,3]
  let (.returned r,t) := image.runIn 1500 h [] args | none
  guard (!t.alive p && !t.alive q && (Field.mk f ty).load t == some 97)
  return (r 0,live t)

private def bothExits (image : Image) : Bool :=
  [false,true].all fun flag =>
    disposePair image flag 0 == some (1,1) && disposePair image flag 1 == some (0,1)

#guard bothExits checked.«mini_vec::discard_batch».image
#guard bothExits checked.«mini_vec::disconnect».image

end MiniVecChecks
