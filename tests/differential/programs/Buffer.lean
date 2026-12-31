import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! Copying a pointer preserves its provenance. The caller lends the
selected cell and retains its neighbor and the descriptor. -/
namespace BufferChecks
open Noel Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
open Alaya.BI (sep emptyFact)
set_option maxRecDepth 24000
set_option maxHeartbeats 260000000

namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/buffer/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/buffer/example.json" (some `BufferChecks.Clients)

private def ty : ScalarType := ⟨⟨2,2⟩,false,.integer⟩

def change (old : Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b (emptyFact b (s 1 < 4611686018427387904))
      (cell (.buffer (s 0) ty) (s 1) old),
   fun cell s r => sep b (emptyFact b (r 0 = old))
      (cell (.buffer (s 0) ty) (s 1) (s 2))⟩

theorem replaceAt (x : Int) :
    Svr.Verification.Assertions.Realizes checked.«buffer::replace_at».image (change x) :=
  checked.«buffer::replace_at».spatial x

def update (x y : Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b (emptyFact b ((s 3+1 < s 1 ∧ s 1 ≤ s 2) ∧ s 2 < 4611686018427387904))
      (sep b (cell (.buffer (s 0) ty) (s 3) x) (cell (.buffer (s 0) ty) (s 3+1) y)),
   fun cell s r => sep b (emptyFact b (((s 0 = r 1 ∧ s 1 = r 2) ∧ s 2 = r 3) ∧ r 0 = x))
      (sep b (cell (.buffer (s 0) ty) (s 3) (s 4)) (cell (.buffer (s 0) ty) (s 3+1) y))⟩

theorem replace (x y : Int) :
    Svr.Verification.Assertions.Realizes checked.«buffer::replace».image (update x y) :=
  checked.«buffer::replace».spatial x y

run_meta do
  Svr.DependencyAudit.check [``Clients.checked.«buffer::replace».cfg] [``Resource.calling]
    [``checked.«buffer::replace_at».provides]
  Svr.DependencyAudit.check [``replace] [``Executes.call, ``Executes.load, ``Executes.store,
    ``Resource.reading, ``Resource.writing, ``checked.«buffer::replace_at».provides] []
  Alaya.Language.audit [``replaceAt, ``replace]

private def exercise : Option (Int × List Int) := do
  let image := checked.«buffer::replace».image
  let (base,h) ← Radium.Heap.empty.reserve .heap ⟨8,1⟩
  let data : Fields := (List.range 4).map fun i : Nat => ⟨base.shift (2*i),ty⟩
  let (roots,h) ← reserveObjects h image.body.cfg.signature.owners
  let p := Radium.Handle.observe base
  let t ← storeFields h (roots ++ data) [p,3,4,11,22,33,44]
  let (.returned r,u) := image.runIn 400 t roots (ofFields [p,3,4,1,99]) | none
  guard ((← loadFields u roots) == [p,3,4])
  return (r 0,← loadFields u data)

#guard exercise == some (22,[11,99,33,44])

private def invalid : Option (Result × Result × Result) := do
  let image := checked.«buffer::replace_at».image
  let (base,h) ← Radium.Heap.empty.reserve .heap ⟨4,1⟩
  let (other,h) ← h.reserve .heap ⟨4,1⟩
  let t ← storeFields h [⟨base,ty⟩,⟨other,ty⟩] [8,11]
  let run (p : Radium.Loc) (i : Int) :=
    (image.runIn 200 t [] (ofFields [Radium.Handle.observe p,i,12])).1
  -- Even an address inside a live neighbor needs its own allocation identity.
  return (run base 1,run base 2,run {base with addr := other.addr} 0)

#guard invalid == some (.fault,.fault,.fault)
end BufferChecks
