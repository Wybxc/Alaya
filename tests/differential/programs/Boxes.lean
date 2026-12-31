import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! Recheck the Rust clients before supplying any of the callees. Then
check that the contract actually represents two separable claims. -/
set_option maxHeartbeats 300000000
set_option maxRecDepth 24000

namespace Boxes
open Svr.Semantics Svr.Rust Svr.Logic Svr.Logic.Spatial Svr.VC
open Svr.Verification.Assertions

namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/boxes/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/boxes/example.json" (some `Boxes.Clients)

private def ty : ScalarType := ⟨⟨4,4⟩,false,.integer⟩

def make : Resource.Contract := fun _ b =>
  ⟨fun _ _ => Alaya.BI.emp b,
   fun cell s r => blockCells b cell ty (r 0) (s 0)⟩

def read (z : Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => blockCells b cell ty (s 0) z,
   fun _ _ r => Alaya.BI.emptyFact b (r 0 = z)⟩

def result (j : Nat) : Resource.Contract := fun _ b =>
  ⟨fun _ _ => Alaya.BI.emp b,
   fun _ s r => Alaya.BI.emptyFact b (r 0 = s j)⟩

theorem create : Realizes checked.«boxes::create».image make .total (.heap 42) :=
  checked.«boxes::create».spatial

theorem consume (z : Int) : Realizes checked.«boxes::consume».image (read z) .total (.heap 0) :=
  checked.«boxes::consume».spatial z

theorem roundtrip : Realizes checked.«boxes::roundtrip».image (result 0) .total (.heap 100) :=
  checked.«boxes::roundtrip».spatial

theorem replace : Realizes checked.«boxes::replace».image (result 1) .total (.heap 115) :=
  checked.«boxes::replace».spatial

def exchangeSpec (x y : Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => Alaya.BI.sep b (blockCells b cell ty (s 0) x) (blockCells b cell ty (s 1) y),
   fun cell _ r => Alaya.BI.existsOf b fun a => Alaya.BI.existsOf b fun c =>
     Alaya.BI.sep b (blockCells b cell ty (r 0) a) (blockCells b cell ty (r 1) c)⟩

theorem exchange (x y : Int) : Realizes checked.«boxes::exchange».image (exchangeSpec x y) :=
  checked.«boxes::exchange».spatial x y

theorem pick : Realizes checked.«boxes::pick».image
    (fun _ b => ⟨fun _ _ => Alaya.BI.emp b,fun _ _ _ => Alaya.BI.emp b⟩) .total (.heap 152) :=
  checked.«boxes::pick».spatial

def successiveSpec : Resource.Contract := fun _ b =>
  ⟨fun _ _ => Alaya.BI.sep b (Alaya.BI.emptyFact b True) (Alaya.BI.emp b),
   fun _ s r => Alaya.BI.sep b (Alaya.BI.emptyFact b (bit (r 0 = s 1) = 1 ∧ True)) (Alaya.BI.emp b)⟩

theorem successive : Realizes checked.«boxes::successive».image successiveSpec .total (.heap 197) :=
  checked.«boxes::successive».spatial

theorem history : checked.«boxes::successive».interface.effect.history = some 249 := rfl

def optionalSpec (z : Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => if s 0 = 0 then Alaya.BI.emp b else blockCells b cell ty (s 0) z,
   fun _ _ _ => Alaya.BI.emp b⟩

theorem takeOrDefault (z : Int) :
    Realizes checked.«boxes::take_or_default».image (optionalSpec z) .total (.heap 0) :=
  checked.«boxes::take_or_default».spatial z

run_meta do
  Svr.DependencyAudit.check [``takeOrDefault]
    [``Resource.casesFrame, ``TypedStatement.moveNone, ``Executes.release] []
  Svr.DependencyAudit.check [``successive]
    [``Funds.resume, ``Completed.call, ``Completed.exit, ``Executes.call] []
  Svr.DependencyAudit.check [``roundtrip, ``replace]
    [``Executes.call, ``Executes.allocate, ``Executes.store, ``Executes.load, ``Executes.release,
     ``Memory.HeapSlot.create, ``Memory.HeapSlot.Owns.release, ``Funds.create,
     ``Resource.creating, ``Resource.disposing, ``Conditions.Checked.tracedSpec] []
  Svr.DependencyAudit.check [``pick] [``Resource.unpackFrame, ``Alaya.BI.witness, ``Executes.release] []
  Alaya.Language.audit [``takeOrDefault, ``history, ``successive, ``pick, ``exchange, ``create, ``consume, ``roundtrip, ``replace]

private def live (h : Radium.Heap) := h.blocks.countP (·.contents.isSome)

private def useTwice : Option (Nat × Int × Nat × Result) := do
  let (.returned r,t) := checked.«boxes::create».image.runIn 100 .empty [] (ofFields [71]) | none
  let field : Field := ⟨Radium.Handle.location (r 0),ty⟩
  guard ((← field.load t) == 71)
  let read := checked.«boxes::consume».image
  let (.returned ans,u) := read.runIn 100 t [] r | none
  return (live t,ans 0,live u,(read.runIn 100 u [] r).1)

#guard useTwice == some (1,71,0,.fault)

private def framed : Option (Int × Int × Nat × Int) := do
  let (old,h) ← Radium.Heap.empty.allocate .heap ty.layout.physical (ty.encode 38)
  let (.returned a,t) := checked.«boxes::roundtrip».image.runIn 300 h [] (ofFields [13]) | none
  let (.returned b,u) := checked.«boxes::replace».image.runIn 300 t [] (ofFields [3,29]) | none
  return (a 0,b 0,live u,← Field.load ⟨old,ty⟩ u)

#guard framed == some (13,29,1,38)

private def moved : Option (Int × Nat) := do
  let (.returned r,t) := checked.«boxes::pick».image.runIn 300 .empty [] (ofFields [19,42]) | none
  return (r 0,live t)

#guard moved == some (19,0)

private def repeated : Option (Int × Nat) := do
  let (.returned r,t) := checked.«boxes::successive».image.runIn 500 .empty [] (ofFields [33,57]) | none
  return (r 0,live t)

#guard repeated == some (57,0)

private def optional (flag : Int) : Option (Int × Nat) := do
  let (.returned r,t) := checked.«boxes::optional».image.runIn 300 .empty [] (ofFields [45,flag]) | none
  return (r 0,live t)

#guard optional 0 == some (7,0)
#guard optional 1 == some (45,0)

end Boxes
