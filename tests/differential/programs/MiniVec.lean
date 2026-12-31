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

end MiniVecChecks
