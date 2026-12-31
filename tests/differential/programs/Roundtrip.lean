import Svr.Verification.Check
import SvrTest.Chain
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! The caller reasons about a recursive assertion using an independent
list theorem. Its two real calls preserve a cell the callee never sees. -/
set_option maxHeartbeats 400000000
set_option maxRecDepth 24000

namespace Roundtrip
open Noel Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC

namespace Client
run_cmd Svr.Verification.clientsFile Alaya.BI.profile "target/alaya/clients/consumer/lib.json"
end Client

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile "target/alaya/contracts/consumer/lib.json"
    (some `Roundtrip.Client)

run_meta do
  let arena := Lean.Name.num `Roundtrip.AlayaProof 0
  let client := Lean.Name.num `Roundtrip.Client.AlayaProof 1
  let repeated := (client ++ `Imported).num 0
  let laws := (client ++ `Imported).num 1
  if (← Lean.getEnv).contains (repeated ++ `advance) then
    throwError "replayed the identical dependency twice"
  Svr.DependencyAudit.check [``checked.«consumer::roundtrip».spatial]
    [arena ++ `advance, client ++ `restore, laws ++ `reverse_reverse,
     ``checked.«arena::reverse».provides, ``Svr.Verification.Assertions.throughFrame,
     ``Resource.calling, ``Executes.call, ``Executes.store, ``Alaya.BI.localCut] []
  Alaya.Language.audit [``checked.«consumer::roundtrip».spatial]

private def execute (head : Int) : Option (Int × List Int) := do
  let cell := RustType.int ⟨8,8⟩ .usize
  let buffer := RustType.product ⟨56,8⟩ none ((List.range 7).map fun i => (8*i,cell))
  let (xs,h) ← reserveObjects .empty [buffer]
  let t ← storeFields h xs [77,60,0,4,50,1,88]
  let root ← xs[1]?
  let (.returned r,u) := checked.«consumer::roundtrip».image.runIn 800 t [root] (ofFields [5,head,3])
    | none
  return (r 0,← loadFields u xs)

-- 2 → 4 → 1 → 0. Index 3 is explicitly framed across both calls.
#guard execute 2 == some (2,[77,60,0,4,50,1,88])
#guard execute 0 == some (0,[77,60,0,4,50,1,88])
#guard execute 5 == none

open ChainChecks Svr.Logic

theorem restore [Model] (T : SemanticType SpatialProp) (ty : RustType)
    (shape : ty.scalars = T.shape) (size offset : Nat) (xs : Chain T.Refinement)
    {n} (enough : checked.«consumer::restore_owned».image.cost ≤ n) :
    Satisfies checked.«consumer::restore_owned».image
      (owned T ty shape size offset checked.«consumer::restore_owned».image n xs xs) .total :=
  preserve T ty shape size offset (List.Perm.refl xs)
    (checked.«consumer::restore_owned».spatial (keys xs)) enough

run_meta do
  let env ← Lean.getEnv
  if env.contains `Roundtrip.Client.checked.«arena::owned::reverse».source then
    throwError "provider body in client proof"
  Svr.DependencyAudit.check [``Client.checked.«consumer::restore_owned».cfg]
    [``Resource.calling, ``Executes.call] [``checked.«arena::owned::reverse».provides]
  Svr.DependencyAudit.check [``restore]
    [``Client.checked.«consumer::restore_owned».cfg, ``checked.«arena::owned::reverse».provides,
     ``ChainChecks.perm, ``Memory.allocation, ``TypedPlace.owns] []
  Alaya.Language.audit [``restore]

#guard ChainChecks.execute checked.«consumer::restore_owned».image == some (1,[2,3,0,2],[44,55,66,77])
#guard ChainChecks.execute checked.«consumer::restore_owned».image true == some (0,[2,3,0,2],[44,55,66,77])
#guard stale checked.«consumer::restore_owned».image

end Roundtrip
