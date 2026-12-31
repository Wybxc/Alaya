import Svr.Verification.Check
import Svr.DependencyAudit
import SvrTest.Chain

/-! Check the contract on actual heap links, leaving all payloads generic. -/
set_option maxHeartbeats 400000000
set_option maxRecDepth 24000

namespace OwnedChecks
open ChainChecks Svr.Semantics Svr.Rust Svr.Logic Svr.Logic.Spatial Svr.VC

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/owned/example.json"

theorem reverse (xs : List Int) :
    Svr.Verification.Assertions.Realizes checked.«owned::reverse».image (links xs xs.reverse) :=
  checked.«owned::reverse».spatial xs

theorem reverse_owned [Model] (T : SemanticType SpatialProp) (ty : RustType)
    (shape : ty.scalars = T.shape) (size offset : Nat) (xs : Chain T.Refinement)
    {n} (enough : checked.«owned::reverse».image.cost ≤ n) :
    Satisfies checked.«owned::reverse».image
      (owned T ty shape size offset checked.«owned::reverse».image n xs xs.reverse) .total := by
  refine preserve T ty shape size offset (List.reverse_perm xs).symm ?_ enough
  rw [show keys xs.reverse = (keys xs).reverse from List.map_reverse]
  exact reverse (keys xs)

run_meta do
  let book := Lean.Name.num `OwnedChecks.AlayaProof 0
  Svr.DependencyAudit.check [``reverse_owned]
    [book ++ `advance, book ++ `finish, ``Resource.induction, ``Executes.load, ``Executes.store,
     ``Satisfies.frame, ``ChainChecks.perm, ``Memory.allocation, ``TypedPlace.owns,
     ``CFG.ownerRead, ``CFG.ownerWrite] []
  Alaya.Language.audit [``reverse_owned]

#guard execute checked.«owned::reverse».image == some (3,[0,1,2,2],[44,55,66,77])
#guard execute checked.«owned::reverse».image true == some (0,[2,3,0,2],[44,55,66,77])
#guard stale checked.«owned::reverse».image

end OwnedChecks
