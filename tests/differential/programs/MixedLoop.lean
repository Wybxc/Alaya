import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! One physical loop header carries an indexed resource, a pure bound,
a borrowed field, and a measure. Include the zero-iteration path. -/
namespace MixedLoop
open Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
set_option maxRecDepth 24000
set_option maxHeartbeats 180000000

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/mixed_loop/example.json"

def fillSpec : Resource.Contract := fun _ b =>
  ⟨fun cell s => Alaya.BI.sep b
      (Alaya.BI.emptyFact b ((¬ bit (s 0 = 0) = 1 ∧ True) ∧ s 1 = 0))
      (cell 0 0 0),
   fun cell s r => Alaya.BI.sep b (Alaya.BI.emptyFact b (True ∧ r 0 = s 2))
      (cell 0 0 (s 2))⟩

theorem fill :
    Svr.Verification.Assertions.Realizes checked.«mixed_loop::fill».image fillSpec :=
  checked.«mixed_loop::fill».spatial

run_meta do
  Svr.DependencyAudit.check [``fill]
    [``Resource.induction, ``Resource.fieldAt, ``Resource.writing,
     ``Executes.store, ``Conditions.Checked.tracedSpec] []
  Alaya.Language.audit [``fill]

private def execute (n : Int) : Option (List Int × List Int) := do
  let cell := RustType.int ⟨2,2⟩ .u16
  let (xs,h) ← reserveObjects .empty [cell,cell,cell]
  let t ← storeFields h xs [0,0,88]
  let count ← xs[0]?
  let base ← xs[1]?
  let (.returned r,u) := checked.«mixed_loop::fill».image.runIn 300 t [count,base]
    (ofFields [1,0,n]) | none
  return (r.data,← loadFields u xs)

#guard execute 0 == some ([0],[0,0,88])
#guard execute 4 == some ([4],[4,4,88])

end MixedLoop
