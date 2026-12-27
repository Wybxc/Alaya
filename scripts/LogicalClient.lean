import LimitExports
import Svr.Link.Consumer

/-! The same artifacts will also be submitted to the runtime linker.
This check is strictly about the abstract relational statement. -/
namespace LogicalClient
open Alaya.Language Svr.Limits

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  let api := include_str "api.json"
  let .ok (h, _) := fromPublic api | throwError "invalid public interface"
  checkHeader api
  h.checkImports profile exported
  let _ ← fromWire (consumer h) (include_str "program.json")
    (include_str "evidence.json") `LogicalClient.Checked

theorem exists_upper (a b c : Int) : ∃ z, cap a b z ∧ cap b c z :=
  Checked.three a b c

run_meta Alaya.Language.audit [``exists_upper, ``Checked.three.accounted]
#print axioms exists_upper

end LogicalClient
