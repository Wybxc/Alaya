import LimitExports
import Svr.Validation.Limits.Consumer

/-! Replay the very same bytes the trace checker rejects. The two
logical proofs obtain a fresh witness by opening a package or by a
direct invocation of the same local proof. -/
namespace Repack
open Svr.Limits Alaya.Evidence.Surface

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

run_meta do
  let api := include_str "api.json"
  let .ok (h, _) := fromPublic api | throwError "invalid public interface"
  checkHeader api
  h.checkImports profile exported
  let _ ← checkModule (consumer h) (include_str "repack.json")
    (include_str "repack.proof.rs") `Repack.Package
  let _ ← checkModule (consumer h) (include_str "shadow.json")
    (include_str "shadow.proof.rs") `Repack.Invocation

theorem package (a b c : Int) : ∃ z, cap a b z ∧ cap b c z :=
  Package.three a b c

theorem invocation (a b c : Int) : ∃ z, cap a b z ∧ cap b c z :=
  Invocation.three a b c

run_meta Alaya.Language.audit [``package, ``invocation, ``Package.three.accounted,
  ``Invocation.three.accounted, ``Package.three.complete, ``Invocation.three.complete]
#print axioms package
#print axioms invocation

end Repack
