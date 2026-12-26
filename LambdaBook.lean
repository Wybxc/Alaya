import Svr.Proof.Module
import Svr.Stlc.Profile

namespace LambdaBook
open Svr.Proofs Svr.Stlc

set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

run_meta do
  let _ ← fromWire {basis := Registry.profile}
    (include_str "proofs/lambda/program.json")
    (include_str "proofs/lambda/evidence.json")
    `LambdaBook.Checked

theorem substitution (term : Tm) (src dst : Ctx) (σ : Sub) (ty : Tp) :
    Typed src term ty → Env src dst σ → Typed dst (sub σ term) ty :=
  Checked.substitution term src dst σ ty

theorem preservation (term out : Tm) (ctx : Ctx) (ty : Tp) :
    Typed ctx term ty → Step term out → Typed ctx out ty :=
  Checked.preservation term out ctx ty

/-- The argument is open. A beta step crosses the inner binder. -/
def redex (b : Tp) : Tm := .app (.abs .base (.abs b (.var 1))) (.var 0)

theorem openBeta (b : Tp) : Typed [.base] (.abs b (.var 1)) (.arr b .base) := by
  have before : Typed [.base] (redex b) (.arr b .base) :=
    .application (.abstraction (.abstraction (.variableAt rfl))) (.variableAt rfl)
  have reduce : Step (redex b) (.abs b (.var 1)) :=
    Step.beta (a := .base) (t := .abs b (.var 1)) (x := .var 0)
  exact preservation _ _ _ _ before reduce

theorem noCapture (b : Tp) (different : b ≠ .base) :
    ¬ Typed [.base] (.abs b (.var 0)) (.arr b .base) := by
  intro wrong
  have inside := (arrowInv _ _ _ _ _ wrong).2
  exact different (Option.some.inj (varInv _ _ _ inside))

run_meta Svr.audit [``substitution, ``preservation, ``openBeta, ``noCapture]
#print axioms preservation
#print axioms Checked.preservation.complete
#print axioms Checked.preservation.accounted

end LambdaBook
