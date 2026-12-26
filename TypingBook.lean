import Svr.Proof.Module
import Svr.Stlc.Profile

/-! Both judgments are independently reconstructed from the explicit
Rust program alone. Neither proof imports the legacy LambdaBook. -/
namespace TypingBook
open Svr.Proofs Svr.Stlc

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

run_meta do
  let checked ← explicitBook {basis := Registry.profile}
    (include_str "proofs/typing/program.json") `TypingBook.Checked
  unless checked.exports.length == 2 do throwError "missing explicit typing proof"

theorem substitution (term : Tm) (src dst : Ctx) (σ : Sub) (ty : Tp) :
    Typed src term ty → Env src dst σ → Typed dst (sub σ term) ty :=
  Checked.substitution term src dst σ ty

theorem preservation (term out : Tm) (ctx : Ctx) (ty : Tp) :
    Typed ctx term ty → Step term out → Typed ctx out ty :=
  Checked.preservation term out ctx ty

/-- The free variable survives beta reduction underneath another binder. -/
theorem underBinder (a : Tp) : Typed [.base] (.abs a (.var 1)) (.arr a .base) := by
  apply preservation (.app (.abs .base (.abs a (.var 1))) (.var 0))
  · exact .application (.abstraction (.abstraction (.variableAt rfl))) (.variableAt rfl)
  · exact Step.beta (a := .base) (t := .abs a (.var 1)) (x := .var 0)

run_meta Svr.audit [``substitution, ``preservation, ``underBinder,
  ``Checked.substitution.complete, ``Checked.preservation.complete,
  ``Checked.substitution.accounted, ``Checked.preservation.accounted]
#print axioms substitution
#print axioms preservation
#print axioms underBinder

end TypingBook
