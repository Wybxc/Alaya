import Alaya.Language.Checking.Module
import Svr.Validation.Stlc.Profile
import Svr.DependencyAudit

/-! Both judgments are independently reconstructed from the explicit
Rust program alone. Use the explicit cast providers in this comparison. -/
namespace TypingBook
open Alaya.Language Svr.Stlc

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

run_meta do
  let checked ← explicitBook {basis := Registry.profile}
    (include_str "program.json") `TypingBook.Checked
  unless checked.exports.length == 2 do throwError "missing explicit typing proof"

theorem substitution (term : Tm) (src dst : Ctx) (σ : Sub) (ty : Tp) :
    Typed src term ty → Env src dst σ → Typed dst (sub σ term) ty :=
  Checked.substitution term src dst σ ty

theorem preservation (term out : Tm) (ctx : Ctx) (ty : Tp) :
    Typed ctx term ty → Step term out → Typed ctx out ty :=
  Checked.preservation term out ctx ty

run_meta do
  Svr.DependencyAudit.check [``preservation]
    [``Checked.substitution, ``castTm, ``castTp] []

run_meta Alaya.Language.audit [``substitution, ``preservation,
  ``Checked.substitution.complete, ``Checked.preservation.complete,
  ``Checked.substitution.accounted, ``Checked.preservation.accounted]
#print axioms substitution
#print axioms preservation

end TypingBook
