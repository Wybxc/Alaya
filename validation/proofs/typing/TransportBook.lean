import Alaya.Language.Checking.Module
import Svr.Validation.Stlc.Profile
import Svr.DependencyAudit

/-! Rebuild the typing judgments with application congruence and
propositional transport. The two convenience lemmas are absent from
the verifier's profile, even for substitution. -/
namespace TransportBook
open Alaya.Language Svr.Stlc

set_option maxRecDepth 32768
set_option maxHeartbeats 96000000

run_meta do
  let basis := ((Registry.profile.without "Typing.cast_term").without
    "Typing.cast_type").without "Eq.trans"
  let checked ← explicitBook {basis}
    (include_str "transport.json") `TransportBook.Checked
  unless checked.exports.length == 2 do throwError "missing typing proof"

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

theorem noCapture (b : Tp) (different : b ≠ .base) :
    ¬ Typed [.base] (.abs b (.var 0)) (.arr b .base) := by
  intro wrong
  have inside := (arrowInv _ _ _ _ _ wrong).2
  exact different (Option.some.inj (varInv _ _ _ inside))

-- This checks references in installed types and proof terms, including
-- helpers. Removing a rule from the catalog would miss a transitive use.
run_meta do
  Svr.DependencyAudit.check [``substitution]
    [``Eq.mpr, ``congr, ``subAbs, ``liftEnv] [``castTm, ``castTp]
  Svr.DependencyAudit.check [``preservation]
    [``Checked.substitution, ``appCases, ``singletonEnv] [``castTm, ``castTp]

run_meta Alaya.Language.audit [``noCapture, ``underBinder, ``substitution, ``preservation,
  ``Checked.substitution.complete, ``Checked.preservation.complete,
  ``Checked.substitution.accounted, ``Checked.preservation.accounted]
#print axioms substitution
#print axioms preservation

end TransportBook
