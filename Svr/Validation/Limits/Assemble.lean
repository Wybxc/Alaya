import Svr.Validation.Limits.Consumer
import Svr.Validation.Limits.Implementation

namespace Svr.Limits
open Lean Svr.Link Alaya.Language

theorem compose {v : Revision} {file crate : String} {p : Implementation.Program}
    (impl : Implementation.Linked v file crate p) (wp : Client.WP v)
    (source dispatch : String) (linked : source = Client.code.render)
    (root : dispatch = Client.root) :
    Client.Correct source dispatch (Implementation.run p) :=
  Client.link wp _ impl.2.2 source dispatch linked root

def verifyProvider (api file crate : String) : MetaM Json := do
  let .ok (_, v) := fromPublic api | throwError "link: bad library interface"
  let p ← match Implementation.parse file with
    | .ok p => pure p
    | .error e => throwError "{e}"
  unless Implementation.root == crate do throwError "source: library dispatch"
  unless Implementation.accepts p do throwError "contract: maximum violated on (1,2) or (2,1)"
  let ty := mkApp4 (mkConst ``Implementation.Linked) (toExpr v) (toExpr file) (toExpr crate) (toExpr p)
  let value := mkAppN (mkConst ``Implementation.correct) #[
    toExpr v, toExpr file, toExpr crate, toExpr p, ← Meta.mkEqRefl (toExpr true),
    ← Meta.mkEqRefl (toExpr file), ← Meta.mkEqRefl (toExpr crate)]
  publish `Svr.Limits.VerifiedProvider ty value
  let deps ← collectAxioms `Svr.Limits.VerifiedProvider
  return Json.mkObj [("ok", true), ("revision", toString (repr v)), ("program", toString (repr p)),
    ("axioms", toJson (deps.toList.map Name.toString))]

/-- Link two checked artifacts against the same live interface. -/
def finish (v : Revision) (p : Implementation.Program) (file crate source dispatch : String)
    (wp provider : Name) (out : Name) : MetaM Unit := do
  let result := mkApp3 (mkConst ``Client.Correct) (toExpr source) (toExpr dispatch)
    (mkApp (mkConst ``Implementation.run) (toExpr p))
  let proof := mkAppN (mkConst ``compose) #[
    toExpr v, toExpr file, toExpr crate, toExpr p, mkConst provider, mkConst wp,
    toExpr source, toExpr dispatch, ← Meta.mkEqRefl (toExpr source), ← Meta.mkEqRefl (toExpr dispatch)]
  publish out result proof

run_meta Alaya.Language.audit [``compose]

end Svr.Limits
