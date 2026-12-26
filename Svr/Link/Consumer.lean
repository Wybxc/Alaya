import Svr.Link.Client
import Svr.Link.Trace

namespace Svr.Limits
open Alaya Alaya.Proof Svr.Proofs Svr.Link Lean

/-- Synchronously validate a native specialization against the kernel.
Only the verifier supplies these expressions. -/
def publish (name : Name) (type value : Expr) : MetaM Unit := do
  let decl := Declaration.thmDecl {name, levelParams := [], type, value}
  if let .error _ := (← getEnv).toKernelEnv.addDecl (← getOptions) decl then
    throwError "link: incompatible native statement {name}"
  addDecl decl
  Svr.audit [name]

def checkHeader (api : String) : MetaM Unit := do
  let saved := mkConst `LimitExports.header
  let current := toExpr api
  publish `Svr.Limits.LoadedHeader (← Meta.mkEq saved current) (← Meta.mkEqRefl current)

def fromPublic (text : String) : Except String (Interface × Revision) := do
  let h ← Interface.decode text
  return (h, ← revision h)

def clientWP (api program evidence source crate : String) : MetaM Json := do
  let (h, v) ← match fromPublic api with
    | .ok info => pure info
    | .error e => throwError "{e}"
  unless source == Client.code.render && crate == Client.root do
    throwError "source: different client or crate root"
  checkHeader api
  h.checkImports profile exported
  let .ok book := (Json.parse program).bind Codec.book | throwError "client: malformed program"
  let [p] := book.programs.filter (·.law.id == "consumer_laws::three")
    | throwError "client: missing three"
  let runtime ← match Trace.generalize h p Client.code.trace (.var 0) with
    | .error e => throwError "{e}"
    | .ok law => pure law
  let result ← fromWire (consumer h) program evidence `Svr.Limits.Consuming
  Trace.strengthen (consumer h) p runtime `Svr.Limits.Consuming.three `Svr.Limits.Universal
  publish `Svr.Limits.ClientWP (mkApp (mkConst ``Client.WP) (toExpr v))
    (mkConst `Svr.Limits.Universal)
  let deps ← collectAxioms `Svr.Limits.ClientWP
  return result.report.setObjVal! "wp_axioms" (toJson (deps.toList.map Name.toString))

end Svr.Limits
