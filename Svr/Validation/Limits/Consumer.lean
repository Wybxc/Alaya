import Svr.Validation.Limits.Client
import Svr.Link.Trace
import Alaya.Language.Surface.ModuleClosed

namespace Svr.Limits
open Alaya Alaya.Proof Alaya.Language Svr.Link Lean

/-- Synchronously validate a native specialization against the kernel.
Only the verifier supplies these expressions. -/
def publish (name : Name) (type value : Expr) : MetaM Unit := do
  let decl := Declaration.thmDecl {name, levelParams := [], type, value}
  let .ok ready := checkedExtension (← getEnv) (← getOptions) decl |
    throwError "link: incompatible native statement {name}"
  setEnv ready
  Alaya.Language.audit [name]

def checkHeader (api : String) (out : Name := `Svr.Limits.LoadedHeader) : MetaM Unit := do
  let saved := mkConst `LimitExports.header
  let current := toExpr api
  publish out (← Meta.mkEq saved current) (← Meta.mkEqRefl current)

def fromPublic (text : String) : Except String (Interface × Revision) := do
  let h ← Interface.decode text
  return (h, ← revision h)

/-- The wire path replays untrusted solver suggestions. The closed path
derives canonical evidence from the whole file and checks this exact text.
Both share the same import checks, trace and universal target. -/
inductive EvidenceInput where
  | suggestions (json : String)
  | closed (text : String)

def directSource (api program : String) : Except String String := do
  let (h, _) ← fromPublic api
  Alaya.Evidence.Surface.moduleSource (consumer h) program `Svr.Limits.Explicit.Consuming

def verifyClient (api program source crate : String) (e : EvidenceInput) : MetaM Json := do
  let (h, v) ← match fromPublic api with
    | .ok info => pure info
    | .error e => throwError "{e}"
  unless source == Client.code.render && crate == Client.root do
    throwError "source: different client or crate root"
  let dest := match e with
    | .suggestions _ => `Svr.Limits
    | .closed _ => `Svr.Limits.Explicit
  checkHeader api (dest ++ `LoadedHeader)
  h.checkImports profile exported (dest ++ `Imports)
  let .ok book := (Json.parse program).bind Codec.book | throwError "client: malformed program"
  let [p] := book.programs.filter (·.law.id == "consumer_laws::three")
    | throwError "client: missing three"
  let runtime ← match Trace.generalize (consumer h) (runtimeLaws v) p Client.code.trace (.var 0) with
    | .error e => throwError "{e}"
    | .ok law => pure law
  let installation := dest ++ `Consuming
  let result ← match e with
    | .suggestions text => fromWire (consumer h) program text installation
    | .closed text => Alaya.Evidence.Surface.checkModule (consumer h) program text installation
  let universal := dest ++ `Universal
  Trace.strengthen (consumer h) p runtime (installation ++ `three) universal
  let wp := dest ++ `ClientWP
  publish wp (mkApp (mkConst ``Client.WP) (toExpr v))
    (mkApp2 (mkConst ``Client.combined) (toExpr v) (mkConst universal))
  let deps ← collectAxioms wp
  return result.report.setObjVal! "wp_axioms" (toJson (deps.toList.map Name.toString))

def clientWP (api program evidence source crate : String) : MetaM Json :=
  verifyClient api program source crate (.suggestions evidence)

def closedWP (api program text source crate : String) : MetaM Json :=
  verifyClient api program source crate (.closed text)

end Svr.Limits
