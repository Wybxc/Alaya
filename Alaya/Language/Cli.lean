import Alaya.Language.Runner
import Alaya.Language.Linking.Archive
import Alaya.Language.Surface.Driver
import Alaya.Language.Surface.ModuleClosed

/-! The host selects an interpreted basis and the Lean imports needed by
its theorems. Neither is supplied by a proof file or a solver. -/
namespace Alaya.Language.Cli
open Lean

private def checkFile (kernel : KernelCheck)
    (defaultInput : Input) (spec file : String) (tail : List String) : IO (Except String Json) := do
  let lowered ← match tail with
    | [] => pure none
    | [ir] => some <$> IO.FS.readFile ir
    | _ => return .error "expected at most one Rust lowering"
  let declaration ← IO.FS.readFile spec
  let text ← IO.FS.readFile file
  kernel file do
    Rust.checkFunction defaultInput declaration text lowered `Alaya.Fixed

def execute (kernel : KernelCheck) (defaultInput : Input) : List String → IO (Except String Json)
  | ["catalog"] => return .ok (Codec.basis defaultInput.basis)
  | ["check-archive", file] => do
    let data ← IO.FS.readFile file
    kernel file (Archive.replay defaultInput.basis data)
  | ["plan-archive", file] => do
    let data ← IO.FS.readFile file
    return Archive.prepare defaultInput.basis data
  | ["check-derivation", spec, certificate] => do
    let declaration ← IO.FS.readFile spec
    let data ← IO.FS.readFile certificate
    kernel certificate do
      Rust.original defaultInput declaration data `Alaya.Fixed.judgment
  | ["write-function", spec, certificate] => do
    return Rust.writeFunction (← IO.FS.readFile spec) (← IO.FS.readFile certificate)
  | "check-function" :: spec :: file :: tail =>
    checkFile kernel defaultInput spec file tail
  | ["quote", file] => do
    let answers := (Json.parse (← IO.FS.readFile file)).bind Codec.answers
    return answers.map fun xs => Alaya.Evidence.Codec.expressions (Answers.quoteAll xs)
  | ["closed-source", "--module", file] => do
    let ir ← IO.FS.readFile file
    return (Alaya.Evidence.Surface.moduleSource defaultInput ir `Alaya.Verified).map Json.str
  | ["closed-source", file] => do
    let ir ← IO.FS.readFile file
    return (Alaya.Evidence.Surface.closedSource defaultInput ir).map Json.str
  | ["source", file] => do
    let answers := (Json.parse (← IO.FS.readFile file)).bind Codec.answers
    return answers.map fun xs => .str (Alaya.Evidence.Surface.source xs)
  | ["read-source", file] => do
    return (Alaya.Evidence.Surface.recover (← IO.FS.readFile file)).map fun (terms,_) =>
      Alaya.Evidence.Codec.expressions terms
  | ["elaborate", file] => do
    return ((Answers.parse (← IO.FS.readFile file)).bind Answers.close).map Answers.encode
  | ["plan", file] => do
    return (Json.parse (← IO.FS.readFile file)).bind Codec.book |>.bind (requests defaultInput)
  | ["check-closed", "--module", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    kernel file do
      return (← Alaya.Evidence.Surface.checkModule defaultInput ir data `Alaya.Verified).report
  | ["check-closed", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    kernel file do
      return (← Alaya.Evidence.Surface.checkClosed defaultInput ir data `Alaya.Verified).report
  | ["check-source", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    kernel file do
      return (← Alaya.Evidence.Surface.checkSource defaultInput ir data `Alaya.Verified).report
  | ["check-expressions", file, expressions] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile expressions
    kernel file do
      return (← Answers.fromExpressions defaultInput ir data `Alaya.Verified).report
  | ["check", "--no-search", file] => do
    let ir ← IO.FS.readFile file
    kernel file do
      return (← explicitBook defaultInput ir `Alaya.Verified).report
  | ["check", file, evidence] => do
    let ir ← IO.FS.readFile file
    let data ← IO.FS.readFile evidence
    kernel file do
      return (← fromWire defaultInput ir data `Alaya.Verified).report
  | _ => return .error ("usage: alaya-proof [--without RULE]... [--definitions FILE] catalog | (plan-archive|check-archive) FILE | plan IR | (quote|source) EVIDENCE | " ++
      "closed-source [--module] IR | read-source FILE | elaborate EXPRESSIONS | check-source IR FILE | " ++
      "check-closed [--module] IR FILE | " ++
      "check-expressions IR EXPRESSIONS | check --no-search IR | check IR EVIDENCE | " ++
      "(check-derivation|write-function) SPEC CERTIFICATE | " ++
      "check-function SPEC SOURCE.rs [IR]")

private def exclusions : List String → List String × List String
  | "--without" :: id :: args =>
    let (ids, rest) := exclusions args
    (id :: ids, rest)
  | args => ([], args)

def run (profile : Basis) (importsForReplay : Input → Array Import)
    (args : List String) : IO UInt32 := do
  let (ids, args) := exclusions args
  for id in ids do
    unless profile.env.rules.any (·.id == id) do
      return ← report (.error s!"unknown rule to remove: {id}")
  let basis := profile.excluding ids
  let (definitions, args) ← match args with
    | "--definitions" :: file :: rest => do
      unless rest.head? == some "plan" || rest.head? == some "check" do
        return ← report (.error "--definitions requires plan or check")
      let decoded := (Json.parse (← IO.FS.readFile file)).bind
        (Codec.many Alaya.Proof.Protocol.decodeDefinition)
      let .ok defs := decoded | return ← report (.error "invalid mathematical definitions")
      -- Definitions extend the expression signature only. In particular,
      -- a producer cannot add theorems or change the allowed rules here.
      let checked := (ValidRegistry.ofLibrary basis.env.base).bind (Alaya.Proof.extend · defs)
      if let .error e := checked then
        return ← report (.error s!"invalid mathematical definitions: {Wire.diagnostic e}")
      pure (defs, rest)
    | rest => pure ([], rest)
  let input : Input := {basis, definitions}
  match ← execute (inKernel (importsForReplay input)) input args with
  | .ok (.str source) => IO.print source; return 0
  | result => report result

/-- A project supplies its own type and theorem interpretation. Each
entry has a fixed set of imports, selected before reading proof data. -/
def library (basis : Basis) (modules : Array Name) : List String → IO UInt32 :=
  run basis (fun _ => #[{module := `Alaya.Language.Checking.Module}] ++
    modules.map fun name => {module := name})

/-- Optional registry for projects with several independent proof libraries. -/
def select (handler : Basis → Array Name → List String → IO UInt32)
    (entries : List (String × Basis × Array Name)) : List String → IO UInt32
  | "--profile" :: key :: args =>
    match entries.filter (·.1 == key) with
    | [(_, basis, modules)] => handler basis modules args
    | _ => report (.error s!"unknown or ambiguous logic profile: {key}")
  | args => handler Standard.profile #[] args

def libraries := select library

end Alaya.Language.Cli
