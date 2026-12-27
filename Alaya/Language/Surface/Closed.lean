import Alaya.Language.Surface.Module

/-! Canonical evidence for one completely explicit program. Derive every
certificate from the fixed author input independently of the evidence file.
The ordinary source reader and verifier still check the supplied text. -/
namespace Alaya.Evidence.Surface
open Alaya.Language

/-- One program in a fixed environment, with no provisional imports.
This is a printer input. Only replay can install a theorem. -/
def closedAnswers (i : Input) (book : Book) : Except String (List Answer) :=
  match book.programs with
  | [p] => do
    let tree ← plan i p
    let _ ← Intent.align (Intent.registry i p) p tree.jobs
    tree.explicitAnswers i.basis.env
  | _ => .error "closed source: expected exactly one program"

/-- Canonical source generated from Proof IR alone. No intermediate
serialization and no table of solver replies enter this function. -/
def closedSource (i : Input) (ir : String) : Except String String := do
  let book ← (Lean.Json.parse ir).bind Codec.book
  return source (← closedAnswers i book)

def closedReplay (i : Input) (book : Book) (text : String) (name : Lean.Name) :
    Except String (Lean.MetaM CheckedModule) :=
  (closedAnswers i book).bind fun xs =>
    if source xs = text then replay i book text name
    else .error "closed source: supplied text differs from the author program"

def checkClosed (i : Input) (ir text : String) (name : Lean.Name) : Lean.MetaM CheckedModule := do
  let book ← readBook ir
  match closedReplay i book text name with
  | .error msg => throwError "{msg}"
  | .ok act => act

end Alaya.Evidence.Surface
