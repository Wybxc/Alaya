import Alaya.Language.Surface.Closed
import Alaya.Language.Publication

/-! Exact evidence for a whole explicit proof file. During printing,
predict the rule a successful installation would return. This pure pass
never installs a declaration. Replay goes through ordinary checkBook. -/
namespace Alaya.Evidence.Surface
open Alaya.Language Alaya.Language.Review
open Lean (Name MetaM)

def moduleAnswers (out : Name) (i : Input) : List Program → Except String (List Answer)
  | [] => .ok []
  | p :: ps => do
    let tree ← plan i p
    let _ ← Intent.align (Intent.registry i p) p tree.jobs
    let first ← tree.explicitAnswers i.basis.env
    let next := i.extend p.law (ruleOf tree (theoremName out p))
    return first ++ (← moduleAnswers out next ps)

def moduleSource (i : Input) (ir : String) (out : Name) : Except String String := do
  let book ← (Lean.Json.parse ir).bind Codec.book
  return source (← moduleAnswers out i book.programs)

def moduleReplay (i : Input) (book : Book) (text : String) (out : Name) :
    Except String (MetaM CheckedModule) :=
  (moduleAnswers out i book.programs).bind fun xs =>
    if source xs = text then replay i book text out
    else .error "closed source: supplied text differs from the author program"

def checkModule (i : Input) (ir text : String) (out : Name) : MetaM CheckedModule := do
  let book ← readBook ir
  match moduleReplay i book text out with
  | .error msg => throwError "{msg}"
  | .ok act => act

theorem singleton_answers (i : Input) (b : Book) (p : Program) (one : b.programs = [p])
    (out : Name) : moduleAnswers out i b.programs = closedAnswers i b := by
  rw [closedAnswers, one, moduleAnswers]
  dsimp only [Bind.bind, Except.bind]
  cases plan i p with
  | error => rfl
  | ok tree =>
    simp only
    cases Intent.align (Intent.registry i p) p tree.jobs with
    | error => rfl
    | ok =>
      simp only
      cases tree.explicitAnswers i.basis.env with
      | error => rfl
      | ok xs => simp [moduleAnswers]; rfl

theorem singleton_replay (i : Input) (b : Book) (p : Program) (one : b.programs = [p])
    (text : String) (out : Name) :
    moduleReplay i b text out = closedReplay i b text out := by
  rw [moduleReplay, singleton_answers i b p one, closedReplay]

run_meta Alaya.Language.audit [``singleton_answers, ``singleton_replay]
#print axioms singleton_replay

end Alaya.Evidence.Surface
