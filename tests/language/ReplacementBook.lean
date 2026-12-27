import Alaya.Language.Metatheory.Editing.Replacement

/-! A real edit inside a block after opening a logical package. The two
sources use identical positions outside the block. -/
namespace ReplacementBook
open Lean Alaya Alaya.Language
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Freeze only data. All the equalities comparing it with the installed
judgments must still reduce in the kernel. -/
private def saveData {α : Type} [ToExpr α] (name : Name) (v : α) : MetaM Unit :=
  addDecl (.defnDecl {
    name, type := toTypeExpr α, value := toExpr v,
    levelParams := [], hints := .abbrev, safety := .safe})

structure ContextData where
  atLaw : Site
  signature : Law
  boundary : Site
  ids : List String
  unpack : Site
  name : String
  package : Raw
  given : Hint
  atBlock : Site
  blockLaw : Law
  consumer : Code
  usage : Hint
  deriving ToExpr

def ContextData.plug (a : ContextData) (body : Code) : Code :=
  .restrict a.boundary a.ids (.unpack a.unpack a.name a.package a.given
    (.subproof a.atBlock a.blockLaw body a.consumer))

def ContextData.program (a : ContextData) (body : Code) : Program :=
  ⟨a.atLaw,a.signature,a.plug body⟩

private def inspect (text : String) : MetaM (Program × ContextData × Code × Plan) := do
  let [p] := (← readBook text).programs | throwError "expected one function"
  let .restrict s ids (.unpack q n pkg h (.subproof t d b rest)) := p.code
    | throwError "the package or block moved"
  let [usage] := rest.users d.id | throwError "expected one consumer"
  let .ok tree := plan {basis := Standard.profile} p | throwError "bad replacement plan"
  return (p, ⟨p.site,p.law,s,ids,q,n,pkg,h,t,d,rest,usage⟩, b, tree)

run_meta do
  let one := include_str "replacement/inline.json"
  let two := include_str "replacement/named.json"
  let input : Input := {basis := Standard.profile}
  let (p, layout, old, before) ← inspect one
  let (q, _, new, after) ← inspect two
  let _ ← explicitBook input one `ReplacementBook.Inline
  let _ ← explicitBook input two `ReplacementBook.Named
  saveData `ReplacementBook.layout layout
  saveData `ReplacementBook.inlineBlock old
  saveData `ReplacementBook.namedBlock new
  saveData `ReplacementBook.original p
  saveData `ReplacementBook.updated q
  saveData `ReplacementBook.library (Intent.registry input p)
  saveData `ReplacementBook.newLibrary (Intent.registry input q)
  saveData `ReplacementBook.oldJobs before.jobs.toList
  saveData `ReplacementBook.oldRoot before.claim
  let [_,hs,ht,_,_] := after.jobs.toList | throwError "lost an inner task"
  saveData `ReplacementBook.added [hs,ht]

theorem same_interface :
    original = layout.program inlineBlock ∧ updated = layout.program namedBlock ∧
    newLibrary = library := by exact ⟨rfl,rfl,rfl⟩

theorem compose (A : Type) (r s t : A → Prop) (found : ∃ x, r x)
    (first : ∀ x, r x → s x) (second : ∀ x, s x → t x) :
    ∃ x, t x :=
  Named.compose A r s t found first second

namespace Argument
open Alaya.Language.Intent

noncomputable def header : Context := {path := layout.signature.id, params := layout.signature.params}

noncomputable def opened : Context := {
  header.bind (layout.signature.args.map Prod.snd) with
  goal := layout.signature.goal, witness := true, facts := layout.signature.requires.reverse}

noncomputable def visible : Context := opened.restrict {usingOnly := some layout.ids}

noncomputable def predicate : Raw := .app (.var 3) (.var 0)

noncomputable def underWitness : Context :=
  let scope := visible.bind [.param 0]
  {scope with facts := (layout.name,predicate) :: scope.facts}.afterEvidence.down "next"

noncomputable def localReader : Reader Code :=
  enter (walk library 2045) ((underWitness.afterEvidence.restrict layout.usage).down
    layout.blockLaw.id) layout.blockLaw

/-- Reconstruct this particular position from the actual lexical
introductions. No theorem about a generic list split is assumed here. -/
theorem focused : Frame (schedule library) (fun c => layout.program c) localReader := by
  have introLaw := Frame.ordinary library 2048 header layout.signature rfl opened rfl
  have mask := Frame.underPolicy library 2047 opened none layout.boundary layout.ids
  have package := Frame.afterPackage library 2046 visible none layout.unpack layout.name
    layout.package layout.package predicate (.param 0) layout.given rfl rfl rfl
  have block := Frame.argument library 2045 underWitness none layout.atBlock
    layout.blockLaw layout.consumer layout.usage rfl
  exact Frame.program library layout.atLaw layout.signature (plug := layout.plug)
    rfl (fun _ => rfl) (introLaw.trans (mask.trans (package.trans block)))

end Argument

/-- The closed answers below witness reduction of the real Refine.work.
They are never input to either invocation of explicitBook. -/
private def answer (xs : List Proof.Inference) : Proof.Certificate :=
  {steps := (xs.map fun x => ⟨0,x⟩).toArray, conclusion := xs.length-1}

abbrev Closed := ClosedLeaf Standard.profile.env

theorem old_closed : ∀ o ∈ oldJobs, Closed o := by
  intro o mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨answer [.hyp 2], rfl, rfl⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨answer [.hyp 1, .specialize 0 [.var 0], .hyp 2, .specialize 2 [.var 0],
      .hyp 0, .apply 3 4, .apply 1 5], rfl, rfl⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨answer [.hyp 4], rfl, rfl⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨answer [.hyp 0], rfl, rfl⟩
  · contradiction

theorem added_closed : ∀ o ∈ added, Closed o := by
  intro o mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨answer [.hyp 2, .specialize 0 [.var 0], .hyp 0, .apply 1 2], rfl, rfl⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨answer [.hyp 2, .specialize 0 [.var 0], .hyp 0, .apply 1 2], rfl, rfl⟩
  · contradiction

/-- Use only the two new leaf judgments for the edited part, together
with the old account. The new assembly is checked separately by explicitBook.
The root here is the original semantic judgment. -/
theorem recombine :
    ∃ before previous after : List Obligation,
      oldJobs = before ++ previous ++ after ∧
      Argument.localReader inlineBlock = .ok (previous.map Intent.Requirement.ofJob) ∧
      Accounted Standard.profile.env.base library updated oldRoot (before ++ added ++ after) ∧
      CheckedJobs Standard.profile.env.base Closed (before ++ added ++ after) := by
  have prior : Accounted Standard.profile.env.base library
      (layout.program inlineBlock) oldRoot oldJobs := Inline.compose.accounted
  have localCheck : CheckedJobs Standard.profile.env.base Closed added := by
    have goals : Covered Standard.profile.env.base (added.map Obligation.claim) :=
      ⟨Named.compose.requirement1.judgment, Named.compose.requirement2.judgment, trivial⟩
    exact fun _ mem => ⟨(covered_iff _ _).mp goals _ (List.mem_map.mpr ⟨_,mem,rfl⟩), added_closed _ mem⟩
  obtain ⟨left, mid, right, parts, old, changeBody⟩ := Accounted.replace
    (plug := layout.plug) (old := inlineBlock) (evidence := Closed)
    prior old_closed Argument.focused
  exact ⟨left,mid,right,parts,old,changeBody namedBlock added rfl localCheck⟩

run_meta Alaya.Language.audit [``old_closed, ``added_closed, ``same_interface, ``Argument.focused, ``recombine, ``compose,
  ``Inline.compose.accounted, ``Named.compose.accounted]

end ReplacementBook
