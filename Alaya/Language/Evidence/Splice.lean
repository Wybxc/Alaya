import Alaya.Language.Evidence.Holes

/-! Fill a hole by hygienic let substitution. The solver never gets a
choice of the surrounding inference. A completed derivation must replay
under precisely the original claim, without extra rule permissions. -/
namespace Alaya.Language.Refine
open Alaya Alaya.Proof Alaya.Evidence

def insert (gap : Binding) (tag : String) (proof : Expression) : Expression :=
  let enter := fun scope => match scope with
    | none => gap.within
    | some id => some (tag ++ id)
  let rename := fun id => if id = proof.result then gap.name else tag ++ id
  let binders := proof.binders.map fun b =>
    {b with name := tag ++ b.name, within := enter b.within}
  let lets := proof.lets.map fun b =>
    {b with name := rename b.name, within := enter b.within, args := b.args.map rename}
  ⟨binders, lets, rename proof.result⟩

theorem insert_result (gap : Binding) (tag : String) (proof : Expression) :
    (insert gap tag proof).result = gap.name := by simp [insert]

def part (answers : List (String × Expression)) (b : Binding) : List Binding :=
  match b.head with
  | .hole _ => ((answers.find? (·.1 == b.name)).map (·.2.lets)).getD []
  | _ => [b]

def splice (e : Expression) (answers : List (String × Expression)) : Expression :=
  {e with
    binders := e.binders ++ answers.flatMap (·.2.binders)
    lets := e.lets.flatMap (part answers)}

/-- The original inferences and their argument names persist in order,
even for subproofs unreachable from the designated result. -/
def explicit (b : Binding) : Bool := match b.head with | .hole _ => false | _ => true

theorem retained (e : Expression) (answers : List (String × Expression)) :
    (e.lets.filter explicit).Sublist (splice e answers).lets ∧
      e.result = (splice e answers).result ∧ e.binders <+: (splice e answers).binders := by
  refine ⟨?_, rfl, ⟨_, rfl⟩⟩
  change (e.lets.filter explicit).Sublist (e.lets.flatMap (part answers))
  induction e.lets with
  | nil => exact .slnil
  | cons b bs ih =>
    by_cases test : explicit b
    · have h : part answers b = [b] := by
        cases h : b.head <;> simp [part, h] <;> simp [explicit, h] at test
      rw [List.filter_cons_of_pos test, List.flatMap_cons, h]
      exact .cons_cons _ ih
    · rw [List.filter_cons_of_neg test, List.flatMap_cons]
      exact ih.trans (List.sublist_append_right _ _)

/-- The only backend input to a hole is an ordinary proof, never an
alternative expression, claim or declaration. -/
def answerAt (answers : List Answer) (id : String) : Lean.MetaM Proof.Certificate := do
  let some a := answers.find? (·.path == id) | throwError "coverage: missing {id}"
  return a.evidence

def Work.complete (env : Proof.Environment) (answers : List Answer) (name : Lean.Name)
    (w : Work) : Lean.MetaM Proof.Certificate := do
  match w with
  | .search job => answerAt answers job.path
  | .fixed job proof =>
    let supplied ← answerAt answers job.path
    unless Protocol.encodeCertificate proof == Protocol.encodeCertificate supplied do
      throwError "evidence: supplied proof differs from authored expression at {job.path}"
    return proof
  | .refine e holes =>
    let mut parts := []
    for gap in holes, i in [:holes.length] do
      let claim := gap.job.claim
      let proposal ← answerAt answers claim.name
      match ← validate env claim proposal (name ++ Lean.Name.mkSimple s!"hole{i}") with
      | .error d => throwError "{claim.name} / {d.phase}: {d.message} (step {repr d.step})"
      | .ok _ => pure ()
      let fragment := insert gap.binding s!"§/gap/{i}/" (quoteProof proposal)
      parts := (gap.binding.name, fragment) :: parts
    match elaborate (splice e parts.reverse) with
    | .error msg => throwError "{msg}"
    | .ok d => return d

def assignments (env : Proof.Environment) (p : Plan) : Except String (List Work) :=
  p.jobs.toList.mapM (work env)

/-- Refuse extra, missing or repeated inputs before processing any of
them. Return one complete certificate for each original obligation. -/
def materialize (env : Proof.Environment) (p : Plan) (answers : List Answer) (out : Lean.Name) :
    Lean.MetaM (List Answer) := do
  let tasks ← match assignments env p with
    | .error msg => throwError "{msg}"
    | .ok tasks => pure tasks
  let expected := (tasks.flatMap Work.requests).map (·.1.path)
  unless expected.Nodup do throwError "coverage: duplicate request"
  unless (answers.map Answer.path).Nodup do throwError "coverage: duplicate answer"
  for a in answers do
    unless expected.contains a.path do throwError "coverage: unexpected {a.path}"
  let mut completed := []
  for w in tasks, job in p.jobs, i in [:p.jobs.size] do
    let d ← w.complete env answers (out ++ Lean.Name.mkSimple s!"requirement{i}")
    completed := Answer.mk job.path d :: completed
  return completed.reverse

run_meta Alaya.Language.audit [``insert_result, ``retained]

end Alaya.Language.Refine
