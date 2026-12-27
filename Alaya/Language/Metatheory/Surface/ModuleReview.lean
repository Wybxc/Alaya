import Alaya.Language.Metatheory.Surface.ClosedReview
import Alaya.Language.Metatheory.Publication
import Alaya.Language.Surface.ModuleClosed

/-! Multi-declaration printing and checking. The induction follows
the actual rules installed by the verifier. In particular, a private
helper's proof appears before the proofs of its callers. -/
namespace Alaya.Evidence.Surface
open Alaya Alaya.Proof Alaya.Proof.Acceptance Alaya.Language Alaya.Language.Review
open Lean (MetaM Name)

/-- Partition the flat evidence back into consecutive program segments.
Each program has a real plan, checks all original author expressions
and passes precisely its root rule to the following program. -/
inductive FileProof (s : Session) (out : Name) :
    Input → List Program → List Review.Binding → List Answer → Prop
  | nil (i) : FileProof s out i [] [] []
  | cons {i p ps t segment later rest}
      (planned : plan i p = .ok t)
      (aligned : ∃ jobs, Intent.align (Intent.registry i p) p t.jobs = .ok jobs)
      (assigned : t.explicitAnswers i.basis.env = .ok segment)
      (checked : ∀ j ∈ t.jobs.toList, CheckedJob s i.basis.env j)
      (tail : FileProof s out (i.extend p.law (ruleOf t (theoremName out p))) ps later rest) :
      FileProof s out i (p :: ps) ((p.law, ruleOf t (theoremName out p)) :: later) (segment ++ rest)

variable {s : Session} {w w' : World} {i : Input} {out : Name}
    {book : Book} {result : CheckedModule} {all : List Review.Binding}
    {ps : List Program} {xs submitted : List Answer} {text ir : String}

theorem FileProof.printed (proof : FileProof s out i ps all xs) :
    moduleAnswers out i ps = .ok xs := by
  induction proof with
  | nil => rfl
  | cons planned aligned assigned _ _ ih =>
    obtain ⟨_, matchOk⟩ := aligned
    simp only [moduleAnswers, planned, matchOk, assigned, ih, Bind.bind, Except.bind]
    rfl

theorem FileProof.compiled (proof : FileProof s out i ps all xs) :
    ∀ a ∈ xs, Answers.Compiled a.evidence := by
  induction proof with
  | nil => simp
  | cons _ _ assigned checked _ ih =>
    intro a mem
    rcases List.mem_append.mp mem with h | h
    · exact compiled_fixed (explicit_answers assigned) checked a h
    · exact ih a h

theorem explicit_file (steps : Sequence s none out i ps all) :
    ∃ xs, FileProof s out i ps all xs := by
  induction steps with
  | nil => exact ⟨[], .nil _⟩
  | cons ready ran _ ih =>
    obtain ⟨planned, aligned, checked⟩ := reviewed ready ran
    obtain ⟨segment, assigned⟩ := allFixed checked
    obtain ⟨rest, later⟩ := ih
    cases review_rule ready ran
    exact ⟨segment ++ rest, .cons planned aligned assigned checked later⟩

theorem submitted_file (steps : Sequence s (some submitted) out i ps all)
    (generated : moduleAnswers out i ps = .ok xs) :
    FileProof s out i ps all xs := by
  induction steps generalizing xs with
  | nil =>
    cases generated
    exact .nil _
  | cons ready ran _ ih =>
    obtain ⟨planned, aligned, mixedChecks⟩ := mixed ready ran
    rw [moduleAnswers] at generated
    obtain ⟨_, again, more⟩ := bindOk generated
    cases Except.ok.inj (again.symm.trans planned)
    obtain ⟨_, _, more⟩ := bindOk more
    obtain ⟨_, fixed, more⟩ := bindOk more
    obtain ⟨_, next, done⟩ := bindOk more
    cases done
    have checked := fixedChecks (explicit_answers fixed) mixedChecks
    cases review_rule ready ran
    exact .cons planned aligned fixed checked (ih next)

/-- Source-order coverage of any program with the actual fixed segment
in planner order. The equations for both prefixes keep the surrounding
rules and evidence attached to the selected program. -/
theorem FileProof.focus {before after : List Program} {p : Program}
    (proof : FileProof s out i (before ++ p :: after) all xs) :
    ∃ past tree later left segment right,
      all = past ++ (p.law, ruleOf tree (theoremName out p)) :: later ∧
      xs = left ++ segment ++ right ∧ FileProof s out i before past left ∧
      plan (current i past) p = .ok tree ∧
      Fixed (current i past).basis.env tree.jobs.toList segment ∧
      Covers (current i past) p tree (CheckedJob s (current i past).basis.env) ∧
      FileProof s out ((current i past).extend p.law (ruleOf tree (theoremName out p)))
        after later right := by
  induction before generalizing i all xs with
  | nil =>
    rw [List.nil_append] at proof
    cases proof with
    | cons planned alignment assigned checked tail =>
      exact ⟨[], _, _, [], _, _, rfl, rfl, .nil _, planned, explicit_answers assigned,
        source_via alignment checked, tail⟩
  | cons q qs ih =>
    rw [List.cons_append] at proof
    cases proof with
    | @cons _ _ _ t head _ _ planned alignment assigned checked tail =>
      obtain ⟨past, tree, later, left, segment, right, rfl, rfl, prev, next, made, covered, more⟩ :=
        ih tail
      refine ⟨(q.law, ruleOf t (theoremName out q)) :: past, tree, later, head ++ left, segment,
        right, rfl, ?_, .cons planned alignment assigned checked prev, next, made, covered, more⟩
      simp only [List.append_assoc]

/-- Actual publication and coverage plus the exact source and replay
action. Both printing and reading use the same chosen destination. -/
def Printed (s : Session) (i : Input) (out : Name) (book : Book) (result : CheckedModule)
    (ir text : String) (xs : List Answer) : Prop :=
  (Lean.Json.parse ir).bind Codec.book = .ok book ∧
  (∃ all, FileProof s out i book.programs all xs ∧
    result.exports = all.filter (fun e => book.exports.contains e.1.id)) ∧
  text = source xs ∧ moduleSource i ir out = .ok text ∧
  recover text = .ok (Answers.quoteAll xs, xs) ∧
  moduleReplay i book text out = .ok (checkBook i book xs out)

private theorem print_verified
    (read : (Lean.Json.parse ir).bind Codec.book = .ok book)
    (proof : FileProof s out i book.programs all xs)
    (emitted : result.exports = all.filter (fun e => book.exports.contains e.1.id)) :
    Printed s i out book result ir (source xs) xs := by
  have valid := proof.compiled
  refine ⟨read, ⟨all, proof, emitted⟩, rfl, ?_, recover_source xs valid, ?_⟩
  · rw [moduleSource, read]
    simp only [proof.printed, Bind.bind, Except.bind]
    rfl
  · simp only [moduleReplay, proof.printed, Except.bind, ↓reduceIte]
    exact same_checker i book xs out valid

/-- No supplied decode, plan, answers, or decisions about search. -/
theorem write_module (run : Runs s (explicitBook i ir out) w result w') :
    ∃ book xs, Printed s i out book result ir (source xs) xs := by
  unfold explicitBook at run
  obtain ⟨book, _, read, check⟩ := bind_ok run
  obtain ⟨_, steps, emitted⟩ := sequence check
  obtain ⟨xs, proof⟩ := explicit_file steps
  exact ⟨book, xs, print_verified (read_ok read) proof emitted⟩

/-- Success on arbitrary input strings forces both the canonical form
and the exact check of the reconstructed derivations. In particular,
no injectivity assumption on the source printer is needed. -/
theorem checked_module (run : Runs s (checkModule i ir text out) w result w') :
    ∃ book xs u, Printed s i out book result ir text xs ∧
      Runs s (checkBook i book xs out) u result w' := by
  unfold checkModule at run
  obtain ⟨book, u, read, body⟩ := bind_ok run
  split at body
  case h_1 => exact (failed body).elim
  rename_i act ready
  unfold moduleReplay at ready
  obtain ⟨xs, assigned, more⟩ := bindOk ready
  split at more
  case isFalse => contradiction
  rename_i same
  subst text
  unfold replay at more
  cases parsed : recover (source xs) with
  | error => rw [parsed] at more; contradiction
  | ok pair =>
    obtain ⟨terms, supplied⟩ := pair
    rw [parsed] at more
    cases more
    obtain ⟨all, steps, emitted⟩ := sequence body
    have proof := submitted_file steps assigned
    have exactRead := recover_source xs proof.compiled
    cases Except.ok.inj (parsed.symm.trans exactRead)
    exact ⟨book, xs, u, print_verified (read_ok read) proof emitted, body⟩

run_meta Alaya.Language.audit [``FileProof.printed, ``FileProof.compiled, ``FileProof.focus,
  ``explicit_file, ``submitted_file, ``write_module, ``checked_module]
#print axioms FileProof.focus
#print axioms write_module
#print axioms checked_module

end Alaya.Evidence.Surface
