import Alaya.Language.Mixed

/-! Relate a successful execution of the module verifier to reviews in
source order. Each input contains exactly the rules returned by earlier
successful actions, including those of private helpers. -/
namespace Alaya.Language.Review
open Alaya Alaya.Proof Alaya.Proof.Acceptance
open Lean (MetaM Name)

def theoremName (out : Name) (p : Program) : Name :=
  out ++ Name.mkSimple ((p.law.id.splitOn "::").getLast?.getD p.law.id)

abbrev Binding := Law × Rule

/-- The body may use earlier declarations. No later rule can contribute
to constructing this input. -/
inductive Sequence (s : Session) (submitted : Option (List Answer)) (out : Name) :
    Input → List Program → List Binding → Prop
  | nil (i) : Sequence s submitted out i [] []
  | cons {i p ps tree action u v r answers rest}
      (ready : review i p submitted (theoremName out p) = .ok (tree, action))
      (ran : Runs s action u (r, answers) v)
      (tail : Sequence s submitted out (i.extend p.law r) ps rest) :
      Sequence s submitted out i (p :: ps) ((p.law, r) :: rest)

variable {s : Session} {w w' : World} {i : Input} {out : Name}
    {book : Book} {submitted : Option (List Answer)} {result : CheckedModule}

private abbrev Cursor := List Binding × Array Lean.Json × List Binding

def current (i : Input) (previous : List Binding) : Input :=
  previous.foldl (fun curr e => curr.extend e.1 e.2) i

private def Public (exports : List String) (e : Binding) : Bool := exports.contains e.1.id

private def Step (s : Session) (i : Input) (submitted : Option (List Answer))
    (out : Name) (exports : List String)
    (visit : Program → Cursor → MetaM (ForInStep Cursor)) : Prop :=
  ∀ p c value w w', Runs s (visit p c) w value w' →
    ∃ tree action u v r answers next,
      review (current i c.1) p submitted (theoremName out p) = .ok (tree, action) ∧
      Runs s action u (r, answers) v ∧ value = .yield next ∧
      next.1 = c.1 ++ [(p.law, r)] ∧
      next.2.2.reverse = c.2.2.reverse ++ [(p.law, r)].filter (Public exports)

private theorem traverse {exports : List String} {ps : List Program}
    {visit : Program → Cursor → MetaM (ForInStep Cursor)} {start finish : Cursor}
    (loop : Runs s (forIn ps start visit) w finish w')
    (step : Step s i submitted out exports visit) :
    ∃ all, Sequence s submitted out (current i start.1) ps all ∧
      finish.2.2.reverse = start.2.2.reverse ++ all.filter (Public exports) := by
  induction ps generalizing start w with
  | nil =>
    rw [List.forIn_nil] at loop
    cases (pure_ok loop).1
    exact ⟨[], .nil _, by simp⟩
  | cons p ps ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨value, _, body, more⟩ := bind_ok loop
    obtain ⟨tree, action, u, v, r, answers, next, ready, ran, rfl, added, emitted⟩ :=
      step p start value _ _ body
    obtain ⟨tail, later, produced⟩ := ih (start := next) more
    have context : current i next.1 = (current i start.1).extend p.law r := by
      rw [added, current, List.foldl_append]
      rfl
    rw [context] at later
    refine ⟨(p.law, r) :: tail, .cons ready ran later, ?_⟩
    rw [produced, emitted, List.append_assoc, ← List.filter_append]
    rfl

theorem sequence (run : Runs s (verifyBook i book submitted out) w result w') :
    ∃ all, Sequence s submitted out i book.programs all ∧
      result.exports = all.filter (fun e => book.exports.contains e.1.id) := by
  unfold verifyBook at run
  dsimp only at run
  split at run
  case isFalse =>
    obtain ⟨_, _, err, _⟩ := bind_ok run
    exact (failed err).elim
  obtain ⟨_, _, _, rest⟩ := bind_ok run
  obtain ⟨final, _, loop, done⟩ := bind_ok rest
  cases (pure_ok done).1
  suffices step : ∃ all, Sequence s submitted out i book.programs all ∧
      final.2.2.reverse = ([] : List Binding) ++ all.filter (Public book.exports) from step
  apply traverse (i := i) (out := out) (submitted := submitted) (exports := book.exports) loop
  intro p c value x y body
  dsimp only at body
  split at body
  · rename_i pair ok
    obtain ⟨⟨tree, action⟩, u, selected, continued⟩ := bind_ok body
    cases (pure_ok selected).1
    obtain ⟨⟨r, answers⟩, v, success, reports⟩ := bind_ok continued
    obtain ⟨_, _, _, reports⟩ := bind_ok reports
    obtain ⟨_, _, _, reports⟩ := bind_ok reports
    obtain ⟨_, _, _, reports⟩ := bind_ok reports
    split at reports
    · rename_i pub
      cases (pure_ok reports).1
      exact ⟨tree, action, u, v, r, answers, _, ok, success, rfl, rfl,
        by simp only [List.reverse_cons, List.filter_cons, Public, pub, ↓reduceIte, List.filter_nil]⟩
    · rename_i priv
      cases (pure_ok reports).1
      exact ⟨tree, action, u, v, r, answers, _, ok, success, rfl, rfl,
        by simp only [List.filter_cons, Public, priv, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.append_nil]⟩
  · obtain ⟨_, _, err, _⟩ := bind_ok body
    exact (failed err).elim

variable {ps : List Program} {all : List Binding} {p : Program}
    {before after : List Program}

/-- Both the specification table and the physical rule table grow in
the same order. Neither update inspects an external answer list. -/
theorem current_tables (i : Input) (past : List Binding) :
    (current i past).imports = i.imports ++ past.map Prod.fst ∧
    (current i past).basis.env.rules = i.basis.env.rules ++ past.map Prod.snd := by
  induction past generalizing i with
  | nil => simp [current]
  | cons entry past ih =>
    rw [current, List.foldl_cons]
    have next := ih (i.extend entry.1 entry.2)
    unfold current at next
    rw [next.1, next.2]
    simp [Input.extend]

theorem Sequence.laws (steps : Sequence s submitted out i ps all) :
    all.map Prod.fst = ps.map Program.law := by
  induction steps with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (List.cons _) ih

theorem Sequence.focus (steps : Sequence s submitted out i (before ++ p :: after) all) :
    ∃ past tree action u v r answers later,
      all = past ++ (p.law, r) :: later ∧
      Sequence s submitted out i before past ∧
      review (current i past) p submitted (theoremName out p) = .ok (tree, action) ∧
      Runs s action u (r, answers) v ∧
      Sequence s submitted out ((current i past).extend p.law r) after later := by
  induction before generalizing i all with
  | nil =>
    rw [List.nil_append] at steps
    cases steps with
    | cons ready ran tail =>
      exact ⟨[], _, _, _, _, _, _, _, rfl, .nil _, ready, ran, tail⟩
  | cons q qs ih =>
    rw [List.cons_append] at steps
    cases steps with
    | @cons _ _ _ _ _ _ _ rule _ _ h1 h2 tail =>
      obtain ⟨past, tree, action, u, v, r, answers, later, rfl, prev, ready, ran, more⟩ :=
        ih tail
      exact ⟨(q.law, rule) :: past, tree, action, u, v, r, answers, later, rfl,
        .cons h1 h2 prev, ready, ran, more⟩

/-- A public export can only be the rule of its own reviewed declaration.
Order follows the declarations, even when the export list is reordered. -/
theorem export_laws (run : Runs s (verifyBook i book submitted out) w result w') :
    result.exports.map Prod.fst =
      (book.programs.map Program.law).filter (fun law => book.exports.contains law.id) := by
  obtain ⟨all, steps, emitted⟩ := sequence run
  rw [emitted, ← steps.laws]
  clear steps emitted
  induction all with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.filter_cons, List.map_cons]
    split <;> simp only [List.map_cons, ih]

/-- In a closed file each leaf is fixed. In a mixed file only the
matching program's answers can fill gaps, under the leaf's permissions. -/
def checkedAt (s : Session) (i : Input) (p : Program) :
    Option (List Answer) → Obligation → Prop
  | none => CheckedJob s i.basis.env
  | some xs => MixedJob s i.basis.env (relevant p xs)

theorem Sequence.covers (steps : Sequence s submitted out i (before ++ p :: after) all) :
    ∃ past tree, Sequence s submitted out i before past ∧
      plan (current i past) p = .ok tree ∧
      Covers (current i past) p tree (checkedAt s (current i past) p submitted) := by
  obtain ⟨past, tree, _, _, _, _, _, _, _, previous, ready, ran, _⟩ := steps.focus
  refine ⟨past, tree, previous, ?_⟩
  cases submitted with
  | none => exact ⟨(reviewed ready ran).1, source ready ran⟩
  | some xs => exact ⟨(mixed ready ran).1, mixed_source ready ran⟩

/-- Both the program and the requirement are located by source position.
Each selected, fully specified derivation passed the actual validator,
even in a module that accepted external evidence for other leaves. -/
theorem fixed_in_book (position : book.programs = before ++ p :: after)
    (run : Runs s (verifyBook i book submitted out) w result w') :
    ∃ past, Sequence s submitted out i before past ∧
      ∀ (job : Obligation) (k : Nat) (d : Proof.Certificate),
        job.path = job.claim.name →
        ((Intent.schedule (Intent.registry (current i past) p) p).toOption.bind
          fun reqs => reqs[k]?) = some (Intent.Requirement.ofJob job) →
        Refine.work (current i past).basis.env job = .ok (.fixed job d) →
        ∃ name u v decl, Runs s (validate (current i past).basis.env job.claim d name)
          u (.ok decl) v := by
  obtain ⟨_, steps, _⟩ := sequence run
  rw [position] at steps
  obtain ⟨past, _, _, _, _, _, _, _, _, prev, ready, ran, _⟩ := steps.focus
  exact ⟨past, prev, fun _ _ _ named atJob fixed =>
    fixed_requirement ready ran named atJob fixed⟩

theorem all_source (position : book.programs = before ++ p :: after)
    (run : Runs s (verifyBook i book submitted out) w result w') :
    ∃ past tree, Sequence s submitted out i before past ∧
      plan (current i past) p = .ok tree ∧
      Covers (current i past) p tree (checkedAt s (current i past) p submitted) := by
  obtain ⟨_, steps, _⟩ := sequence run
  rw [position] at steps
  exact steps.covers

run_meta Alaya.Language.audit [``sequence, ``current_tables, ``Sequence.laws, ``Sequence.focus,
  ``export_laws, ``Sequence.covers, ``fixed_in_book, ``all_source]
#print axioms sequence
#print axioms export_laws
#print axioms fixed_in_book
#print axioms all_source

end Alaya.Language.Review
