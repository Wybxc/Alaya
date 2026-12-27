import Alaya.Language.Metatheory.Book
import Alaya.Language.Surface.Closed

/-! The source produced from an explicitly checked program contains
precisely the derivations of its checked obligations. Conversely, replay
of a locked source certifies every fixed leaf of the supplied program. -/
namespace Alaya.Evidence.Surface
open Alaya Alaya.Proof Alaya.Proof.Acceptance Alaya.Language Alaya.Language.Review
open Lean (MetaM Name)

variable {s : Session} {w w' : World} {i : Input} {out : Name}
    {book : Book} {result : CheckedModule} {env : Proof.Environment}
    {p : Program} {tree : Plan} {xs : List Answer} {text ir : String}

theorem compiled_fixed {jobs} (fixed : Fixed env jobs xs)
    (checked : ∀ j ∈ jobs, CheckedJob s env j) :
    ∀ a ∈ xs, Answers.Compiled a.evidence := by
  induction fixed with
  | nil => simp
  | @cons j d jobs answers made tail ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | more
    · obtain ⟨_, _, _, _, ok⟩ := (checked j List.mem_cons_self).validate made
      obtain ⟨reg, tr, rules, value, _, pass⟩ := validated_compiled ok
      exact ⟨_, reg.resolver, tr, j.claim, rules, value, pass⟩
    · exact ih (fun k h => checked k (List.mem_cons_of_mem _ h)) a more

private theorem assigned {jobs : List Obligation}
    (checked : ∀ j ∈ jobs, CheckedJob s env j) :
    ∃ tasks answers, jobs.mapM (Refine.work env) = .ok tasks ∧
      tasks.mapM Refine.Work.fixedAnswer = .ok answers := by
  induction jobs with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons j jobs ih =>
    obtain ⟨d, _, _, _, _, made, _⟩ := checked j List.mem_cons_self
    unfold FromAuthor at made
    obtain ⟨tasks, answers, prod, close⟩ :=
      ih (fun k h => checked k (List.mem_cons_of_mem _ h))
    refine ⟨.fixed j d :: tasks, ⟨j.path, d⟩ :: answers, ?_, ?_⟩
    · rw [List.mapM_cons, made, prod]
      rfl
    · rw [List.mapM_cons, close]
      rfl

theorem allFixed (checked : ∀ j ∈ tree.jobs.toList, CheckedJob s env j) :
    ∃ xs, tree.explicitAnswers env = .ok xs := by
  obtain ⟨tasks, answers, prod, close⟩ := assigned checked
  refine ⟨answers, ?_⟩
  unfold Plan.explicitAnswers Refine.assignments
  rw [prod]
  exact close

theorem print_closed (head : book.programs = [p])
    (ok : Runs s (verifyBook i book none out) w result w') (name : Name) :
    ∃ tree xs, plan i p = .ok tree ∧ closedAnswers i book = .ok xs ∧
      Fixed i.basis.env tree.jobs.toList xs ∧
      recover (source xs) = .ok (Answers.quoteAll xs, xs) ∧
      closedReplay i book (source xs) name = .ok (checkBook i book xs name) ∧
      Covers i p tree (CheckedJob s i.basis.env) := by
  obtain ⟨t, _, _, _, _, ready, run⟩ := Review.first head ok
  obtain ⟨planned, ⟨_, aligned⟩, checked⟩ := reviewed ready run
  obtain ⟨answers, exactAnswers⟩ := allFixed checked
  have fixed := explicit_answers exactAnswers
  have valid := compiled_fixed fixed checked
  have generated : closedAnswers i book = .ok answers := by
    simp only [closedAnswers, head, planned, aligned, Bind.bind, Except.bind]
    exact exactAnswers
  refine ⟨t, answers, planned, generated, fixed, recover_source answers valid,
    ?_, Review.source ready run⟩
  simp only [closedReplay, generated, Except.bind, ↓reduceIte]
  exact same_checker i book answers name valid


theorem fixedChecks {jobs submitted} (fixed : Fixed env jobs xs)
    (checked : ∀ j ∈ jobs, MixedJob s env submitted j) :
    ∀ j ∈ jobs, CheckedJob s env j := by
  induction fixed with
  | nil => simp
  | @cons j d jobs answers made tail ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | more
    · exact (checked a List.mem_cons_self).fixed made
    · exact ih (fun k h => checked k (List.mem_cons_of_mem _ h)) a more

theorem read_ok (run : Runs s (readBook ir) w book w') :
    (Lean.Json.parse ir).bind Codec.book = .ok book := by
  unfold readBook at run
  split at run
  · rename_i ok
    cases (pure_ok run).1
    exact ok
  · exact (failed run).elim

/-- This is the CLI's print path. The decoded author book is required
to contain a single declaration. Successful no-search verification supplies
the witnesses for planning, compilation and lossless source recovery. -/
theorem write_closed (read : (Lean.Json.parse ir).bind Codec.book = .ok book)
    (one : book.programs = [p])
    (ok : Runs s (explicitBook i ir out) w result w') (name : Name) :
    ∃ tree xs, plan i p = .ok tree ∧
      closedSource i ir = .ok (source xs) ∧ Fixed i.basis.env tree.jobs.toList xs ∧
      recover (source xs) = .ok (Answers.quoteAll xs, xs) ∧
      closedReplay i book (source xs) name = .ok (checkBook i book xs name) ∧
      Covers i p tree (CheckedJob s i.basis.env) := by
  unfold explicitBook at ok
  obtain ⟨b, _, parsed, run⟩ := bind_ok ok
  cases Except.ok.inj ((read_ok parsed).symm.trans read)
  obtain ⟨t, answers, planned, saved, rest⟩ := print_closed one run name
  refine ⟨t, answers, planned, ?_, rest⟩
  rw [closedSource, read]
  simp only [saved, Bind.bind, Except.bind]
  rfl

private theorem specified {act : MetaM CheckedModule}
    (ready : closedReplay i book text out = .ok act) :
    ∃ p tree xs terms ys, book.programs = [p] ∧
      plan i p = .ok tree ∧ closedAnswers i book = .ok xs ∧
      Fixed i.basis.env tree.jobs.toList xs ∧ source xs = text ∧
      recover text = .ok (terms, ys) ∧ act = checkBook i book ys out := by
  unfold closedReplay at ready
  obtain ⟨xs, produced, rest⟩ := bindOk ready
  have saved := produced
  unfold closedAnswers at produced
  split at produced
  case h_2 => contradiction
  rename_i p one
  obtain ⟨tree, planned, more⟩ := bindOk produced
  obtain ⟨_, _, closed⟩ := bindOk more
  split at rest
  case isFalse => contradiction
  rename_i eq
  unfold replay at rest
  cases parsed : recover text with
  | error => rw [parsed] at rest; contradiction
  | ok pair =>
    rcases pair with ⟨terms, ys⟩
    rw [parsed] at rest
    cases rest
    exact ⟨p, tree, xs, terms, ys, one, planned, saved, explicit_answers closed, eq, rfl, rfl⟩

/-- No assumption about a supplied proof compiling, a plan existing or
quotation being injective. Derive the compiler premise from the validations
that occurred during this run. -/
theorem checked_closed (ok : Runs s (checkClosed i ir text out) w result w') :
    ∃ book p tree xs,
      (Lean.Json.parse ir).bind Codec.book = .ok book ∧ book.programs = [p] ∧
      plan i p = .ok tree ∧ closedAnswers i book = .ok xs ∧
      Fixed i.basis.env tree.jobs.toList xs ∧ source xs = text ∧
      closedSource i ir = .ok text ∧ recover text = .ok (Answers.quoteAll xs, xs) ∧
      closedReplay i book text out = .ok (checkBook i book xs out) ∧
      Covers i p tree (CheckedJob s i.basis.env) := by
  unfold checkClosed at ok
  obtain ⟨book, u, read, body⟩ := bind_ok ok
  split at body
  case h_1 => exact (failed body).elim
  rename_i act ready
  obtain ⟨p, tree, xs, terms, ys, one, planned, saved, fixed, eq, parsed, rfl⟩ :=
    specified ready
  obtain ⟨t, _, _, _, _, prepared, run⟩ := Review.first one body
  obtain ⟨same, alignment, mixedChecks⟩ := mixed prepared run
  cases Except.ok.inj (planned.symm.trans same)
  have checked := fixedChecks fixed mixedChecks
  have valid := compiled_fixed fixed checked
  have exactRead := recover_source xs valid
  rw [eq] at exactRead
  cases Except.ok.inj (parsed.symm.trans exactRead)
  refine ⟨book, p, tree, xs, read_ok read, one, planned, saved, fixed, eq,
    ?_, exactRead, ready, source_via alignment checked⟩
  rw [closedSource, read_ok read]
  simp only [saved, Bind.bind, Except.bind, eq]
  rfl

run_meta Alaya.Language.audit [``compiled_fixed, ``allFixed, ``fixedChecks, ``print_closed, ``write_closed, ``checked_closed]
#print axioms write_closed
#print axioms checked_closed

end Alaya.Evidence.Surface
