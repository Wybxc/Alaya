import Alaya.Evidence.Acceptance
import Alaya.Language.Metatheory.Requests

/-! Follow mixed proofs from the planner to the checks of the individual
gaps and of the original judgments. No assumption about the solver. -/

namespace Alaya.Language.Review
open Alaya Alaya.Proof Alaya.Proof.Acceptance Alaya.Evidence
open Lean (MetaM Name)
open Refine

variable {s : Session} {w w' : World} {env : Proof.Environment} {out : Name}
    {job : Obligation} {d : Proof.Certificate} {submitted : List Answer}

def Supplied (submitted : List Answer) (id : String) (d : Proof.Certificate) : Prop :=
  (submitted.find? (·.path == id)) = some ⟨id, d⟩

theorem supplied {id : String} (ok : Runs s (answerAt submitted id) w d w') :
    Supplied submitted id d := by
  unfold answerAt at ok
  split at ok
  · rename_i a h
    obtain ⟨rfl, _⟩ := pure_ok ok
    have path : a.path = id := by simpa using List.find?_some h
    unfold Supplied
    rw [h, ← path]
  · exact (failed ok).elim

abbrev Fragment := String × Expression

def fragment (i : Nat) (gap : Hole) (d : Proof.Certificate) : Fragment :=
  (gap.binding.name, insert gap.binding s!"§/gap/{i}/" (quoteProof d))

/-- At each gap record the *submitted* certificate for its exact claim,
its own validation and the actual fragment inserted into the author's proof. -/
inductive Fragments (s : Session) (env : Proof.Environment) (submitted : List Answer) :
    Nat → List Hole → List Fragment → Prop
  | nil {i} : Fragments s env submitted i [] []
  | cons {i gap gaps parts d name u v decl}
      (given : Supplied submitted gap.job.claim.name d)
      (checked : Runs s (validate env gap.job.claim d name) u (.ok decl) v)
      (rest : Fragments s env submitted (i+1) gaps parts) :
      Fragments s env submitted i (gap :: gaps) (fragment i gap d :: parts)

private theorem fixed {other : Obligation} {written : Proof.Certificate}
    (ok : Runs s (Work.complete env submitted out (.fixed other written)) w d w') :
    d = written := by
  unfold Work.complete at ok
  dsimp only at ok
  obtain ⟨_, _, _, rest⟩ := bind_ok ok
  split at rest
  · exact (pure_ok rest).1.symm
  · obtain ⟨_, _, err, _⟩ := bind_ok rest
    exact (failed err).elim

private abbrev GapState := List Fragment × Std.Legacy.Range

private theorem eachGap {gaps : List Hole} {parts : List Fragment} {i stop : Nat}
    {f : Hole → GapState → MetaM (ForInStep GapState)} {last : GapState}
    (length : i + gaps.length = stop)
    (run : Runs s (forIn gaps (parts, [i:stop]) f) w last w')
    (step : ∀ (gap : Hole) parts i u v next,
      i < stop → Runs s (f gap (parts, [i:stop])) u next v →
      ∃ d name x y decl, Supplied submitted gap.job.claim.name d ∧
        Runs s (validate env gap.job.claim d name) x (.ok decl) y ∧
        next = .yield (fragment i gap d :: parts, [i+1:stop])) :
    ∃ added, Fragments s env submitted i gaps added ∧
      last.1.reverse = parts.reverse ++ added := by
  induction gaps generalizing parts i w with
  | nil =>
    rw [List.forIn_nil] at run
    obtain ⟨rfl, _⟩ := pure_ok run
    exact ⟨[], .nil, by simp⟩
  | cons gap gaps ih =>
    rw [List.forIn_cons] at run
    obtain ⟨next, u, first, tail⟩ := bind_ok run
    rw [List.length_cons] at length
    obtain ⟨d, name, x, y, decl, given, checked, rfl⟩ := step gap parts i _ _ _ (by omega) first
    obtain ⟨added, done, eq⟩ := ih (parts := fragment i gap d :: parts) (i := i+1)
      (by omega) tail
    exact ⟨_, .cons given checked done, by simpa using eq⟩

theorem complete_gaps {e : Expression} {gaps : List Hole}
    (ok : Runs s (Work.complete env submitted out (.refine e gaps)) w d w') :
    ∃ parts, Fragments s env submitted 0 gaps parts ∧ elaborate (splice e parts) = .ok d := by
  unfold Work.complete at ok
  dsimp only at ok
  obtain ⟨last, _, loop, rest⟩ := bind_ok ok
  have all : ∃ parts, Fragments s env submitted 0 gaps parts ∧
      last.1.reverse = ([] : List Fragment).reverse ++ parts := by
    refine eachGap (stop := gaps.length) (by simp) loop ?_
    intro gap parts i u v next lt step
    simp only [Std.Stream.next?, lt, ↓reduceIte] at step
    obtain ⟨proposal, _, src, check⟩ := bind_ok step
    obtain ⟨accepted, _, validation, resume⟩ := bind_ok check
    cases accepted with
    | error =>
      obtain ⟨_, _, err, _⟩ := bind_ok resume
      exact (failed err).elim
    | ok decl =>
      exact ⟨_, _, _, _, _, supplied src, validation, (pure_ok resume).1.symm⟩
  obtain ⟨parts, checked, eq⟩ := all
  simp only [List.reverse_nil, List.nil_append] at eq
  rw [eq] at rest
  split at rest
  · exact (failed rest).elim
  · rename_i value h
    obtain ⟨rfl, _⟩ := pure_ok rest
    exact ⟨parts, checked, h⟩

/-- The alternatives are selected by the original job. A submission
cannot select which expression or judgment to check. -/
def Completed (s : Session) (env : Proof.Environment) (submitted : List Answer)
    (task : Work) (d : Proof.Certificate) : Prop :=
  match task with
  | .fixed _ written => d = written
  | .search q => Supplied submitted q.path d
  | .refine e gaps => ∃ parts, Fragments s env submitted 0 gaps parts ∧
      elaborate (splice e parts) = .ok d

theorem completed {task : Work}
    (ok : Runs s (task.complete env submitted out) w d w') :
    Completed s env submitted task d := by
  cases task with
  | fixed => exact fixed ok
  | search => exact supplied ok
  | refine => exact complete_gaps ok

def Received (s : Session) (env : Proof.Environment) (submitted : List Answer) : Origin :=
  fun job d => ∃ task, work env job = .ok task ∧ Completed s env submitted task d

theorem Received.fixed {written : Proof.Certificate}
    (given : Received s env submitted job d)
    (authored : work env job = .ok (.fixed job written)) : d = written := by
  obtain ⟨task, eq, result⟩ := given
  rw [authored] at eq
  cases eq
  exact result

abbrev MixedJob (s : Session) (env : Proof.Environment) (submitted : List Answer) :=
  Validated s env (Received s env submitted)

theorem MixedJob.fixed {written : Proof.Certificate}
    (checked : MixedJob s env submitted job)
    (authored : work env job = .ok (.fixed job written)) : CheckedJob s env job := by
  obtain ⟨d, name, u, v, decl, given, checked⟩ := checked
  obtain rfl := given.fixed authored
  exact ⟨_, name, u, v, decl, authored, checked⟩

theorem MixedJob.refined {e : Expression} {gaps : List Hole}
    (checked : MixedJob s env submitted job)
    (refined : work env job = .ok (.refine e gaps)) :
    ∃ parts d name u v decl, Fragments s env submitted 0 gaps parts ∧
      (e.lets.filter Refine.explicit).Sublist (splice e parts).lets ∧
      e.result = (splice e parts).result ∧ e.binders <+: (splice e parts).binders ∧
      elaborate (splice e parts) = .ok d ∧
      Runs s (validate env job.claim d name) u (.ok decl) v := by
  obtain ⟨d, name, u, v, decl, ⟨task, eq, result⟩, ok⟩ := checked
  rw [refined] at eq
  cases eq
  obtain ⟨parts, fs, elaborated⟩ := result
  obtain ⟨keep, last, scopes⟩ := retained e parts
  exact ⟨parts, d, name, u, v, decl, fs, keep, last, scopes, elaborated, ok⟩

variable {p : Plan} {answers : List Answer}

private theorem subarray_cons {α} {xs : Subarray α} {a : α} {as : List α}
    (eq : xs.toList = a :: as) :
    ∃ ys : Subarray α, Std.Stream.next? xs = some (a, ys) ∧ ys.toList = as := by
  have lt : 0 < xs.toList.length := by simp [eq]
  have pos : xs.start < xs.stop := by
    simp only [Subarray.length_toList, Subarray.size_eq] at lt
    omega
  have head : xs.toList[0] = a := by simp [eq]
  rw [Subarray.getElem_toList, Subarray.getElem_eq_getElem_array] at head
  simp only [Nat.add_zero] at head
  simp only [Std.Stream.next?, pos, ↓reduceDIte, head]
  refine ⟨_, rfl, ?_⟩
  have tail : xs.toList.drop 1 = as := by simp [eq]
  rw [Subarray.toList_eq_drop_take] at tail ⊢
  simpa [Subarray.start, Subarray.stop, Subarray.array] using tail

private theorem full_stream {α} (xs : Array α) :
    (Std.toStream xs : Subarray α).toList = xs.toList := by
  change xs[*...*].toList = _
  simp [Subarray.toList_eq_drop_take, List.take_of_length_le]

private abbrev TaskState := List Answer × Subarray Obligation × Std.Legacy.Range

-- The solver output may arrive in any order. The installer receives
-- one certificate per *original* job, in planner order.
private theorem eachTask {tasks : List Work} {slice : Subarray Obligation}
    {done : List Answer} {jobs : List Obligation} {i stop : Nat}
    {f : Work → TaskState → MetaM (ForInStep TaskState)} {last : TaskState}
    (length : i + jobs.length = stop)
    (assigned : jobs.mapM (work env) = .ok tasks)
    (remaining : slice.toList = jobs)
    (run : Runs s (forIn tasks (done, slice, [i:stop]) f) w last w')
    (step : ∀ task job done slice tail i u v next,
      i < stop → Std.Stream.next? slice = some (job, tail) →
      Runs s (f task (done, slice, [i:stop])) u next v →
      ∃ d, Completed s env submitted task d ∧
        next = .yield (⟨job.path,d⟩ :: done, tail, [i+1:stop])) :
    ∃ added, Paired (Received s env submitted) jobs added ∧
      last.1.reverse = done.reverse ++ added := by
  induction jobs generalizing tasks done slice i w with
  | nil =>
    cases assigned
    rw [List.reverse_nil, List.forIn_nil] at run
    obtain ⟨rfl, _⟩ := pure_ok run
    exact ⟨[], .nil, by simp⟩
  | cons job jobs ih =>
    obtain ⟨task, tasks, jobtask, rest, rfl⟩ := mapCons assigned
    obtain ⟨tail, first, more⟩ := subarray_cons remaining
    rw [List.forIn_cons] at run
    obtain ⟨next, u, start, later⟩ := bind_ok run
    rw [List.length_cons] at length
    obtain ⟨d, performed, rfl⟩ := step task job done _ _ i _ _ _ (by omega) first start
    obtain ⟨added, finish, eq⟩ := ih (i := i+1) (done := ⟨job.path, d⟩ :: done)
      (by omega) rest more later
    exact ⟨_, .cons ⟨task, jobtask, performed⟩ finish, by simpa using eq⟩

theorem materialized
    (ok : Runs s (materialize env p submitted out) w answers w') :
    Paired (Received s env submitted) p.jobs.toList answers := by
  unfold materialize at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, err, _⟩ := bind_ok ok
    exact (failed err).elim
  · rename_i tasks assigned
    obtain ⟨_, _, start, rest⟩ := bind_ok ok
    obtain ⟨rfl, rfl⟩ := pure_ok start
    split at rest
    · split at rest
      · obtain ⟨_, _, _, workLoop⟩ := bind_ok rest
        obtain ⟨last, _, loop, finish⟩ := bind_ok workLoop
        obtain ⟨rfl, _⟩ := pure_ok finish
        have all : ∃ added, Paired (Received s env submitted) p.jobs.toList added ∧
            last.1.reverse = ([] : List Answer).reverse ++ added := by
          refine eachTask (i := 0) (stop := p.jobs.size) (by simp)
            assigned (full_stream p.jobs) loop ?_
          intro task job done slice tail i u v next lt first step
          simp only [show Std.Stream.next? [i:p.jobs.size] = some (i,[i+1:p.jobs.size]) by
            simp [Std.Stream.next?, lt], first] at step
          obtain ⟨d, _, checked, more⟩ := bind_ok step
          exact ⟨d, completed checked, (pure_ok more).1.symm⟩
        obtain ⟨added, pairing, eq⟩ := all
        simp only [List.reverse_nil, List.nil_append] at eq
        rwa [eq]
      · obtain ⟨_, _, err, _⟩ := bind_ok rest
        exact (failed err).elim
    · obtain ⟨_, _, err, _⟩ := bind_ok rest
      exact (failed err).elim

variable {result : Rule × List Answer}

theorem expanded (run : Runs s (p.checkExpanded env submitted out) w result w') :
    ∀ job ∈ p.jobs.toList, MixedJob s env submitted job := by
  unfold Plan.checkExpanded at run
  obtain ⟨_, _, start, finish⟩ := bind_ok run
  exact installed_via (materialized start) finish

/-- The same per-declaration slice used by review. -/
def relevant (program : Program) (submitted : List Answer) : List Answer :=
  let id := program.law.id
  submitted.filter fun a => a.path == id || a.path.startsWith (id ++ "/")

theorem mixed {i : Input} {program : Program} {action : MetaM (Rule × List Answer)}
    (ready : review i program (some submitted) out = .ok (p, action))
    (run : Runs s action w result w') :
    plan i program = .ok p ∧
    (∃ jobs, Intent.align (Intent.registry i program) program p.jobs = .ok jobs) ∧
    ∀ job ∈ p.jobs.toList, MixedJob s i.basis.env (relevant program submitted) job := by
  unfold review at ready
  obtain ⟨_, planned, more⟩ := bindOk ready
  obtain ⟨jobs, aligned, done⟩ := bindOk more
  cases done
  obtain ⟨_, _, checked, _⟩ := bind_ok run
  exact ⟨planned, ⟨jobs, aligned⟩, expanded checked⟩

theorem mixed_source {i : Input} {program : Program} {action : MetaM (Rule × List Answer)}
    (ready : review i program (some submitted) out = .ok (p, action))
    (run : Runs s action w result w') :
    Covers i program p (MixedJob s i.basis.env (relevant program submitted)) := by
  obtain ⟨_, aligned, checked⟩ := mixed ready run
  exact source_via aligned checked

/-- A fixed source step receives the same certificate check even if
other steps use externally supplied proofs. -/
theorem fixed_requirement {i : Input} {program : Program} {action : MetaM (Rule × List Answer)}
    {answers : Option (List Answer)}
    (ready : review i program answers out = .ok (p, action))
    (run : Runs s action w result w') (named : job.path = job.claim.name)
    {k : Nat} (position : ((Intent.schedule (Intent.registry i program) program).toOption.bind
        fun reqs => reqs[k]?) = some (Intent.Requirement.ofJob job))
    (fixed : work i.basis.env job = .ok (.fixed job d)) :
    ∃ name u v decl, Runs s (validate i.basis.env job.claim d name) u (.ok decl) v := by
  cases answers with
  | none => exact (requirement ready run named position).validate fixed
  | some submitted =>
    have found := (mixed_source ready run).requirement named position
    exact (MixedJob.fixed found fixed).validate fixed

theorem Fragments.each {i gaps parts} (fragments : Fragments s env submitted i gaps parts)
    (gap : Hole) (mem : gap ∈ gaps) :
    ∃ j d name u v decl, i ≤ j ∧ fragment j gap d ∈ parts ∧
      Supplied submitted gap.job.claim.name d ∧
      Runs s (validate env gap.job.claim d name) u (.ok decl) v := by
  induction fragments with
  | nil => contradiction
  | @cons i head gaps parts d name u v decl given checked rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨i, d, name, u, v, decl, Nat.le_refl i, List.mem_cons_self, given, checked⟩
    obtain ⟨j, d, name, u, v, decl, h, used, answer, check⟩ := ih tail
    exact ⟨j, d, name, u, v, decl, by omega, List.mem_cons_of_mem _ used, answer, check⟩

/-- Every fact in a proposal, including at a dead step, is permitted
both at the gap and at its enclosing author obligation. -/
theorem MixedJob.gap_verified {e : Expression} {gaps : List Hole}
    (checked : MixedJob s env submitted job)
    (refined : work env job = .ok (.refine e gaps))
    (gap : Hole) (mem : gap ∈ gaps) :
    ∃ d name u v decl, Supplied submitted gap.job.claim.name d ∧
      Runs s (validate env gap.job.claim d name) u (.ok decl) v ∧
      Alaya.Proof.Acceptance.Checked env gap.job.claim d ∧
      ∀ x ∈ d.steps.toList, ∀ id args, x.rule = .fact id args →
        id ∈ gap.job.claim.allowed ∧ id ∈ job.claim.allowed ∧
        ∃ rule ∈ env.rules, rule.id = id := by
  obtain ⟨_, _, _, _, _, _, fragments, _⟩ := checked.refined refined
  obtain ⟨_, d, name, u, v, decl, _, _, src, ok⟩ := fragments.each gap mem
  refine ⟨d, name, u, v, decl, src, ok, validated_checked ok, ?_⟩
  intro x step id args fact
  obtain ⟨permitted, linked⟩ := validated_facts ok step fact
  exact ⟨permitted, envelope refined mem permitted, linked⟩

run_meta Alaya.Language.audit [``supplied, ``complete_gaps, ``completed, ``Received.fixed, ``MixedJob.fixed,
  ``MixedJob.refined, ``materialized, ``expanded, ``mixed, ``mixed_source, ``fixed_requirement,
  ``Fragments.each, ``MixedJob.gap_verified]
#print axioms fixed_requirement
#print axioms mixed_source
#print axioms MixedJob.gap_verified

end Alaya.Language.Review
