import Alaya.Proof.Acceptance
import Alaya.Language.Checking.Module
import Alaya.Language.Metatheory.Alignment

/-! Relate each original obligation to the exact proof passed to Alaya.
Specialize to the search-disabled path, including unused intermediate claims. -/

namespace Alaya.Language.Review
open Alaya Alaya.Proof Alaya.Proof.Acceptance
open Lean (MetaM Name)

variable {s : Session} {w w' : World} {env : Proof.Environment}
  {q : Claim} {d : Proof.Certificate} {id : String} {out : Name} {r : Rule}

theorem failed {α : Type} {msg : Lean.MessageData} {a : α}
    (h : Runs s (Lean.throwError msg) w a w') : False := by
  unfold Lean.throwError at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨⟨ref, err⟩, _, _, h⟩ := bind_ok h
  contradiction

theorem installed {site : Option Site} (ok : Runs s (install env q d id out site) w r w') :
    ∃ decl u, Runs s (validate env q d (out ++ `judgment)) w (.ok decl) u ∧
      ∃ ready, Runs s (validateAndStage env q d (out ++ `judgment)) w (.ok (decl,ready)) u ∧
        Runs s (publishJudgment env q id out ready) u r w' := by
  unfold install at ok
  obtain ⟨answer, u, checked, rest⟩ := bind_ok ok
  cases answer with
  | error e => exact (failed rest).elim
  | ok pair =>
    obtain ⟨decl,ready⟩ := pair
    exact ⟨decl, u, validated_stage.mpr ⟨ready, checked⟩, ready, checked, rest⟩

theorem bindOk {α β ε} {x : Except ε α} {f : α → Except ε β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

private theorem fixed_origin {job other : Obligation}
    (ok : Refine.work env job = .ok (.fixed other d)) : job = other := by
  unfold Refine.work at ok
  have made : Refine.make env job = .ok (.fixed other d) := by
    cases e : Refine.make env job with
    | error err => rw [e] at ok; contradiction
    | ok v => rw [e] at ok; exact ok
  unfold Refine.make at made
  split at made
  · split at made
    · obtain ⟨_, _, done⟩ := bindOk made
      cases done
      rfl
    · obtain ⟨⟨vs,e⟩, _, rest⟩ := bindOk made
      dsimp only at rest
      split at rest
      · obtain ⟨_, _, done⟩ := bindOk rest
        cases done
        rfl
      · obtain ⟨_, _, rest⟩ := bindOk rest
        split at rest
        · obtain ⟨_, _, done⟩ := bindOk rest
          cases done
        · cases rest
  · cases made

/-- Pair original jobs with their completed proofs, before the installer
indexes them by path. The relation can describe explicit or mixed inputs. -/
abbrev Origin := Obligation → Proof.Certificate → Prop

inductive Paired (via : Origin) : List Obligation → List Answer → Prop
  | nil : Paired via [] []
  | cons {job : Obligation} {d : Proof.Certificate} {jobs answers}
      (assigned : via job d) (more : Paired via jobs answers) :
      Paired via (job :: jobs) (⟨job.path, d⟩ :: answers)

theorem Paired.paths {via : Origin} {jobs answers} (f : Paired via jobs answers) :
    answers.map Answer.path = jobs.map Obligation.path := by
  induction f with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

def FromAuthor (env : Proof.Environment) : Origin := fun job d =>
  Refine.work env job = .ok (.fixed job d)

abbrev Fixed (env : Proof.Environment) := Paired (FromAuthor env)

theorem Fixed.paths {jobs answers} (f : Fixed env jobs answers) :
    answers.map Answer.path = jobs.map Obligation.path := Paired.paths f

theorem mapCons {α β : Type} {f : α → Except String β}
    {x : α} {xs : List α} {ys : List β}
    (ok : (x :: xs).mapM f = .ok ys) :
    ∃ y zs, f x = .ok y ∧ xs.mapM f = .ok zs ∧ ys = y :: zs := by
  rw [List.mapM_cons] at ok
  obtain ⟨y, hy, tail⟩ := bindOk ok
  obtain ⟨zs, hz, rest⟩ := bindOk tail
  cases rest
  exact ⟨y, zs, hy, hz, rfl⟩

private theorem aligned {jobs tasks answers}
    (first : List.mapM (Refine.work env) jobs = .ok tasks)
    (second : List.mapM Refine.Work.fixedAnswer tasks = .ok answers) :
    Fixed env jobs answers := by
  induction jobs generalizing tasks answers with
  | nil => cases first; cases second; exact .nil
  | cons job jobs ih =>
    obtain ⟨task, rest, assigned, hy, rfl⟩ := mapCons first
    obtain ⟨answer, more, fixed, hz, rfl⟩ := mapCons second
    cases task with
    | fixed other d =>
      cases fixed_origin assigned
      cases fixed
      exact .cons assigned (ih hy hz)
    | search => contradiction
    | refine _ gaps => cases gaps <;> contradiction

theorem explicit_answers {p : Plan} {answers}
    (ok : p.explicitAnswers env = .ok answers) : Fixed env p.jobs.toList answers := by
  unfold Plan.explicitAnswers at ok
  obtain ⟨_, tasks, fixed⟩ := bindOk ok
  exact aligned tasks fixed

private theorem findPath {xs : List Answer} (unique : (xs.map Answer.path).Nodup)
    (a : Answer) (mem : a ∈ xs) : xs.find? (·.path == a.path) = some a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | rest
    · simp
    · have diff : b.path ≠ a.path := by
        intro eq
        exact absent (eq.symm ▸ List.mem_map.mpr ⟨a, rest, rfl⟩)
      simp [diff, ih tail rest]

private theorem mapSelf {xs : List Answer} {f : Answer → Except String Answer}
    (same : ∀ a ∈ xs, f a = .ok a) : xs.mapM f = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, same x (by simp), ih (fun a h => same a (List.mem_cons_of_mem _ h))]
    rfl

/-- Installation has no freedom to permute two completed proofs
even when two local propositions happen to be identical. -/
theorem matching {p : Plan} {answers sorted}
    (paths : answers.map Answer.path = p.jobs.toList.map Obligation.path)
    (ok : p.matchAnswers answers = .ok sorted) :
    (answers.map Answer.path).Nodup ∧ sorted = answers := by
  unfold Plan.matchAnswers at ok
  simp only [← paths] at ok
  split at ok
  · rename_i unique
    obtain ⟨_, _, tail⟩ := bindOk ok
    rw [List.mapM_map] at tail
    refine ⟨unique, Except.ok.inj (tail.symm.trans (mapSelf ?_))⟩
    intro a mem
    simp only [Function.comp_apply, findPath unique a mem]
    rfl
  · contradiction

variable {via : Origin}

def Validated (s : Session) (env : Proof.Environment) (via : Origin) (job : Obligation) : Prop :=
  ∃ d name u v decl, via job d ∧ Runs s (validate env job.claim d name) u (.ok decl) v

abbrev CheckedJob (s : Session) (env : Proof.Environment) := Validated s env (FromAuthor env)

theorem CheckedJob.validate {job : Obligation} (checked : CheckedJob s env job)
    (assigned : Refine.work env job = .ok (.fixed job d)) :
    ∃ name u v decl, Runs s (Alaya.Proof.validate env job.claim d name) u (.ok decl) v := by
  obtain ⟨_, name, u, v, decl, eq, ok⟩ := checked
  unfold FromAuthor at eq
  rw [eq] at assigned
  cases assigned
  exact ⟨name, u, v, decl, ok⟩

private theorem checkJob {job : Obligation}
    (assigned : via job d)
    (ok : Runs s (install env job.claim d id out (some job.site)) w r w') : Validated s env via job := by
  obtain ⟨decl, u, checked, _⟩ := installed ok
  exact ⟨d, _, w, u, decl, assigned, checked⟩

private abbrev Cursor := List Rule × List Answer × Std.Legacy.Range

-- The compiler iterates over an array and two auxiliary streams.
-- The length invariant rules out both early termination branches.
private theorem eachLeaf {jobs answers} {rules : List Rule} {i stop : Nat}
    {f : Obligation → Cursor → MetaM (ForInStep Cursor)} {last : Cursor}
    (assigned : Paired via jobs answers) (length : i + jobs.length = stop)
    (run : Runs s (forIn jobs (rules, answers, [i:stop]) f) w last w')
    (step : ∀ (job : Obligation) (d : Proof.Certificate) rules answers i u v next,
      i < stop → via job d →
      Runs s (f job (rules, ⟨job.path, d⟩ :: answers, [i:stop])) u next v →
      Validated s env via job ∧ ∃ rs, next = .yield (rs, answers, [i+1:stop])) :
    ∀ job ∈ jobs, Validated s env via job := by
  induction assigned generalizing rules i w with
  | nil => simp
  | @cons job d jobs answers fixed _ ih =>
    rw [List.forIn_cons] at run
    obtain ⟨next, u, first, tail⟩ := bind_ok run
    rw [List.length_cons] at length
    obtain ⟨checked, rs, rfl⟩ := step job d rules answers i _ _ _ (by omega) fixed first
    exact List.forall_mem_cons.mpr ⟨checked, ih (i := i+1) (rules := rs) (by omega) tail⟩

variable {p : Plan} {result : Rule × List Answer}

theorem installed_via {answers} (assigned : Paired via p.jobs.toList answers)
    (run : Runs s (p.installAll env answers out) w result w') :
    ∀ job ∈ p.jobs.toList, Validated s env via job := by
  unfold Plan.installAll at run
  dsimp only at run
  split at run
  · obtain ⟨_, _, err, _⟩ := bind_ok run
    exact (failed err).elim
  · rename_i sorted matched
    obtain ⟨_, _, start, rest⟩ := bind_ok run
    obtain ⟨rfl, rfl⟩ := pure_ok start
    cases (matching assigned.paths matched).2
    cases p with
    | direct job alias =>
      change Paired via [job] _ at assigned
      cases assigned with
      | cons fixed more =>
        cases more
        simp only [Plan.jobs, List.forall_mem_singleton]
        dsimp only at rest
        unfold installRoot at rest
        obtain ⟨_, _, root, _⟩ := bind_ok rest
        exact checkJob fixed root
    | assemble root jobs assembly =>
      dsimp only at rest
      obtain ⟨_, _, loop, _⟩ := bind_ok rest
      rw [← Array.forIn_toList] at loop
      refine eachLeaf (i := 0) (stop := jobs.size) (rules := []) assigned (by simp [Plan.jobs])
        loop ?_
      intro job d rules answers i u v next lt fixed step
      simp only [Std.Stream.next?, lt, ↓reduceIte] at step
      split at step
      · obtain ⟨_, _, ok, finish⟩ := bind_ok step
        exact ⟨checkJob fixed ok, _, (pure_ok finish).1.symm⟩
      · obtain ⟨_, _, err, _⟩ := bind_ok step
        exact (failed err).elim

theorem installed_all {answers} (assigned : Fixed env p.jobs.toList answers)
    (run : Runs s (p.installAll env answers out) w result w') :
    ∀ job ∈ p.jobs.toList, CheckedJob s env job :=
  installed_via assigned run

theorem explicit (run : Runs s (p.checkExplicit env out) w result w') :
    ∀ job ∈ p.jobs.toList, CheckedJob s env job := by
  unfold Plan.checkExplicit at run
  split at run
  · rename_i answers assigned
    obtain ⟨_, _, start, rest⟩ := bind_ok run
    obtain ⟨rfl, rfl⟩ := pure_ok start
    exact installed_all (explicit_answers assigned) rest
  · obtain ⟨_, _, err, _⟩ := bind_ok run
    exact (failed err).elim

/-- A successfully reviewed program with search disabled obtains
an independent validation of every original leaf in the original
environment. Only the final assembly may import the leaf lemmas. -/
theorem reviewed {i : Input} {program : Program} {action : MetaM (Rule × List Answer)}
    (ready : review i program none out = .ok (p, action))
    (run : Runs s action w result w') :
    plan i program = .ok p ∧
    (∃ jobs, Intent.align (Intent.registry i program) program p.jobs = .ok jobs) ∧
    ∀ job ∈ p.jobs.toList, CheckedJob s i.basis.env job := by
  unfold review at ready
  obtain ⟨_, planned, more⟩ := bindOk ready
  obtain ⟨jobs, aligned, done⟩ := bindOk more
  cases done
  obtain ⟨_, _, checked, _⟩ := bind_ok run
  exact ⟨planned, ⟨jobs, aligned⟩, explicit checked⟩

/-- Source order may differ from the planner order for a registered
eliminator. Matching uses the full requirement including its author. -/
def Covers (i : Input) (program : Program) (p : Plan) (check : Obligation → Prop) : Prop :=
  ∃ jobs : List Obligation,
    Intent.schedule (Intent.registry i program) program =
      .ok (jobs.map Intent.Requirement.ofJob) ∧
    jobs.Perm p.jobs.toList ∧ (jobs.map Obligation.path).Nodup ∧
    ∀ job ∈ jobs, job.path = job.claim.name ∧ check job

theorem source_via {i : Input} {program : Program} {check : Obligation → Prop}
    (alignment : ∃ jobs, Intent.align (Intent.registry i program) program p.jobs = .ok jobs)
    (checked : ∀ job ∈ p.jobs.toList, check job) :
    Covers i program p check := by
  obtain ⟨_, ok⟩ := alignment
  obtain ⟨read, named, unique, perm, _⟩ := Intent.aligned ok
  exact ⟨_, read, perm, unique,
    fun job mem => ⟨named job mem, checked job (perm.mem_iff.mp mem)⟩⟩

theorem source {i : Input} {program : Program} {action : MetaM (Rule × List Answer)}
    (ready : review i program none out = .ok (p, action))
    (run : Runs s action w result w') :
    Covers i program p (CheckedJob s i.basis.env) := by
  obtain ⟨_, aligned, checked⟩ := reviewed ready run
  exact source_via aligned checked

private theorem same_job {x y : Obligation} (px : x.path = x.claim.name)
    (py : y.path = y.claim.name)
    (same : Intent.Requirement.ofJob x = Intent.Requirement.ofJob y) : x = y := by
  let rebuild := fun e : Intent.Requirement =>
    Obligation.mk e.site e.name e.role e.solver e.facts e.claim e.authored
  have eq := congrArg rebuild same
  change {x with path := x.claim.name} = {y with path := y.claim.name} at eq
  rwa [← px, ← py] at eq

theorem Covers.requirement {i : Input} {program : Program} {check : Obligation → Prop}
    (all : Covers i program p check) {job : Obligation} (named : job.path = job.claim.name)
    {k : Nat} (position : ((Intent.schedule (Intent.registry i program) program).toOption.bind
        fun reqs => reqs[k]?) = some (Intent.Requirement.ofJob job)) :
    check job := by
  obtain ⟨jobs, read, _, _, covered⟩ := all
  rw [read] at position
  change (jobs.map Intent.Requirement.ofJob)[k]? = some _ at position
  have member := List.mem_of_getElem? position
  obtain ⟨other, mem, same⟩ := List.mem_map.mp member
  obtain ⟨path, checked⟩ := covered other mem
  rwa [← same_job path named same]

theorem requirement {i : Input} {program : Program} {action : MetaM (Rule × List Answer)}
    (ready : review i program none out = .ok (p, action))
    (run : Runs s action w result w') {job : Obligation} (named : job.path = job.claim.name)
    {k : Nat} (position : ((Intent.schedule (Intent.registry i program) program).toOption.bind
        fun reqs => reqs[k]?) = some (Intent.Requirement.ofJob job)) :
    CheckedJob s i.basis.env job := by
  exact (source ready run).requirement named position

run_meta Alaya.Language.audit [``source_via, ``Covers.requirement, ``source, ``requirement, ``installed, ``explicit_answers, ``matching, ``CheckedJob.validate,
  ``installed_via, ``installed_all, ``explicit, ``reviewed]
#print axioms reviewed

end Alaya.Language.Review
