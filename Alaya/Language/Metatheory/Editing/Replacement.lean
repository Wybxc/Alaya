import Alaya.Language.Metatheory.Editing.Location
import Alaya.Language.Metatheory.Alignment
import Alaya.Language.Checking.Module
import Alaya.Evidence.Acceptance

/-! Replace one supplier at a fixed interface. This concerns the
independent program account. Publication still checks the new assembly. -/
namespace Alaya.Language
open Alaya Alaya.Proof

/-- A proof of each source obligation carries both its semantic judgment
and any separately required certificate property. -/
def CheckedJobs {s : TypeSig} {m : TypeInterp s} (lib : Library m)
    (evidence : Obligation → Prop) (jobs : List Obligation) : Prop :=
  ∀ o ∈ jobs, Claim.holds lib o.claim ∧ evidence o

variable {s : TypeSig} {m : TypeInterp s} {lib : Library m}
  {r : Intent.Registry} {p : Program} {root : Claim} {jobs : List Obligation}
  {evidence : Obligation → Prop}

theorem CheckedJobs.append_iff {left right : List Obligation} :
    CheckedJobs lib evidence (left ++ right) ↔
      CheckedJobs lib evidence left ∧ CheckedJobs lib evidence right := by
  simp only [CheckedJobs, List.forall_mem_append]

theorem Accounted.jobs_checked (h : Accounted lib r p root jobs)
    (authored : ∀ o ∈ jobs, evidence o) : CheckedJobs lib evidence jobs := by
  intro o mem
  exact ⟨(covered_iff _ _).mp h.2.2.2 _ (List.mem_map.mpr ⟨o,mem,rfl⟩), authored o mem⟩

/-- Split the actual old list once. The new source, its entire obligation
list and the same external judgment follow for every checked replacement
read at this site. No successful reading of the new outer program is a
premise. The provider may introduce a different number of obligations. -/
theorem Accounted.replace {read : Intent.Reader Code} {plug : Code → Code}
    {site : Site} {d : Law} {old : Code}
    (h : Accounted lib r ⟨site, d, plug old⟩ root jobs)
    (checked : ∀ o ∈ jobs, evidence o)
    (frame : Intent.Frame (Intent.schedule r) (fun c => ⟨site, d, plug c⟩) read) :
    ∃ before previous after : List Obligation,
      jobs = before ++ previous ++ after ∧
      read old = .ok (previous.map Intent.Requirement.ofJob) ∧
      ∀ new fresh, read new = .ok (fresh.map Intent.Requirement.ofJob) →
        CheckedJobs lib evidence fresh →
        Accounted lib r ⟨site, d, plug new⟩ root (before ++ fresh ++ after) ∧
        CheckedJobs lib evidence (before ++ fresh ++ after) := by
  have original := h.jobs_checked checked
  obtain ⟨left, prior, right, inspect, separate, compose⟩ :=
    frame old _ h.2.1
  obtain ⟨first, after, rfl, lf, ra⟩ := List.map_eq_append_iff.mp separate
  obtain ⟨before, previous, rfl, lb, mp⟩ := List.map_eq_append_iff.mp lf
  subst left prior right
  refine ⟨before, previous, after, rfl, inspect, ?_⟩
  intro new fresh newBody valid
  rw [CheckedJobs.append_iff, CheckedJobs.append_iff] at original
  have all : CheckedJobs lib evidence (before ++ fresh ++ after) :=
    CheckedJobs.append_iff.mpr ⟨CheckedJobs.append_iff.mpr ⟨original.1.1,valid⟩,original.2⟩
  refine ⟨⟨h.1, ?_, h.2.2.1, ?_⟩, all⟩
  · rw [List.map_append, List.map_append]
    exact compose new _ newBody
  · apply (covered_iff _ _).mpr
    intro q mem
    obtain ⟨o, found, rfl⟩ := List.mem_map.mp mem
    exact (all o found).1

/-- Knowing one nonempty old span locates the actual split of the frame.
The stable name of the first job identifies the offset uniquely. No such
claim is made for an empty span. -/
private theorem firstAt {α β : Type} (key : α → β)
    {jobs left middle right : List α} (parts : jobs = left ++ middle ++ right)
    {name : β} (first : (middle.map key).head? = some name) :
    (jobs.map key)[left.length]? = some name := by
  rw [parts, List.append_assoc, List.map_append, List.getElem?_append_right (by simp)]
  cases middle with
  | nil => contradiction
  | cons o os => simpa using first

theorem Accounted.replace_segment {read : Intent.Reader Code} {plug : Code → Code}
    {site : Site} {d : Law} {old new : Code}
    {before previous after fresh : List Obligation}
    (h : Accounted lib r ⟨site, d, plug old⟩ root jobs)
    (checked : ∀ o ∈ jobs, evidence o)
    (frame : Intent.Frame (Intent.schedule r) (fun c => ⟨site, d, plug c⟩) read)
    (ordered : jobs = before ++ previous ++ after)
    (distinct : (jobs.map fun o => o.claim.name).Nodup) (nonempty : previous ≠ [])
    (was : read old = .ok (previous.map Intent.Requirement.ofJob))
    (now : read new = .ok (fresh.map Intent.Requirement.ofJob))
    (good : CheckedJobs lib evidence fresh) :
    Accounted lib r ⟨site, d, plug new⟩ root (before ++ fresh ++ after) ∧
      CheckedJobs lib evidence (before ++ fresh ++ after) := by
  obtain ⟨left, prior, right, parts, sub, edit⟩ := h.replace checked frame
  have same := Except.ok.inj (sub.symm.trans was)
  have keys : prior.map (fun o => o.claim.name) = previous.map (fun o => o.claim.name) := by
    simpa only [List.map_map, Function.comp_def, Intent.Requirement.ofJob] using
      congrArg (List.map Intent.Requirement.name) same
  obtain ⟨o, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨_, x⟩ := List.getElem?_eq_some_iff.mp
    (firstAt (fun o : Obligation => o.claim.name) parts (by rw [keys]; rfl))
  obtain ⟨_, y⟩ := List.getElem?_eq_some_iff.mp
    (firstAt (fun o : Obligation => o.claim.name) ordered (name := o.claim.name) rfl)
  have offset := distinct.getElem_inj.mp (x.trans y.symm)
  have size := congrArg List.length keys
  simp only [List.length_map] at size
  have split := parts.symm.trans ordered
  rw [List.append_assoc, List.append_assoc] at split
  obtain ⟨rfl, tail⟩ := List.append_inj split offset
  obtain ⟨_, rfl⟩ := List.append_inj tail size
  exact edit new fresh now good

/-- No output from an external solver. The authentic, scoped expression
in this precise obligation elaborates to a fixed certificate. -/
def FixedAnswer (env : Proof.Environment) (o : Obligation) (d : Proof.Certificate) : Prop :=
  o.path = o.claim.name ∧ Refine.work env o = .ok (.fixed o d)

abbrev ClosedLeaf (env : Proof.Environment) (o : Obligation) :=
  ∃ d, FixedAnswer env o d

variable {env : Proof.Environment} {o : Obligation} {d prior : Proof.Certificate}

theorem FixedAnswer.unique (one : FixedAnswer env o d) (other : FixedAnswer env o prior) :
    d = prior := by
  have same := Except.ok.inj (one.2.symm.trans other.2)
  exact (Refine.Work.fixed.inj same).2

/-- If validation of the original leaf succeeded, the newly selected
certificate for that unchanged leaf has the very same validation action.
This includes permissions for unused steps and exact Alaya reconstruction. -/
theorem FixedAnswer.replay (one : FixedAnswer env o d) (other : FixedAnswer env o prior)
    {session : Alaya.Proof.Acceptance.Session} {w w' : Alaya.Proof.Acceptance.World}
    {name : Lean.Name} {decl : Lean.Declaration}
    (run : Alaya.Proof.Acceptance.Runs session
      (validate env o.claim prior name) w (.ok decl) w') :
    (∀ dest, validate env o.claim d dest = validate env o.claim prior dest) ∧
    (Alaya.Evidence.quoteProof d).HoleFree ∧
    Alaya.Evidence.elaborate (Alaya.Evidence.quoteProof d) = .ok d ∧
    ∀ (x : Alaya.Proof.Step), x ∈ d.steps.toList →
      ∀ id args, x.rule = .fact id args →
        id ∈ o.claim.allowed ∧ ∃ rule ∈ env.rules, rule.id = id := by
  obtain rfl := one.unique other
  obtain ⟨closed, exactProof, _⟩ := Alaya.Evidence.validated_complete run
  exact ⟨fun _ => rfl, closed, exactProof, fun _ mem _ _ h =>
    Alaya.Evidence.validated_facts run mem h⟩

/-- Pair each answer with the actual obligation at the same position.
The path alone cannot substitute a certificate from a different job. -/
inductive FixedAnswers (env : Proof.Environment) : List Obligation → List Answer → Prop where
  | nil : FixedAnswers env [] []
  | cons {o d jobs answers} : FixedAnswer env o d → FixedAnswers env jobs answers →
      FixedAnswers env (o :: jobs) (⟨o.path, d⟩ :: answers)

theorem FixedAnswers.member {answers : List Answer}
    (verified : FixedAnswers env jobs answers) (mem : o ∈ jobs) :
    ∃ proof, FixedAnswer env o proof ∧ (⟨o.path,proof⟩ : Answer) ∈ answers := by
  induction verified with
  | nil => contradiction
  | cons fixed tail ih =>
    rcases List.mem_cons.mp mem with rfl | there
    · exact ⟨_,fixed,.head _⟩
    obtain ⟨proof, check, used⟩ := ih there
    exact ⟨proof,check,.tail _ used⟩

/-- The outer proof can be rebuilt. Each untouched closed leaf still has
the same elaborated evidence, regardless of its new ordinal. -/
theorem FixedAnswers.agree {before after : List Obligation} {as bs : List Answer}
    (a : FixedAnswers env before as) (b : FixedAnswers env after bs)
    (left : o ∈ before) (right : o ∈ after) :
    ∃ proof, FixedAnswer env o proof ∧
      (⟨o.path,proof⟩ : Answer) ∈ as ∧ (⟨o.path,proof⟩ : Answer) ∈ bs := by
  obtain ⟨proof,first,one⟩ := a.member left
  obtain ⟨other,second,two⟩ := b.member right
  obtain rfl := first.unique second
  exact ⟨_,first,one,two⟩

private theorem explicitList (ready : ∀ o ∈ jobs, ClosedLeaf env o) :
    ∃ tasks answers,
      jobs.mapM (Refine.work env) = .ok tasks ∧
      tasks.mapM Refine.Work.fixedAnswer = .ok answers ∧
      FixedAnswers env jobs answers := by
  induction jobs with
  | nil => exact ⟨[], [], rfl, rfl, .nil⟩
  | cons o os ih =>
    obtain ⟨d, valid⟩ := ready o (.head _)
    obtain ⟨ts, ans, w, a, ok⟩ := ih fun j hj => ready j (.tail _ hj)
    refine ⟨.fixed o d :: ts, ⟨o.path,d⟩ :: ans, ?_, ?_, .cons valid ok⟩
    · rw [List.mapM_cons, valid.2, w]
      rfl
    · rw [List.mapM_cons, a]
      rfl

/-- Intent may list branches in source order while the planner follows
registration order. The permutation accounts for every mandatory job.
The closed program selects exactly the submitted proofs in planner order. -/
theorem CheckedJobs.no_search (t : Plan) (out : Lean.Name)
    (verified : CheckedJobs env.base (ClosedLeaf env) jobs)
    (order : jobs.Perm t.jobs.toList) :
    ∃ answers, t.explicitAnswers env = .ok answers ∧
      FixedAnswers env t.jobs.toList answers ∧
      t.checkExplicit env out = t.installAll env answers out := by
  obtain ⟨tasks, answers, work, complete, valid⟩ :=
    explicitList (env := env) (jobs := t.jobs.toList) fun job h =>
      (verified job (order.mem_iff.mpr h)).2
  have fixed : t.explicitAnswers env = .ok answers := by
    unfold Plan.explicitAnswers Refine.assignments
    rw [work]
    exact complete
  refine ⟨answers, fixed, valid, ?_⟩
  rw [Plan.checkExplicit, fixed]
  rfl

/-- Once a plan for the edited source has been rebuilt with the checked
jobs, alignment and solver-free submission follow. No aligned list or
answer file is assumed. The action still validates the new assembly
and certifies the entire source against it. -/
theorem CheckedJobs.submit {i : Input} {t : Plan} (out : Lean.Name)
    (verified : CheckedJobs i.basis.env.base (ClosedLeaf i.basis.env) jobs)
    (source : Intent.schedule (Intent.registry i p) p = .ok (jobs.map Intent.Requirement.ofJob))
    (planned : plan i p = .ok t) (order : jobs.Perm t.jobs.toList)
    (unique : (jobs.map Obligation.path).Nodup) :
    ∃ pairs answers, pairs.map Prod.snd = jobs ∧
      FixedAnswers i.basis.env t.jobs.toList answers ∧
      review i p none out = .ok (t, do
        let result ← t.installAll i.basis.env answers out
        certifySource i p t pairs out
        return result) := by
  have named : ∀ o ∈ jobs, o.path = o.claim.name := by
    intro o mem
    obtain ⟨_, fixed⟩ := (verified o mem).2
    exact fixed.1
  obtain ⟨pairs, aligned⟩ := (Intent.align_iff source named).mpr ⟨order,unique⟩
  obtain ⟨answers, _, fixed, install⟩ := verified.no_search t out order
  refine ⟨pairs, answers, (Intent.matches_source source named aligned).1, fixed, ?_⟩
  simp only [review, planned, Bind.bind, Except.bind, aligned, install]
  rfl

end Alaya.Language
