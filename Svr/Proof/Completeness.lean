import Svr.Proof.Surface.Module
import Svr.Proof.LogicalReturn

/-! Relative completeness of pure proof programs. Fix the interpreted
library, its permitted imports, local definitions, open context, public
telescope and permission list *before* choosing evidence. -/
namespace Svr.Proofs.Specification
open Alaya Alaya.Proof Alaya.Evidence

/-- Declaration checks only. In particular this predicate mentions neither
programs nor planning, obligations, answers, tactics or proof search. -/
structure WellFormed (c : Specification) (i : Input) : Prop where
  linked : i.check c.law = .ok ()
  declarative : c.law.decreases = none
  permitted : ∃ table, i.basis.env.authorize c.allowed = .ok table
  typed : ∃ reg, i.basis.env.registry (c.claim i) = .ok reg ∧
    ∃ judgment, i.ambient.check reg.resolver c.law.params c.law.statement = .ok judgment

variable {c : Specification} {i : Input}

theorem check_ok (wf : c.WellFormed i) : c.check i = .ok () := by
  obtain ⟨_, permissions⟩ := wf.permitted
  obtain ⟨reg, linked, _, typed⟩ := wf.typed
  simp only [check, wf.linked, wf.declarative, permissions, linked, typed, Bind.bind,
    Except.bind, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Keep both spans. Replaying a generated source file can therefore
pin the header as well as the actual proof site. -/
structure Locations where
  declaration : Site
  body : Site
  deriving Repr, DecidableEq

/-- The evidence expression introduces its own telescope. In the
result-bearing case it proves the existential, with no term selected. -/
def program (c : Specification) (s : Locations) (e : Alaya.Evidence.Expression) : Program :=
  ⟨s.declaration, c.law, .contract s.body ⟨"auto", some c.allowed, [e]⟩⟩

def root (c : Specification) (i : Input) (s : Locations) (e : Alaya.Evidence.Expression) :=
  c.job i s.body "auto" e

variable (s : Locations) (e : Alaya.Evidence.Expression)

theorem public_law : (c.program s e).law = c.law := rfl

theorem plans (wf : c.WellFormed i) :
    plan i (c.program s e) = .ok (.direct (c.root i s e) none) := by
  change (c.check i >>= fun _ => pure _) = _
  rw [check_ok wf]
  rfl

theorem obligation (wf : c.WellFormed i) :
    Intent.schedule (Intent.registry i (c.program s e)) (c.program s e) =
      .ok [Intent.Requirement.ofJob (c.root i s e)] := by
  simp only [Intent.schedule, program, wf.declarative, Option.isSome, Bool.false_eq_true,
    ↓reduceIte]
  rfl

theorem same_judgment :
    (c.root i s e).claim = c.claim i ∧
    (Plan.direct (c.root i s e) none).claim = c.claim i ∧
    (Plan.direct (c.root i s e) none).dependencies = [] := ⟨rfl,rfl,rfl⟩

theorem accounted (wf : c.WellFormed i) (h : Claim.holds i.basis.env.base (c.claim i)) :
    Accounted i.basis.env.base (Intent.registry i (c.program s e))
      (c.program s e) (c.claim i) [c.root i s e] :=
  ⟨rfl, obligation s e wf, h, h, trivial⟩

variable {e : Alaya.Evidence.Expression} {d : Alaya.Proof.Certificate}

theorem assigned (c : Specification) (i : Input) (free : e.HoleFree)
    (ok : elaborate e = .ok d) :
    Refine.work i.basis.env (c.root i s e) =
      .ok (.fixed (c.root i s e) d) := by
  simp only [Refine.work, Refine.make, root, job, ok]
  split
  · rfl
  · rename_i bad
    simp at bad
    obtain ⟨b, mem, test⟩ := bad
    cases eq : b.head <;> simp [eq] at test
    exact (free b mem _ eq).elim

theorem no_search (c : Specification) (i : Input) (free : e.HoleFree)
    (ok : elaborate e = .ok d) :
    (Plan.direct (c.root i s e) none).explicitAnswers i.basis.env = .ok [⟨c.law.id, d⟩] := by
  unfold Plan.explicitAnswers Refine.assignments
  simp only [Plan.jobs, List.mapM_cons, assigned s c i free ok]
  rfl

theorem unique_answer (o : Obligation) (d : Proof.Certificate) :
    (Plan.direct o none).matchAnswers [⟨o.path,d⟩] = .ok [⟨o.path,d⟩] := by
  simp [Plan.matchAnswers, Plan.jobs]
  rfl

theorem submission (c : Specification) (i : Input) (out : Lean.Name) (free : e.HoleFree)
    (ok : elaborate e = .ok d) :
    (Plan.direct (c.root i s e) none).checkExplicit i.basis.env out =
      installRoot i.basis.env (c.root i s e) none d out := by
  rw [Plan.checkExplicit, no_search s c i free ok]
  change (Plan.direct (c.root i s e) none).installAll i.basis.env [⟨c.law.id,d⟩] out = _
  simp only [Plan.installAll]
  have one := unique_answer (c.root i s e) d
  change (Plan.direct (c.root i s e) none).matchAnswers [⟨c.law.id,d⟩] = _ at one
  rw [one]
  rfl

theorem align (e : Alaya.Evidence.Expression) (wf : c.WellFormed i) :
    Intent.align (Intent.registry i (c.program s e)) (c.program s e) #[c.root i s e] =
      .ok [(0,c.root i s e)] := by
  rw [Intent.align, obligation s e wf]
  simp [Intent.Requirement.ofJob, root, job, claim, Bind.bind, Except.bind,
    List.zipIdx]
  rfl

/-- Independent replay on the original claim, plus the ordinary
coverage and source-accounting packages of the program checker. -/
def replay (c : Specification) (i : Input) (s : Locations) (e : Alaya.Evidence.Expression)
    (d : Proof.Certificate) (out : Lean.Name) : Lean.MetaM (Rule × List Answer) := do
  let o := c.root i s e
  let result ← installRoot i.basis.env o none d out
  certifySource i (c.program s e) (.direct o none) [(0,o)] out
  return result

theorem same_action (wf : c.WellFormed i) (free : e.HoleFree) (ok : elaborate e = .ok d)
    (out : Lean.Name) :
    review i (c.program s e) none out =
      .ok (.direct (c.root i s e) none, c.replay i s e d out) := by
  simp only [review, plans s e wf, Bind.bind, Except.bind, Plan.jobs, align s e wf,
    submission s c i out free ok]
  rfl

/-- The compilation trace is an intermediate result of Alaya's actual
candidate builder on the *fixed* judgment. This is weaker than acceptance.
The conclusion must therefore preserve validation even when it fails. -/
def Compiled (c : Specification) (i : Input) (d : Proof.Certificate) : Prop :=
  ∃ (reg : ValidRegistry i.basis.env.model) (tr : Translation)
    (rules : Std.TreeMap Alaya.Id (Rule × Lean.Expr)) (value : Lean.Expr),
    i.basis.env.registry (c.claim i) = .ok reg ∧
    Alaya.Proof.compile reg.resolver tr (c.claim i) rules d = .ok value

/-- No proof-bearing input program or answer list occurs on the left
of the completeness theorem. A realization includes the exact path the
module checker will take, not just existence of an equivalent formula. -/
structure Realizes (c : Specification) (i : Input) (d : Proof.Certificate)
    (s : Locations) (p : Program) (e : Alaya.Evidence.Expression) : Prop where
  body : p = c.program s e
  interface : p.law = c.law
  text : Svr.Evidence.Surface.parseSource (Svr.Evidence.Surface.source [⟨c.law.id,d⟩]) = some [(c.law.id, e)]
  explicit : e.HoleFree
  exact_proof : elaborate e = .ok d
  planned : plan i p = .ok (.direct (c.root i s e) none)
  original : (c.root i s e).claim = c.claim i
  obligations : Intent.schedule (Intent.registry i p) p =
    .ok [Intent.Requirement.ofJob (c.root i s e)]
  answers : (Plan.direct (c.root i s e) none).explicitAnswers i.basis.env =
    .ok [⟨c.law.id,d⟩]
  logical : Accounted i.basis.env.base (Intent.registry i p) p (c.claim i) [c.root i s e] ↔
    Claim.holds i.basis.env.base (c.claim i)
  validator : ∀ name, (elaborate e).map (fun t => validate i.basis.env (c.claim i) t name) =
    .ok (validate i.basis.env (c.claim i) d name)
  checker : ∀ out, review i p none out =
    .ok (.direct (c.root i s e) none, c.replay i s e d out)

theorem construct (wf : c.WellFormed i) (compiled : c.Compiled i d) :
    c.Realizes i d s (c.program s (quoteProof d)) (quoteProof d) := by
  obtain ⟨_, _, _, _, _, ok⟩ := compiled
  obtain ⟨free, exactProof, replayProof⟩ := compiled_complete ok
  exact {
    body := rfl, interface := rfl
    text := Svr.Evidence.Surface.parse_source [⟨c.law.id,d⟩]
    explicit := free, exact_proof := exactProof, planned := plans _ _ wf, original := rfl
    obligations := obligation _ _ wf, answers := no_search _ _ _ free exactProof
    logical := ⟨fun h => h.conclusion.2, accounted _ _ wf⟩
    validator := replayProof _
    checker := same_action _ wf free exactProof }

/-- The theorem fragment, including telescopes of parameters and premises. -/
theorem unit_complete (wf : c.WellFormed i) (unit : c.law.result = none)
    (compiled : c.Compiled i d) :
    ∃ p e, c.Realizes i d s p e ∧ p.law.result = none ∧ p.law.goal = c.law.ensures := by
  refine ⟨_, _, construct s wf compiled, unit, ?_⟩
  change c.law.goal = _
  simp [Law.goal, unit]

/-- Existential introduction by evidence keeps the public result type
and its relation, even if no definable closed witness exists. -/
theorem returning_complete (wf : c.WellFormed i) {a : RawTy} (returns : c.law.result = some a)
    (compiled : c.Compiled i d) :
    ∃ p e, c.Realizes i d s p e ∧ p.law.result = some a ∧
      p.law.goal = .app (.const "Exists" [a]) (.lam a c.law.ensures) := by
  refine ⟨_, _, construct s wf compiled, returns, ?_⟩
  change c.law.goal = _
  simp [Law.goal, returns]

theorem relative_complete (wf : c.WellFormed i) (compiled : c.Compiled i d) :
    ∃ p e, c.Realizes i d s p e :=
  ⟨_, _, construct s wf compiled⟩

run_meta Svr.audit [``check_ok, ``public_law, ``plans, ``obligation, ``same_judgment, ``accounted,
  ``assigned, ``no_search, ``unique_answer, ``submission, ``align, ``same_action, ``construct,
  ``unit_complete, ``returning_complete, ``relative_complete]
#print axioms unit_complete
#print axioms returning_complete
#print axioms relative_complete

end Svr.Proofs.Specification
