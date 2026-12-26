import Svr.Proof.Intent

/-! Local replacement for the independent requirement interpreter. A
consumer chooses the context in which its supplier is read. It can
neither drop part of the new body nor acquire one of its private facts. -/
namespace Svr.Proofs.Intent
open Alaya Alaya.Proof

/-- A reader includes its entire lexical environment, fuel, registered
eliminators and authority. Different readers may have equal targets. -/
abbrev Reader (α : Type) := α → Except String (List Requirement)

/-- A designated site in an accepted program. Its two surrounding lists
are recovered from a successful old reading, before a new proof is given. -/
def Frame {α β : Type} (outer : Reader α) (wrap : β → α) (inner : Reader β) : Prop :=
  ∀ old jobs, outer (wrap old) = .ok jobs →
  ∃ before previous after, inner old = .ok previous ∧
    jobs = before ++ previous ++ after ∧
    ∀ new replacement, inner new = .ok replacement →
      outer (wrap new) = .ok (before ++ replacement ++ after)

namespace Frame

theorem refl {α} (read : Reader α) : Frame read id read := by
  intro old jobs ok
  refine ⟨[], jobs, [], ok, by simp, ?_⟩
  intro new replacement h
  simpa using h

theorem trans {α β γ} {a : Reader α} {b : Reader β} {c : Reader γ}
    {f : β → α} {g : γ → β} (outer : Frame a f b) (inner : Frame b g c) :
    Frame a (f ∘ g) c := by
  intro old jobs ok
  obtain ⟨l, m, r, prior, rfl, step⟩ := outer (g old) jobs ok
  obtain ⟨i, j, k, sub, rfl, edit⟩ := inner old m prior
  refine ⟨l ++ i, j, k ++ r, sub, by simp, ?_⟩
  intro new replacement read
  simpa [List.append_assoc] using step _ _ (edit new replacement read)

/-- A fixed computation can occur on either side of the edited code.
In particular its failure cannot be hidden by a new proof. -/
theorem append {α β} {outer : Reader α} {wrap : β → α} {inner : Reader β}
    {rest : Except String (List Requirement)}
    (shape : ∀ x, outer (wrap x) = (do return (← inner x) ++ (← rest))) :
    Frame outer wrap inner := by
  intro old jobs ok
  rw [shape] at ok
  cases prior : inner old with
  | error e => rw [prior] at ok; contradiction
  | ok xs =>
    cases h : rest with
    | error e => rw [prior, h] at ok; contradiction
    | ok ys =>
      rw [prior, h] at ok
      change Except.ok (ε := String) (xs ++ ys) = .ok jobs at ok
      refine ⟨[], xs, ys, rfl, by simpa using (Except.ok.inj ok).symm, ?_⟩
      intro new replacement read
      rw [shape, read, h]
      rfl

variable (r : Registry) (fuel : Nat) (g : Context) (kind : Option Law)
    (site : Site) (d : Law)

/-- The local declaration and its continuation are fixed. The replacement
sees the original introduction telescope, even when it returns a package. -/
theorem localBody (rest : Code) :
    Frame (walk r (fuel+1) g kind) (fun body => Code.localLaw site d body rest)
      (enter (walk r fuel) (g.down d.id) d) := by
  apply append (rest := do
      let granted ← g.grant d
      walk r fuel (granted.afterEvidence.down "next") none rest)
  intro x
  rw [walk]
  change (do
      let xs ← enter (walk r fuel) (g.down d.id) d x
      let granted ← g.grant d
      let ys ← walk r fuel (granted.afterEvidence.down "next") none rest
      return xs ++ ys) = _
  simp only [bind_assoc]

/-- An anonymous argument is read only at its consumer's permissions.
Other temporary arguments are removed before entering its body. -/
theorem argument (rest : Code) (hint : Hint) (consumer : rest.users d.id = [hint]) :
    Frame (walk r (fuel+1) g kind) (fun body => Code.subproof site d body rest)
      (enter (walk r fuel) ((g.afterEvidence.restrict hint).down d.id) d) := by
  apply append (rest := do
    let scope ← g.grant d
    walk r fuel {scope.down "next" with
      boundary.blocks := d.id :: scope.boundary.blocks} none rest)
  intro x
  rw [walk]
  simp only [consumer]
  simp only [bind_assoc]

theorem same {α β} {outer : Reader α} {wrap : β → α} {inner : Reader β}
    (shape : ∀ x, outer (wrap x) = inner x) : Frame outer wrap inner := by
  intro old jobs ok
  refine ⟨[], jobs, [], (shape old).symm.trans ok, by simp, ?_⟩
  intro new replacement read
  simpa using (shape new).trans read

theorem prepend {α β} {outer : Reader α} {wrap : β → α} {inner : Reader β}
    (req : Requirement)
    (shape : ∀ x, outer (wrap x) = (do return req :: (← inner x))) :
    Frame outer wrap inner := by
  intro old jobs ok
  rw [shape] at ok
  cases prior : inner old with
  | error e => rw [prior] at ok; contradiction
  | ok xs =>
    rw [prior] at ok
    change Except.ok (ε := String) (req :: xs) = .ok jobs at ok
    refine ⟨[req], xs, [], rfl, by simpa using (Except.ok.inj ok).symm, ?_⟩
    intro new replacement read
    rw [shape, read, List.append_nil]
    rfl


/-- The policy is checked on entry. It does not depend on the inner
proof, and the inner reader sees exactly the restricted context. -/
theorem underPolicy (ids : List String) :
    Frame (walk r (fuel+1) g kind) (Code.restrict site ids)
      (walk r fuel (g.restrict {usingOnly := some ids}) none) := by
  intro old jobs ok
  rw [walk] at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    refine ⟨[], jobs, [], ok, by simp, ?_⟩
    intro new replacement inside
    rw [walk]
    simp only [valid, ite_true, List.nil_append, List.append_nil]
    exact inside
  · contradiction

theorem afterLet (e value : Raw) (resolved : fill g.terms 0 e = .ok value) :
    Frame (walk r (fuel+1) g kind) (Code.letE site e)
      (walk r fuel ({g with terms := value :: g.terms}.afterEvidence.down "next") none) := by
  apply same
  intro x
  simp only [walk, resolved]
  rfl

theorem afterFact (name : String) (p prop : Raw) (hint : Hint)
    (singleProof : hint.proofs.length ≤ 1) (resolved : fill g.terms 0 p = .ok prop) :
    Frame (walk r (fuel+1) g kind) (Code.establish site name p hint)
      (walk r fuel ({g with facts := (name,prop) :: g.facts}.afterEvidence.down "next") none) := by
  apply prepend (g.require r site "assert" hint prop)
  intro x
  simp only [walk, resolved, single, Nat.not_lt.mpr singleProof, ite_false]
  rfl

/-- Enter the continuation after unpacking. The type is abstract, the
predicate is assumed of the new variable and the package remains required. -/
theorem afterPackage (name : String) (p package post : Raw) (ty : RawTy) (hint : Hint)
    (singleProof : hint.proofs.length = 1) (resolved : fill g.terms 0 p = .ok package)
    (binder : quantified "Exists" package = .ok (ty, post)) :
    let scope := g.bind [ty]
    Frame (walk r (fuel+1) g kind) (Code.unpack site name p hint)
      (walk r fuel ({scope with facts := (name,post) :: scope.facts}.afterEvidence.down "next") none) := by
  apply prepend (g.require r site "package" hint package)
  intro x
  simp [walk, resolved, singleProof, binder, bind, Except.bind]

theorem ordinary (noIH : d.decreases = none) (child : Context)
    (introduced : (({g with recursive := none} : Context).bind
      (d.args.map Prod.snd)).beginLaw d = .ok child) :
    Frame (enter (walk r fuel) g d) id (walk r fuel child none) := by
  apply same
  intro x
  simp [enter, noIH, introduced, bind, Except.bind]

/-- Only block forms that open the public telescope enter here.
The canonical unopened judgment has a different interface. -/
def opens : Code → Prop
  | .contract .. => False
  | c => c.unopened = none

theorem program {inner : Reader Code} {plug : Code → Code}
    (closed : r.ambient = {}) (openBody : ∀ x, opens (plug x))
    (position : Frame (enter (walk r 2048) {path := d.id, params := d.params} d)
      plug inner) :
    Frame (schedule r) (fun x => ⟨site, d, plug x⟩) inner := by
  have h (x : Code) :
      schedule r ⟨site, d, plug x⟩ =
      enter (walk r 2048) {path := d.id, params := d.params} d (plug x) := by
    have ok := openBody x
    generalize plug x = c at ok ⊢
    cases c <;> simp [opens] at ok
    all_goals simp [schedule, *]
  intro old jobs ok
  obtain ⟨a,b,c,read,split,edit⟩ := position old jobs ((h old).symm.trans ok)
  exact ⟨a,b,c,read,split,fun x replacement valid => (h x).trans (edit x replacement valid)⟩

end Frame
end Svr.Proofs.Intent
