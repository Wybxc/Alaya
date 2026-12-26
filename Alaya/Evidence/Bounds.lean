import Alaya.Evidence.Quotation
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.Delta

/-! Derive the structural premise of quotation from successful compilation
by the certificate compiler. No client needs to assume reference bounds. -/
namespace Alaya.Evidence
open Alaya Alaya.Proof

private theorem boundGet {α} {xs : Array α} {i y} (ok : xs[i]? = some y) : i < xs.size :=
  (Array.getElem?_eq_some_iff.mp ok).choose

private theorem bindOk {α β ε} {x : Except ε α} {f : α → Except ε β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

private theorem mapOk {α ε δ} {x : Except ε α} {f : ε → δ} {y : α}
    (ok : Except.mapError f x = .ok y) : x = .ok y := by
  cases x with
  | error => contradiction
  | ok a => simpa [Except.mapError] using ok

/-- Every explicit fact, including one not needed to prove the final
step, must be present in the compiler's permitted map. -/
def Resolved (rules : Std.TreeMap Alaya.Id (Rule × Lean.Expr)) (op : Inference) : Prop :=
  ∀ id args, op = .fact id args → ∃ r proof, rules[id]? = some (r,proof)

section
variable {s : Signature} {c : AtStep s} {i : Nat}

private theorem nodeBound {p : Node} (h : c.node i = .ok p) : i < c.nodes.size := by
  unfold AtStep.node at h
  split at h
  · exact boundGet (by assumption)
  · contradiction

private theorem sameBound {p : Node} (h : c.same i = .ok p) : i < c.nodes.size := by
  unfold AtStep.same at h
  obtain ⟨_,ok,_⟩ := bindOk h
  exact nodeBound ok

private theorem dischargeBound {p : Extension × Raw × Lean.Expr} (h : c.discharge i = .ok p) :
    i < c.nodes.size := by
  unfold AtStep.discharge at h
  obtain ⟨_,ok,_⟩ := bindOk h
  exact nodeBound ok

private theorem inferResolved {r : Inference} {v} (h : c.infer r = .ok v) :
    Resolved c.allowed r := by
  rintro id args rfl
  simp only [AtStep.infer] at h
  split at h
  · exact ⟨_, _, by assumption⟩
  · contradiction

private theorem inferBounds {r : Inference} {v} (h : c.infer r = .ok v) :
    ∀ j ∈ r.references, j < c.nodes.size := by
  cases r <;> simp [Inference.references]
  all_goals
    simp only [AtStep.infer, AtStep.rewrite] at h
    obtain ⟨_,first,more⟩ := bindOk h
    first
    | exact nodeBound first
    | exact dischargeBound first
    | exact sameBound first
    | obtain ⟨_,second,_⟩ := bindOk more
      exact ⟨sameBound first, sameBound second⟩
end

/-- Every successful iteration appends exactly one item. Record the
size before each push to express strict precedence in the certificate. -/
private theorem foldChecked {A B : Type} {xs : Array A} {start stop : Array B}
    {f : A → Array B → CheckedResult (ForInStep (Array B))}
    (ok : forIn xs start f = .ok stop)
    (P : A → Nat → Prop)
    (push : ∀ x ys next, f x ys = .ok next →
      ∃ z, next = .yield (ys.push z) ∧ P x ys.size) :
    stop.size = start.size + xs.size ∧ ∀ p ∈ xs.toList.zipIdx start.size, P p.1 p.2 := by
  rw [← Array.forIn_toList] at ok
  rw [← Array.length_toList (xs := xs)]
  generalize xs.toList = list at ok ⊢
  induction list generalizing start with
  | nil =>
    simp only [List.forIn_nil] at ok
    cases ok
    simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨res,h,rest⟩ := bindOk ok
    obtain ⟨z,rfl,step⟩ := push x start res h
    obtain ⟨size,tail⟩ := ih (start := start.push z) rest
    simp only [Array.size_push] at size tail
    constructor
    · rw [List.length_cons]; omega
    · simp only [List.zipIdx_cons, List.forall_mem_cons]
      exact ⟨step, tail⟩

/-- Each parent and each proof argument precedes its use. -/
structure Ordered (d : Proof.Certificate) : Prop where
  result : d.conclusion < d.steps.size
  frames : ∀ p ∈ d.scopes.toList.zipIdx 1, p.1.parent < p.2
  steps : ∀ p ∈ d.steps.toList.zipIdx, p.1.scope ≤ d.scopes.size ∧
    ∀ j ∈ p.1.rule.references, j < p.2

private theorem indexOfMem {α} {xs : List α} {x : α} (k : Nat) (mem : x ∈ xs) :
    ∃ i, (x,i) ∈ xs.zipIdx k ∧ i < xs.length + k := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  refine ⟨k+i, ?_, by omega⟩
  have len : i < (xs.zipIdx k).length := by simpa using hi
  simpa using List.getElem_mem len

theorem Ordered.inBounds {d : Proof.Certificate} (ord : Ordered d) : InBounds d := by
  refine ⟨ord.result, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i,hi,lt⟩ := indexOfMem 1 hs
    have parent : s.parent < i := ord.frames _ hi
    rw [Array.length_toList] at lt
    exact Nat.le_of_lt_succ (Nat.lt_trans parent lt)
  · intro x hx
    obtain ⟨i,hi,_⟩ := indexOfMem 0 hx
    exact (ord.steps _ hi).1
  · intro x hx j hj
    obtain ⟨i,hi,lt⟩ := indexOfMem 0 hx
    simpa using Nat.lt_trans ((ord.steps _ hi).2 j hj) lt

-- Keep the two compiler helpers private. Expanding their definitions here
-- changes no kernel code or visibility. The kernel checks every equality.
open Lean.Elab.Tactic in
local elab "unfoldChecks " id:ident : tactic => withMainContext do
  let names := #[`Alaya.Proof.checkStep, `Alaya.Proof.checkFrame]
  let var ← getFVarId id
  let type ← Lean.instantiateMVars (← var.getType)
  let expanded ← Lean.Meta.deltaExpand type (fun n => names.contains (Lean.privateToUserName n))
  let m ← getMainGoal
  replaceMainGoal [← m.replaceLocalDeclDefEq var expanded]

theorem compile_checks {s : Signature} {r : Resolver s} {tr : Translation} {claim : Claim}
    {rules : Std.TreeMap Alaya.Id (Rule × Lean.Expr)} {d : Proof.Certificate} {value}
    (ok : Alaya.Proof.compile r tr claim rules d = .ok value) :
    Ordered d ∧ ∀ x ∈ d.steps.toList, Resolved rules x.rule := by
  unfold Alaya.Proof.compile at ok
  obtain ⟨root,_,start⟩ := bindOk ok
  obtain ⟨frames,hf,next⟩ := bindOk start
  obtain ⟨nodes,hn,last⟩ := bindOk next
  obtain ⟨frameSize,parents⟩ := foldChecked hf (fun x n => x.parent < n) (by
    intro scope fs next success
    obtain ⟨frame,checked,eq⟩ := bindOk success
    have good := mapOk checked
    unfoldChecks good
    split at good
    · cases eq
      exact ⟨frame, rfl, boundGet (by assumption)⟩
    · contradiction)
  have size : frames.size = 1 + d.scopes.size := frameSize
  obtain ⟨nodeSize,uses⟩ := foldChecked hn (fun x n => x.scope ≤ d.scopes.size ∧
      (∀ j ∈ x.rule.references, j < n) ∧ Resolved rules x.rule) (by
    intro step ns next success
    obtain ⟨entry,checked,eq⟩ := bindOk success
    have good := mapOk checked
    unfoldChecks good
    split at good
    · rename_i frame lookup
      have bound : step.scope < frames.size := boundGet lookup
      rw [size, Nat.add_comm] at bound
      obtain ⟨_,_,mid⟩ := bindOk good
      obtain ⟨_,inferred,_⟩ := bindOk mid
      cases eq
      exact ⟨entry, rfl, Nat.le_of_lt_succ bound, inferBounds inferred, inferResolved inferred⟩
    · contradiction)
  refine ⟨⟨?_, parents, fun p hp => ⟨(uses p hp).1, (uses p hp).2.1⟩⟩, ?_⟩
  · dsimp only at last
    split at last
    · rename_i final lookup
      have bound := boundGet lookup
      simpa [nodeSize] using bound
    · contradiction
  · intro x mem
    obtain ⟨_, atIndex, _⟩ := indexOfMem 0 mem
    exact (uses _ atIndex).2.2

theorem compile_ordered {s : Signature} {r : Resolver s} {tr : Translation} {claim : Claim}
    {rules : Std.TreeMap Alaya.Id (Rule × Lean.Expr)} {d : Proof.Certificate} {value}
    (ok : Alaya.Proof.compile r tr claim rules d = .ok value) : Ordered d :=
  (compile_checks ok).1

/-- The original compiler supplies strict precedence and therefore all
bounds required by quotation. Re-elaboration needs no heuristics. On an
accepted input the independent validator gets the very same argument. -/
theorem compiled_complete {s : Signature} {r : Resolver s} {tr : Translation} {claim : Claim}
    {rules : Std.TreeMap Alaya.Id (Rule × Lean.Expr)} {d : Proof.Certificate} {value}
    (ok : Alaya.Proof.compile r tr claim rules d = .ok value) :
    (quoteProof d).HoleFree ∧ elaborate (quoteProof d) = .ok d ∧
      ∀ env name, (elaborate (quoteProof d)).map (fun c => validate env claim c name) =
        .ok (validate env claim d name) := by
  have bounds := (compile_ordered ok).inBounds
  exact ⟨holeFree d, quote_exact d bounds, fun env name => same_validator env claim name d bounds⟩

end Alaya.Evidence
