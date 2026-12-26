import Alaya.Evidence.Quotation
import Alaya.Proof.History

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

theorem compile_checks {s : Signature} {r : Resolver s} {tr : Translation} {claim : Claim}
    {rules : Std.TreeMap Alaya.Id (Rule × Lean.Expr)} {d : Proof.Certificate} {value}
    (ok : Alaya.Proof.compile r tr claim rules d = .ok value) :
    Ordered d ∧ ∀ x ∈ d.steps.toList, Resolved rules x.rule := by
  obtain ⟨history⟩ := compile_history ok
  refine ⟨⟨?_, history.parents, ?_⟩, ?_⟩
  · have result := boundGet history.conclusion
    rwa [history.nodeCount] at result
  · intro p mem
    obtain ⟨c, v, site⟩ := history.steps p mem
    have bound := boundGet site.frame
    rw [history.frameCount, Nat.add_comm] at bound
    have seen := inferBounds site.inferred
    rw [site.index] at seen
    exact ⟨Nat.le_of_lt_succ bound, seen⟩
  · intro x mem
    obtain ⟨i, hi, _⟩ := indexOfMem 0 mem
    obtain ⟨c, v, site⟩ := history.steps (x,i) hi
    rw [← site.allowed]
    exact inferResolved site.inferred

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
