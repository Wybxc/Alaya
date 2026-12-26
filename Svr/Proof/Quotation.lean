import Svr.Proof.Expression

/-! Quotation of a single obligation. A shared subtree is printed once
as a let binding. Quotation preserves the two distinct ways to extend
a context and all of the arguments of every inference. -/
namespace Svr.Evidence
open Alaya Alaya.Proof

/-- These are just reference bounds. The independent checker imposes
strictly more conditions, including precedence, types and permissions. -/
structure InBounds (d : Proof.Certificate) : Prop where
  result : d.conclusion < d.steps.size
  parent : ∀ s ∈ d.scopes.toList, s.parent ≤ d.scopes.size
  scope : ∀ s ∈ d.steps.toList, s.scope ≤ d.scopes.size
  child : ∀ s ∈ d.steps.toList, ∀ i ∈ s.rule.references, i < d.steps.size

def label (stem : String) (n : Nat) := stem ++ n.repr

def inside : ScopeId → Option String
  | 0 => none
  | n+1 => some (label "s" n)

def param : Extension → Parameter
  | .variableOf a => .arbitrary a
  | .assumption p => .assume p

def operator : Inference → Head
  | .hyp i => .premise i
  | .fact id ts => .rule id ts
  | .weaken _ => .lift
  | .intro _ => .introduce
  | .specialize _ xs => .specialize xs
  | .apply .. => .modusPonens
  | .pair .. => .both
  | .first _ => .left
  | .second _ => .right
  | .witness p x _ => .witness p x
  | .casesExists _ _ p => .eliminate p
  | .refl t => .refl t
  | .symm _ => .symm
  | .trans .. => .trans
  | .congr .. => .congr
  | .funext _ => .funext
  | .rewrite _ dir path x y => .rewrite dir path x y
  | .transport .. => .transport
  | .convert p _ n => .change p n
  | .beta _ n => .normalize n
  | .unfold id p _ => .unfold id p

def declare (s : Scope × Nat) : Binder :=
  ⟨label "s" s.2, inside s.1.parent, param s.1.extension⟩

def bindProof (s : Step × Nat) : Binding :=
  ⟨label "p" s.2, inside s.1.scope, operator s.1.rule, s.1.rule.references.map (label "p")⟩

def quoteProof (d : Proof.Certificate) : Expression :=
  ⟨d.scopes.toList.zipIdx.map declare, d.steps.toList.zipIdx.map bindProof, label "p" d.conclusion⟩

theorem holeFree (d : Proof.Certificate) : (quoteProof d).HoleFree := by
  intro b hb expected
  obtain ⟨⟨s,j⟩,_,rfl⟩ := List.mem_map.mp hb
  change operator s.rule ≠ .hole expected
  cases s.rule <;> simp [operator]

theorem roundtrip_head (r : Inference) : (operator r).apply r.references = .ok r := by
  cases r <;> rfl

private def labels (stem : String) (n : Nat) := (List.range n).map (label stem)

private theorem unique (stem : String) (n : Nat) : (labels stem n).Nodup := by
  simp [labels, List.Nodup, List.pairwise_map, label, String.append_right_inj, Nat.repr_inj]
  exact List.nodup_range

private theorem finds (stem : String) {i n : Nat} (h : i < n) :
    resolve (labels stem n) (label stem i) = .ok i := by
  have le : i < (labels stem n).length := by simpa [labels] using h
  have equal : (labels stem n)[i] = label stem i := by simp [labels]
  rw [← equal, resolve, ite_eq_left (List.getElem_mem le), (unique stem n).idxOf_getElem i le]

private theorem within_scope {i n : Nat} (h : i ≤ n) :
    context (labels "s" n) (inside i) = .ok i := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [inside, context, finds "s" h]
    rfl

private theorem traverse {A B C : Type} (xs : List A) (f : A → B) (g : B → Except String C)
    (k : A → C) (ok : ∀ a ∈ xs, g (f a) = .ok (k a)) :
    (xs.map f).mapM g = .ok (xs.map k) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.mapM_cons, ok a (by simp),
      ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem names {A : Type} (xs : List A) (stem : String) :
    (xs.zipIdx.map fun pair => label stem pair.2) = labels stem xs.length := by
  rw [show (fun pair : A × Nat => label stem pair.2) = (label stem ∘ Prod.snd) from rfl,
    ← List.map_map, List.zipIdx_map_snd]
  simp [labels, List.range_eq_range']

private theorem header (d : Proof.Certificate) :
    (quoteProof d).header = .ok (labels "s" d.scopes.size, labels "p" d.steps.size) := by
  have cs : (quoteProof d).binders.map Binder.name = labels "s" d.scopes.size := by
    rw [quoteProof, List.map_map]
    simpa [Function.comp_def, declare] using names d.scopes.toList "s"
  have ps : (quoteProof d).lets.map Binding.name = labels "p" d.steps.size := by
    rw [quoteProof, List.map_map]
    simpa [Function.comp_def, bindProof] using names d.steps.toList "p"
  simp [Expression.header, cs, ps, unique]
  rfl

private theorem lowerScopes (d : Proof.Certificate) (h : InBounds d) :
    (quoteProof d).binders.mapM (Binder.lower (labels "s" d.scopes.size)) =
      .ok d.scopes.toList := by
  have eq := traverse d.scopes.toList.zipIdx declare (Binder.lower (labels "s" d.scopes.size))
    Prod.fst (by
      intro pair mem
      have parent := within_scope (h.parent _ (List.fst_mem_of_mem_zipIdx mem))
      rcases pair with ⟨⟨p,ext⟩,i⟩
      cases ext <;> simp only [declare, Binder.lower, parent] <;> rfl)
  rw [List.zipIdx_map_fst] at eq
  exact eq

private theorem lowerLets (d : Proof.Certificate) (h : InBounds d) :
    (quoteProof d).lets.mapM (Binding.lower (labels "s" d.scopes.size) (labels "p" d.steps.size)) =
      .ok d.steps.toList := by
  have eq := traverse d.steps.toList.zipIdx bindProof
    (Binding.lower (labels "s" d.scopes.size) (labels "p" d.steps.size)) Prod.fst (by
      intro pair mem
      have hs := List.fst_mem_of_mem_zipIdx mem
      have args := traverse pair.1.rule.references (label "p") (resolve (labels "p" d.steps.size))
        id (fun i hi => finds _ (h.child _ hs i hi))
      rw [List.map_id] at args
      simp only [bindProof, Binding.lower, within_scope (h.scope _ hs), args,
        Bind.bind, Except.bind, roundtrip_head]
      rfl)
  rw [List.zipIdx_map_fst] at eq
  exact eq

/-- At the level of named abstract syntax there is no need to rerun
proof search, normalize the conclusion or extend its permissions. -/
theorem quote_exact (d : Proof.Certificate) (h : InBounds d) :
    elaborate (quoteProof d) = .ok d := by
  unfold elaborate
  rw [header]
  simp only [Bind.bind, Except.bind, lowerScopes d h, lowerLets d h, Array.toArray_toList]
  rw [show (quoteProof d).result = label "p" d.conclusion from rfl, finds "p" h.result]
  rfl

/-- Relative completeness, parameterized by a *fixed* judgment and
notion of acceptance. In particular this includes the whole checker
with the original context, environment and dependency restrictions. -/
theorem relative_complete (accepts : Proof.Certificate → Prop)
    (d : Proof.Certificate) (h : InBounds d) (valid : accepts d) :
    ∃ e d', e = quoteProof d ∧ e.HoleFree ∧ elaborate e = .ok d' ∧ accepts d' :=
  ⟨_, d, rfl, holeFree d, quote_exact d h, valid⟩

theorem same_validator (env : Proof.Environment) (claim : Claim) (name : Lean.Name)
    (d : Proof.Certificate) (h : InBounds d) :
    (elaborate (quoteProof d)).map (fun c => validate env claim c name) =
      .ok (validate env claim d name) := by
  rw [quote_exact d h]
  rfl

run_meta Svr.audit [``holeFree, ``roundtrip_head, ``quote_exact, ``relative_complete,
  ``same_validator]

end Svr.Evidence
