import Alaya.Proof.Acceptance
import Alaya.Syntax.Comparison
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.Delta

/-! Recover the judgments of individual instructions from a successful
compilation. This is an optional postcondition of the existing compiler.
No history is read from the producer or retained by the validator. -/

namespace Alaya.Proof

variable {s : Signature} {r : Resolver s} {tr : Translation} {claim : Claim}
    {rules : Acceptance.RuleArguments} {d : Certificate} {value : Lean.Expr}

private def Keeps {α : Type} (start stop : Array α) : Prop :=
  ∀ (j : Nat) x, start[j]? = some x → stop[j]? = some x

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

theorem Frame.push_context {f g : Frame} {e : Extension} (ok : f.push tr e = .ok g) :
    g.ctx = f.ctx.extend e := by
  cases e <;> simp only [push] at ok <;>
    obtain ⟨_, _, last⟩ := bindOk ok <;> cases last <;> rfl

private theorem frameLoop {α : Type} {xs : List α} {start stop : Frame} (ext : α → Extension)
    (ok : (forIn xs start fun x f => do return .yield (← f.push tr (ext x))) =
      (Except.ok stop : Except String Frame)) :
    stop.ctx = xs.foldl (fun c x => c.extend (ext x)) start.ctx := by
  induction xs generalizing start with
  | nil => rw [List.forIn_nil] at ok; cases ok; rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨next, step, tail⟩ := bindOk ok
    obtain ⟨f, pushed, yield⟩ := bindOk step
    cases yield
    rw [List.foldl_cons, ← Frame.push_context pushed]
    exact ih tail

private theorem varsLoop (xs ys : List RawTy) :
    xs.foldl (fun c x => c.extend (.variableOf x)) (LocalContext.mk ys []) =
      ⟨xs.reverse ++ ys, []⟩ := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc]
    exact ih (x :: ys)

private theorem hypsLoop (xs : List Raw) (g : LocalContext) :
    xs.foldl (fun c x => c.extend (.assumption x)) g =
      ⟨g.vars, xs.reverse ++ g.hypotheses⟩ := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc, ih]
    rfl

theorem Frame.root_context {ctx : LocalContext} {root : Frame}
    (ok : Frame.root tr ctx = .ok root) : root.ctx = ctx := by
  unfold Frame.root at ok
  obtain ⟨frame, vars, more⟩ := bindOk ok
  obtain ⟨out, hyps, last⟩ := bindOk more
  cases last
  rw [frameLoop Extension.assumption hyps, frameLoop Extension.variableOf vars,
    hypsLoop, varsLoop]
  simp

private theorem foldChecked {A B : Type} {xs : Array A} {start stop : Array B}
    {f : A → Array B → CheckedResult (ForInStep (Array B))}
    (ok : forIn xs start f = .ok stop)
    (P : A → Array B → B → Prop)
    (push : ∀ x ys next, f x ys = .ok next →
      ∃ z, next = .yield (ys.push z) ∧ P x ys z) :
    stop.size = start.size + xs.size ∧ Keeps start stop ∧
    ∀ p ∈ xs.toList.zipIdx start.size, ∃ ys z, ys.size = p.2 ∧
      Keeps ys stop ∧ stop[p.2]? = some z ∧ P p.1 ys z := by
  rw [← Array.forIn_toList] at ok
  rw [← Array.length_toList (xs := xs)]
  generalize xs.toList = list at ok ⊢
  induction list generalizing start with
  | nil =>
    simp only [List.forIn_nil] at ok
    cases ok
    exact ⟨rfl, fun _ _ h => h, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨res,h,rest⟩ := bindOk ok
    obtain ⟨z,rfl,step⟩ := push x start res h
    obtain ⟨size,keep,tail⟩ := ih (start := start.push z) rest
    have initial : Keeps start stop := by
      intro j a ha
      have bound := (Array.getElem?_eq_some_iff.mp ha).choose
      exact keep j a (by simpa [Array.getElem?_push, Nat.ne_of_lt bound] using ha)
    simp only [Array.size_push] at size tail
    refine ⟨by rw [List.length_cons]; omega, initial, ?_⟩
    simp only [List.zipIdx_cons, List.forall_mem_cons]
    exact ⟨⟨start, z, rfl, initial, keep _ _ (by simp), step⟩, tail⟩

/-- A successful instruction saw exactly the preceding nodes and the
original checking context. The result describes an actual entry in the
completed table, including the generated Lean expression. -/
structure Visit (r : Resolver s) (tr : Translation) (rules : Acceptance.RuleArguments)
    (frames : Array Frame) (nodes : Array Node) (i : StepId) (x : Step)
    (c : AtStep s) (v : Node) : Prop where
  resolver : c.resolver = r
  translation : c.tr = tr
  allowed : c.allowed = rules
  scopes : c.frames = frames
  scope : c.scope = x.scope
  frame : frames[x.scope]? = some c.frame
  variables : c.frame.ctx.vars.mapM (RawTy.checkUsing c.resolver.types c.tr.params.size) = .ok c.vars
  index : c.nodes.size = i
  previous : ∀ (j : StepId) h, c.nodes[j]? = some h → nodes[j]? = some h
  stored : nodes[i]? = some v
  placed : v.scope = x.scope
  inferred : c.infer x.rule = .ok (v.statement, v.proof)
  checked : ∃ t, c.resolver.checkAs c.tr.params.size c.vars v.statement .prop = .ok t

/-- The declared parent, binder and resulting context of a child scope.
Extending by a variable shifts the parent's hypotheses. -/
def Extends (frames : Array Frame) (i : ScopeId) (sc : Scope) : Prop :=
  sc.parent < i ∧ ∃ parent child, frames[sc.parent]? = some parent ∧ frames[i]? = some child ∧
    child.origin = some sc ∧ child.ctx = parent.ctx.extend sc.extension

/-- The index of every frame parent, all intermediate judgments, and
the exact conclusion closed over the original root context. -/
structure History (r : Resolver s) (tr : Translation) (claim : Claim)
    (rules : Acceptance.RuleArguments) (d : Certificate) (value : Lean.Expr) where
  root : Frame
  frames : Array Frame
  nodes : Array Node
  final : Node
  initial : Frame.root tr claim.context = .ok root
  first : frames[0]? = some root
  frameCount : frames.size = 1 + d.scopes.size
  children : ∀ p ∈ d.scopes.toList.zipIdx 1, Extends frames p.2 p.1
  nodeCount : nodes.size = d.steps.size
  steps : ∀ p ∈ d.steps.toList.zipIdx,
    ∃ c v, Visit r tr rules frames nodes p.2 p.1 c v
  conclusion : nodes[d.conclusion]? = some final
  closed : final.scope = 0
  target : final.statement = claim.target
  result : value = root.close claim.params final.proof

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

theorem compile_history (ok : compile r tr claim rules d = .ok value) :
    Nonempty (History r tr claim rules d value) := by
  unfold compile at ok
  obtain ⟨root,initial,start⟩ := bindOk ok
  obtain ⟨frames,hf,next⟩ := bindOk start
  obtain ⟨nodes,hn,last⟩ := bindOk next
  obtain ⟨frameSize,first,children⟩ := foldChecked hf (fun x fs child =>
      ∀ table, Keeps fs table → table[fs.size]? = some child → Extends table fs.size x) (by
    intro scope fs res success
    obtain ⟨frame,checked,eq⟩ := bindOk success
    have good := mapOk checked
    unfoldChecks good
    split at good
    · rename_i parent lookup
      have reached : ∃ child, parent.push tr scope.extension = .ok child ∧
          {child with origin := some scope} = frame := by
        dsimp only at good
        split at good
        · obtain ⟨_, _, mid⟩ := bindOk good
          obtain ⟨child, pushed, done⟩ := bindOk mid
          cases done
          exact ⟨child, pushed, rfl⟩
        · obtain ⟨_, _, step⟩ := bindOk good
          obtain ⟨_, _, mid⟩ := bindOk step
          obtain ⟨child, pushed, done⟩ := bindOk mid
          cases done
          exact ⟨child, pushed, rfl⟩
      obtain ⟨child,pushed,rfl⟩ := reached
      cases eq
      refine ⟨_, rfl, ?_⟩
      intro table previous stored
      exact ⟨(Array.getElem?_eq_some_iff.mp lookup).choose,
        parent, _, previous _ _ lookup, stored, rfl, Frame.push_context (g := child) pushed⟩
    · contradiction)
  obtain ⟨nodeSize,_,uses⟩ := foldChecked hn (fun x ns h =>
      ∀ nodes, Keeps ns nodes → nodes[ns.size]? = some h →
        ∃ c, Visit r tr rules frames nodes ns.size x c h) (by
    intro step ns res success
    obtain ⟨entry,checked,eq⟩ := bindOk success
    have good := mapOk checked
    unfoldChecks good
    split at good
    · rename_i frame lookup
      obtain ⟨vars,hvars,mid⟩ := bindOk good
      obtain ⟨⟨p, proof⟩,inferred,done⟩ := bindOk mid
      obtain ⟨t,typed,endOk⟩ := bindOk done
      cases endOk
      cases eq
      refine ⟨_, rfl, ?_⟩
      intro table previous stored
      exact ⟨⟨⟨r, tr, rules, frames, ns⟩, step.scope, frame, vars⟩, rfl, rfl, rfl, rfl, rfl,
        lookup, mapOk hvars, rfl, previous, stored, rfl, inferred, t, mapOk typed⟩
    · contradiction)
  dsimp only at last
  split at last
  · rename_i final lookup
    simp only [beq_iff_eq] at last
    split at last
    · rename_i closed
      simp only [bind, Except.bind, pure, Except.pure] at last
      split at last
      · rename_i target
        cases last
        refine ⟨⟨root, frames, nodes, final, mapOk initial, first _ _ (by rfl),
          frameSize, ?_, by simpa using nodeSize, ?_, lookup, closed, target, rfl⟩⟩
        · intro p mem
          obtain ⟨fs, _, size, prior, stored, extend⟩ := children p mem
          rw [← size] at stored ⊢
          exact extend frames prior stored
        · intro p mem
          obtain ⟨ns, v, size, prior, stored, visit⟩ := uses p mem
          rw [← size] at stored ⊢
          obtain ⟨c, observed⟩ := visit nodes prior stored
          exact ⟨c, v, observed⟩
      · contradiction
    · contradiction
  · contradiction

/-- A logical hypothesis comes from an actual entry at the given
de Bruijn index. The associated proof is the corresponding bound variable. -/
theorem AtStep.hypothesis {c : AtStep s} {i : Nat} {out : Raw} {proof : Lean.Expr}
    (ok : c.infer (.hyp i) = .ok (out, proof)) :
    c.frame.ctx.hypotheses[i]? = some out ∧
    ∃ j, c.frame.hyps[i]? = some j ∧ proof = .bvar j := by
  rw [AtStep.infer] at ok
  split at ok
  · rename_i p read
    split at ok
    · rename_i j slot
      cases ok
      exact ⟨read, j, slot, rfl⟩
    · contradiction
  · contradiction

namespace History
variable (h : History r tr claim rules d value)

theorem parents (h : History r tr claim rules d value) :
    ∀ p ∈ d.scopes.toList.zipIdx 1, p.1.parent < p.2 :=
  fun p mem => (h.children p mem).1

theorem child {i : Nat} {sc : Scope} (read : d.scopes[i]? = some sc) :
    Extends h.frames (i + 1) sc := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp read
  have hl : i < (d.scopes.toList.zipIdx 1).length := by simpa using hi
  exact h.children _ (by simpa [Nat.add_comm] using List.getElem_mem hl)

theorem visit {i : StepId} {x : Step} (read : d.steps[i]? = some x) :
    ∃ c v, Visit r tr rules h.frames h.nodes i x c v := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp read
  have hl : i < d.steps.toList.zipIdx.length := by simpa using hi
  exact h.steps _ (by simpa using List.getElem_mem hl)

/-- Root instructions reconstruct the original variables and hypotheses
in the same order, without a hidden premise. -/
theorem root_context {i : StepId} {x : Step} {c : AtStep s} {v : Node}
    (here : Visit r tr rules h.frames h.nodes i x c v) (root : x.scope = 0) :
    c.frame.ctx = claim.context := by
  have lookup := here.frame
  rw [root, h.first] at lookup
  rw [← Option.some.inj lookup]
  exact Frame.root_context h.initial

theorem root_variables {i : StepId} {x : Step} {c : AtStep s} {v : Node}
    (here : Visit r tr rules h.frames h.nodes i x c v) (root : x.scope = 0) :
    claim.context.vars.mapM (RawTy.checkUsing r.types c.tr.params.size) = .ok c.vars := by
  have vars := here.variables
  rw [h.root_context here root, here.resolver] at vars
  exact vars

theorem root_hypothesis {i : StepId} {j : Nat} {c : AtStep s} {v : Node}
    (here : Visit r tr rules h.frames h.nodes i ⟨0, .hyp j⟩ c v) :
    claim.context.hypotheses[j]? = some v.statement := by
  rw [← h.root_context here rfl]
  exact (AtStep.hypothesis (i := j) here.inferred).1

theorem retrieve {i : StepId} {x : Step} {v : Node}
    (read : d.steps[i]? = some x) (stored : h.nodes[i]? = some v) :
    ∃ c, Visit r tr rules h.frames h.nodes i x c v := by
  obtain ⟨c, u, atStep⟩ := h.visit read
  rw [atStep.stored] at stored
  cases stored
  exact ⟨c, atStep⟩

/-- A same-scope reference is tied to the actual instruction at
the requested index and to that instruction's exact proof expression. -/
theorem reference {i j : StepId} {x y : Step} {c : AtStep s} {v u : Node}
    (here : Visit r tr rules h.frames h.nodes i x c v)
    (read : d.steps[j]? = some y) (cited : c.same j = .ok u) :
    j < i ∧ y.scope = x.scope ∧ ∃ earlier, Visit r tr rules h.frames h.nodes j y earlier u := by
  unfold AtStep.same at cited
  obtain ⟨w, node, done⟩ := bindOk cited
  unfold AtStep.node at node
  split at node
  · rename_i stored lookup
    cases node
    simp only [beq_iff_eq] at done
    split at done
    · rename_i same
      cases done
      obtain ⟨earlier, prior⟩ := h.retrieve read (here.previous j _ lookup)
      have lt := (Array.getElem?_eq_some_iff.mp lookup).choose
      rw [here.index] at lt
      exact ⟨lt, prior.placed.symm.trans (same.trans here.scope), earlier, prior⟩
    · contradiction
  · contradiction

end History

namespace Acceptance

variable {env : Environment} {session : Session} {w w' : World} {name : Lean.Name}
  {decl : Lean.Declaration}

private theorem pushCount {xs : List Nat} {start stop : Array Lean.Expr}
    {f : Nat → Array Lean.Expr → Lean.MetaM (ForInStep (Array Lean.Expr))}
    (ok : Runs session (forIn xs start f) w stop w')
    (push : ∀ i a, ∃ e, f i a = pure (.yield (a.push e))) :
    stop.size = start.size + xs.length := by
  induction xs generalizing w start with
  | nil =>
    rw [List.forIn_nil] at ok
    rw [(pure_ok ok).1]
    rfl
  | cons i xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨item, u, first, rest⟩ := bind_ok ok
    obtain ⟨e, init⟩ := push i start
    rw [init] at first
    obtain ⟨rfl, rfl⟩ := pure_ok first
    have more := ih (start := start.push e) rest
    rw [Array.size_push] at more
    rw [List.length_cons]
    omega

theorem translation_size (ok : Runs session (Translation.build env claim) w tr w') :
    tr.params.size = claim.params := by
  unfold Translation.build at ok
  obtain ⟨_, _, _, more⟩ := bind_ok ok
  obtain ⟨_, _, _, more⟩ := bind_ok more
  obtain ⟨_, _, _, more⟩ := bind_ok more
  obtain ⟨params, _, steps, done⟩ := bind_ok more
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at steps
  have size := pushCount steps (fun i a => ⟨_, rfl⟩)
  rw [← (pure_ok done).1]
  simpa [Std.Legacy.Range.size] using size

theorem Compiled.history (compiled : Compiled env claim d) :
    ∃ (reg : ValidRegistry env.model) (tr : Translation) (rules : RuleArguments) (value : Lean.Expr),
      env.registry claim = .ok reg ∧ Nonempty (History reg.resolver tr claim rules d value) := by
  obtain ⟨reg, tr, rules, value, registry, ok⟩ := compiled
  exact ⟨reg, tr, rules, value, registry, compile_history ok⟩

/-- The validated history is for the actual generated theorem. Its
translation has the number of type parameters from the external claim. -/
theorem validated_history (accepted : Runs session (validate env claim d name) w (.ok decl) w') :
    ∃ (reg : ValidRegistry env.model) (tr : Translation) (rules : RuleArguments)
        (value ty : Lean.Expr), env.registry claim = .ok reg ∧ tr.params.size = claim.params ∧
      decl = .thmDecl {name, levelParams := [], type := ty, value} ∧
      Nonempty (History reg.resolver tr claim rules d value) := by
  obtain ⟨_, built, _⟩ := validated_trace accepted
  obtain ⟨reg, _, _, rules, tr, value, ty, _, _, registry, _, _, _, translated,
    compiled, _, eq⟩ := built
  exact ⟨reg, tr, rules, value, ty, registry, translation_size translated, eq,
    compile_history compiled⟩

end Acceptance

end Alaya.Proof
