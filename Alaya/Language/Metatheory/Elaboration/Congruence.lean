import Alaya.Typing.Completeness
import Alaya.Semantics.Denotation
import Alaya.Language.Audit

/-! Congruence recovery on lexical-slot-expanded Alaya terms. The proof
payload is abstract so two reasons with identical endpoints still have
separate identities. Neither reordering nor dropping a payload is a
successful recovery. -/
namespace Alaya.Language.Congruence
open Alaya

structure Reason (P : Type) where
  lhs : Raw
  rhs : Raw
  evidence : P

inductive Tree (P : Type) where
  | same (t : Raw)
  | given (reason : Reason P)
  | app (fn arg : Tree P)

variable {P : Type}

def Tree.lhs : Tree P → Raw
  | .same t => t
  | .given h => h.lhs
  | .app f x => .app f.lhs x.lhs

def Tree.rhs : Tree P → Raw
  | .same t => t
  | .given h => h.rhs
  | .app f x => .app f.rhs x.rhs

def Tree.reasons : Tree P → List (Reason P)
  | .same _ => []
  | .given h => [h]
  | .app f x => f.reasons ++ x.reasons

/-- Every successful recursive call consumes a prefix of the input.
The remainder is available only for the next subtree. -/
structure Portion (x y : Raw) (input : List (Reason P)) where
  tree : Tree P
  rest : List (Reason P)
  left : tree.lhs = x
  right : tree.rhs = y
  order : tree.reasons ++ rest = input

def read (x y : Raw) (input : List (Reason P)) : Option (Portion x y input) := do
  if he : x = y then return ⟨.same x, input, rfl, he, rfl⟩
  if h : input ≠ [] then
    let r := input.head h
    if hr : r.lhs = x ∧ r.rhs = y then
      return ⟨.given r, input.tail, hr.1, hr.2, List.cons_head_tail h⟩
  match hx : x, hy : y with
  | .app f a, .app g b =>
    let funs ← read f g input
    let args ← read a b funs.rest
    return ⟨.app funs.tree args.tree, args.rest,
      (congr (congrArg Raw.app funs.left) args.left).trans hx.symm,
      (congr (congrArg Raw.app funs.right) args.right).trans hy.symm,
      by rw [Tree.reasons, List.append_assoc, args.order, funs.order]⟩
  | _, _ => none
termination_by structural x

def recover (x y : Raw) (input : List (Reason P)) : Option (Tree P) := do
  if input.isEmpty then none
  else
    let parsed ← read x y input
    if parsed.rest.isEmpty then some parsed.tree else none

theorem exact_inputs {x y : Raw} {input : List (Reason P)} {tree : Tree P}
    (ok : recover x y input = some tree) :
    tree.lhs = x ∧ tree.rhs = y ∧ tree.reasons = input ∧ input ≠ [] := by
  cases h : read x y input with
  | none => simp [recover, h] at ok
  | some parsed =>
    by_cases e : input = []
    · simp [recover, e] at ok
    by_cases r : parsed.rest = []
    · simp [recover, e, h, r] at ok
      subst tree
      exact ⟨parsed.left, parsed.right, by simpa [r] using parsed.order, e⟩
    · simp [recover, e, h, r] at ok

/-- Even two reasons proving the same equality occupy different slots. -/
private def repeated (ids : List Nat) : Option (List Nat) :=
  let call := fun t => Raw.app (.app (.var 2) t) t
  let reasons := ids.map fun i => Reason.mk (.var 1) (.var 0) i
  (recover (call (.var 1)) (call (.var 0)) reasons).map fun t => t.reasons.map Reason.evidence

example : repeated [7, 3] = some [7, 3] := by decide
example : repeated [7] = none := by decide
example : repeated [7, 3, 7] = none := by decide

def Reason.swap (r : Reason P) : Reason P := ⟨r.rhs, r.lhs, r.evidence⟩

/-- For the metatheoretic right-to-left transport argument. The reader
and certificate keep every supplied reason in its original orientation. -/
def Tree.swap : Tree P → Tree P
  | .same t => .same t
  | .given r => .given r.swap
  | .app f x => .app f.swap x.swap

theorem Tree.swap_spec (tree : Tree P) :
    tree.swap.lhs = tree.rhs ∧ tree.swap.rhs = tree.lhs ∧
      tree.swap.reasons = tree.reasons.map Reason.swap := by
  induction tree with
  | same t => exact ⟨rfl, rfl, rfl⟩
  | given r => exact ⟨rfl, rfl, rfl⟩
  | app f x hf hx =>
    simp only [swap, lhs, rhs, reasons, hf.1, hf.2.1, hf.2.2,
      hx.1, hx.2.1, hx.2.2, List.map_append, and_self]

section Semantics

variable {s : Signature} {n : Nat} {Γ : Ctx s n}
  (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)

def Holds (r : Reason P) : Prop :=
  ∃ (a : Ty s.types n) (x y : Term s n Γ a), x.erase = r.lhs ∧ y.erase = r.rhs ∧
    denote I η ρ x = denote I η ρ y

variable (types : (s.types.map TypeDecl.id).Nodup)
  (consts : (s.consts.map Decl.id).Nodup)

include types consts

/-- A common erasure fixes the type under the signature's uniqueness checks. -/
theorem same_type {a b : Ty s.types n} (x : Term s n Γ a) (y : Term s n Γ b)
    (h : x.erase = y.erase) : a = b := by
  have hx := checker_complete types consts x
  have hy := checker_complete types consts y
  rw [h] at hx
  unfold checkAs Resolver.checkAs at hx hy
  cases hc : (Resolver.linear s).check n Γ y.erase with
  | error e => simp [hc, bind, Except.bind] at hx; contradiction
  | ok t =>
    by_cases ha : t.ty = a
    · by_cases hb : t.ty = b
      · exact ha.symm.trans hb
      · simp [hc, bind, Except.bind, hb] at hy; contradiction
    · simp [hc, bind, Except.bind, ha] at hx; contradiction

/-- Construct the right endpoint at the very same type, in the very
same context. No type cast or equation between unrelated meanings is
an input to the application case. -/
theorem Tree.transfer (tree : Tree P)
    (facts : ∀ r ∈ tree.reasons, Holds I η ρ r)
    {a : Ty s.types n} (x : Term s n Γ a) (h : x.erase = tree.lhs) :
    ∃ y : Term s n Γ a, y.erase = tree.rhs ∧ denote I η ρ x = denote I η ρ y := by
  induction tree generalizing a with
  | same t => exact ⟨x, h, rfl⟩
  | given r =>
    obtain ⟨b, u, v, hu, hv, eq⟩ := facts r (.head _)
    have erase : x.erase = u.erase := h.trans hu.symm
    have ab := same_type types consts x u erase
    cases ab
    cases Term.erase_injective types consts erase
    exact ⟨v, hv, eq⟩
  | app f z ihf ihz =>
    cases x with
    | app g w =>
      obtain ⟨hf, hz⟩ := Raw.app.inj h
      obtain ⟨k, hk, eg⟩ := ihf (fun r m => facts r (List.mem_append_left _ m)) g hf
      obtain ⟨v, hv, ew⟩ := ihz (fun r m => facts r (List.mem_append_right _ m)) w hz
      exact ⟨.app k v, congr (congrArg Raw.app hk) hv, by simp [denote, eg, ew]⟩
    | var _ => contradiction
    | const _ _ => contradiction
    | lam _ => contradiction

theorem denote_eq {a : Ty s.types n} (x y : Term s n Γ a)
    (input : List (Reason P)) {tree : Tree P}
    (ok : recover x.erase y.erase input = some tree)
    (facts : ∀ r ∈ input, Holds I η ρ r) :
    denote I η ρ x = denote I η ρ y := by
  obtain ⟨hx, hy, order, _⟩ := exact_inputs ok
  rw [← order] at facts
  obtain ⟨z, hz, e⟩ := tree.transfer I η ρ types consts facts x hx.symm
  have : z = y := Term.erase_injective types consts (hz.trans hy)
  exact this ▸ e

/-- Rewrite a known proposition to the required one. Only the right
endpoint is supplied as a typed, established judgment. The left one is
reconstructed from the displayed path and the oriented premises. -/
theorem transport {goal : Raw} {q : Term s n Γ .prop}
    {input : List (Reason P)} {tree : Tree P}
    (ok : recover goal q.erase input = some tree)
    (facts : ∀ r ∈ input, Holds I η ρ r) (known : denote I η ρ q) :
    ∃ p : Term s n Γ .prop, p.erase = goal ∧ denote I η ρ p := by
  obtain ⟨left, right, order, _⟩ := exact_inputs ok
  obtain ⟨start, finish, used⟩ := tree.swap_spec
  have premise : ∀ r ∈ tree.swap.reasons, Holds I η ρ r := by
    rw [used, order]
    intro r h
    obtain ⟨s, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨a, u, v, hu, hv, eq⟩ := facts s mem
    exact ⟨a, v, u, hv, hu, eq.symm⟩
  obtain ⟨p, hp, eq⟩ := tree.swap.transfer I η ρ types consts premise q (start.trans right).symm
  exact ⟨p, hp.trans (finish.trans left), eq.mp known⟩

end Semantics

run_meta Alaya.Language.audit [``exact_inputs, ``same_type, ``Tree.transfer, ``denote_eq, ``Tree.swap_spec, ``transport]
#print axioms exact_inputs
#print axioms denote_eq
#print axioms transport

end Alaya.Language.Congruence
