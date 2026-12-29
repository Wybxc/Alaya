import Svr.Semantics
import LifetimeLogic.Realization

/-! Connect the physical events of the CFG machine to the language-independent
lifetime protocol. The machine imports no part of this interpretation. -/
namespace Svr.Logic
open Svr.Rust Svr.Semantics LifetimeLogic

def reference (b : Binding) : Reference :=
  let id := match b.origin with
    | .input n => Token.input n
    | .loan n => Token.loan n
    | .projection n => Token.projection n
  ⟨id, b.holder, ⟨b.base,b.width⟩⟩

def Covers (b : Body) (c : Control) (ps : Permissions) :=
  Agrees b.slots.length (c.refs.map reference) ps

instance (b : Body) (c : Control) (ps : Permissions) : Decidable (Covers b c ps) := by
  unfold Covers; infer_instance

theorem Covers.realizes {b : Body} {c : Control} {ps : Permissions}
    (h : Covers b c ps) (k : Region) (s : Store) :
    Realizes k b.slots.length (cells k b.slots.length s) s (c.refs.map reference) ps :=
  Agrees.realizes h k s

def roots (b : Body) : Permissions :=
  b.cfg.layout.roots.reverse.map fun r =>
    ⟨.input r.holder, none, r.holder, ⟨r.base,r.width⟩, ⟨r.base,r.width⟩, true⟩

def acquire (b : Body) : List Operation :=
  b.cfg.layout.roots.map fun r =>
    .borrow (.input r.holder) r.holder none r.base ⟨r.base,r.width⟩ true

def operations (ps : Permissions) : Event → List Operation
  | .expire ids => (Permissions.ending ps ids).map Operation.release
  | .activate id => [.activate id]
  | .access kind p base width => [.access (kind == .read) p.holder p.offset ⟨base,width⟩]
  | .reserve id h p base width ready =>
    [.borrow (.loan id) h p.holder p.offset ⟨base,width⟩ ready]
  | .seal h p base => [.borrow (.projection h) h p.holder p.offset ⟨base,1⟩ false]
  | .recover src dst => [.recover src dst]
  | .transfer src dst i => [.move src dst (i.map (⟨·,1⟩))]

/-- A trace must account for every event in order. In particular an end
request first closes the live children, never the parent of a live child. -/
inductive Permits : Permissions → Events → Permissions → Prop where
  | nil (ps) : Permits ps [] ps
  | cons {ps qs rs e es} : Trace ps (operations ps e) qs → Permits qs es rs →
      Permits ps (e :: es) rs

theorem Permits.append {ps qs rs : Permissions} {es more : Events}
    (a : Permits ps es qs) (b : Permits qs more rs) : Permits ps (es ++ more) rs := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

/-- Observations use the state *at the expiration point*. The input to
a caller and the return from its callee need not have the same values. -/
inductive Observations (k : Region) (s : Store) :
    Permissions → Events → Permissions → List (FinalValue Int) → Prop where
  | nil (ps) : Observations k s ps [] ps []
  | cons {ps qs rs e es now later} :
      Observed k s ps (operations ps e) qs now → Observations k s qs es rs later →
      Observations k s ps (e :: es) rs (now ++ later)

theorem Permits.observe {ps qs : Permissions} {es : Events}
    (h : Permits ps es qs) (k : Region) (s : Store) :
    ∃ finals, Observations k s ps es qs finals := by
  induction h with
  | nil => exact ⟨[], .nil _⟩
  | cons h _ ih =>
    obtain ⟨_, left⟩ := h.observe k s
    obtain ⟨_, right⟩ := ih
    exact ⟨_, .cons left right⟩

/-- A returning reference may retain exactly one chain of ready capabilities,
ending at the original owner. All siblings must already have been released. -/
def Chain (root : Nat) : Token → Permissions → Prop
  | _, [] => False
  | token, [p] => p.token = token ∧ p.ready = true ∧ p.parent = none ∧ p.token = .input root
  | token, p :: q :: ps =>
    p.token = token ∧ p.ready = true ∧ p.parent = some q.token ∧ Chain root q.token (q :: ps)

instance chainDec (root : Nat) (token : Token) (ps : Permissions) : Decidable (Chain root token ps) :=
  match ps with
  | [] => isFalse id
  | [p] =>
    show Decidable (p.token = token ∧ p.ready = true ∧ p.parent = none ∧ p.token = .input root)
      from inferInstance
  | p :: q :: ps =>
    have := chainDec root q.token (q :: ps)
    show Decidable (p.token = token ∧ p.ready = true ∧ p.parent = some q.token ∧
      Chain root q.token (q :: ps)) from inferInstance

def Returned (layout : Layout) (ps : Permissions) : Prop :=
  if layout.returnsRef then
    match layout.roots, ps with
    | [r], p :: more =>
      p.holder = 0 ∧ p.view.width = 1 ∧ p.view.Inside ⟨r.base,r.width⟩ ∧
        Chain r.holder p.token (p :: more)
    | _, _ => False
  else ∀ p ∈ ps, p.parent = none ∧ p.ready = true ∧ (match p.token with
    | .input _ => true
    | _ => false) = true

instance (layout : Layout) (ps : Permissions) : Decidable (Returned layout ps) := by
  unfold Returned
  split
  · split <;> infer_instance
  · infer_instance

end Svr.Logic
