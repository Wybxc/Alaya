import Svr.Semantics.Run
import Svr.Logic.Borrow.Schedule
import LifetimeLogic.Realization

/-! Connect the physical events of the CFG machine to the language-independent
lifetime protocol. The machine imports no part of this interpretation. -/
namespace Svr.Logic
open Svr.Rust Svr.Semantics LifetimeLogic

def reference (loans : Svr.Spec.Schedule) (b : Binding) : Reference :=
  let id := match b.origin with
    | .input n => Token.input n
    | .borrowed pc => Token.loan (reservation loans pc)
    | .raw n => Token.projection n
  ⟨id, b.holder, ⟨b.base,b.width⟩⟩

/-- Retain all bindings for outstanding capabilities, including the provenance
of suspended parents whose pointer registers have gone out of scope. Access
to such a register still fails in the physical address operation. -/
def liveRefs (loans : Svr.Spec.Schedule) (c : Control) (ps : Permissions) : List Reference :=
  (c.refs.filter fun r => ps.any (·.holder == r.holder)).map (reference loans)

def Initialized (c : Control) (ps : Permissions) :=
  ∀ p ∈ ps, ∀ i ∈ List.range p.view.width, p.view.base + i ∈ c.storage.initialized

def Covers (loans : Svr.Spec.Schedule) (b : Body) (c : Control) (ps : Permissions) :=
  Agrees b.slots.length (liveRefs loans c ps) ps ∧ Initialized c ps

instance (loans : Svr.Spec.Schedule) (b : Body) (c : Control) (ps : Permissions) : Decidable (Covers loans b c ps) := by
  unfold Covers Initialized
  infer_instance

theorem Covers.realizes {loans : Svr.Spec.Schedule} {b : Body} {c : Control} {ps : Permissions}
    (h : Covers loans b c ps) (k : Region) (s : Store) :
    Realizes k b.slots.length (cells k b.slots.length s) s (liveRefs loans c ps) ps :=
  Agrees.realizes h.1 k s

/-- Dereferencing requires both a physical register and a logical capability.
Together they locate the initialized cells of the actual allocation. -/
theorem Covers.located {loans b c ps} (h : Covers loans b c ps) (k : Region) (s : Store)
    {shared : Bool} {holder offset width : Nat} {owner : Option Token} {span : Span}
    (physical : address c.storage c.refs ⟨some holder, offset⟩ width = .ok span.base)
    (access : Permitted ps shared (some holder) offset width owner span) :
    ∃ r ∈ c.refs, r.holder = holder ∧ Local.pointer holder ∉ c.storage.vacant ∧
      owner = some (reference loans r).token ∧ span.Inside ⟨r.base, r.width⟩ ∧
      ∀ i < width, span.base+i ∈ c.storage.initialized ∧
        cells k b.slots.length s ⟨k,span.base+i⟩ = some (s (span.base+i)) := by
  obtain ⟨r, mem, eq, token, within, read⟩ := (h.realizes k s).located access
  obtain ⟨reg, active, rfl⟩ := List.mem_map.mp mem
  refine ⟨reg, (List.mem_filter.mp active).1, eq, ?_, token, within, ?_⟩
  · intro dead
    rw [retired_register dead] at physical
    contradiction
  · intro i lt
    refine ⟨?_, read i lt⟩
    rcases access.1 with ⟨bad, _⟩ | ⟨p, hp, _, _, _, inside, rfl⟩
    · contradiction
    · simpa only [Nat.add_assoc] using h.2 p hp (offset+i) (List.mem_range.mpr (by omega))

/-- Bits left by a previous borrow give no permission to use the register. -/
theorem absent_forbids {ps : Permissions} {holder offset width : Nat} {shared owner span}
    (absent : ∀ p ∈ ps, p.holder ≠ holder) :
    ¬Permitted ps shared (some holder) offset width owner span := by
  intro permitted
  rcases permitted.1 with ⟨bad, _⟩ | ⟨p, hp, eq, _⟩
  · contradiction
  exact absent p hp (Option.some.inj eq).symm

def roots (b : Body) : Permissions :=
  b.cfg.layout.roots.reverse.map fun r =>
    ⟨.input r.holder, none, r.holder, ⟨r.base,r.width⟩, ⟨r.base,r.width⟩, true⟩

def acquire (b : Body) : List Operation :=
  b.cfg.layout.roots.map fun r =>
    .borrow (.input r.holder) r.holder none r.base ⟨r.base,r.width⟩ true

/-- A trace must account for every event in order. In particular an end
request first closes the live children, never the parent of a live child. -/
inductive Permits : Permissions → Notices → Permissions → Prop where
  | nil (ps) : Permits ps [] ps
  | cons {ps qs rs e es} : Trace ps (operations ps e) qs → Permits qs es rs →
      Permits ps (e :: es) rs

theorem Permits.append {ps qs rs : Permissions} {es more : Notices}
    (a : Permits ps es qs) (b : Permits qs more rs) : Permits ps (es ++ more) rs := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

/-- Observations use the state *at the expiration point*. The input to
a caller and the return from its callee need not have the same values. -/
inductive Observations (k : Region) (s : Store) :
    Permissions → Notices → Permissions → List (FinalValue Int) → Prop where
  | nil (ps) : Observations k s ps [] ps []
  | cons {ps qs rs e es now later} :
      Observed k s ps (operations ps e) qs now → Observations k s qs es rs later →
      Observations k s ps (e :: es) rs (now ++ later)

theorem Permits.observe {ps qs : Permissions} {es : Notices}
    (h : Permits ps es qs) (s : Store) (k : Region) :
    ∃ finals, Observations k s ps es qs finals := by
  induction h with
  | nil => exact ⟨[], .nil _⟩
  | cons h _ ih =>
    obtain ⟨_, left⟩ := h.observe k s
    obtain ⟨_, right⟩ := ih
    exact ⟨_, .cons left right⟩

theorem Observations.permits {ps qs es k s finals} (h : Observations k s ps es qs finals) :
    Permits ps es qs := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step.trace ih

theorem Observations.reads {ps qs es k s finals} (h : Observations k s ps es qs finals)
    {v : FinalValue Int} (mem : v ∈ finals) :
    v.region = k ∧ v.data = (List.range v.view.width).map (fun i => s (v.view.base + i)) := by
  induction h with
  | nil => contradiction
  | cons step _ ih =>
    rcases List.mem_append.mp mem with now | later
    · exact step.reads now
    · exact ih later

/-- NLL may list loans absent from this branch. Only live loans are
observed and their children end first, before any other instruction event. -/
theorem Observations.expiry {ps qs es k s finals ids}
    (h : Observations k s ps (.expire ids :: es) qs finals) :
    ∃ now later rs, finals = now ++ later ∧
      now.map FinalValue.id = Permissions.ending ps ids ∧
      Trace ps (operations ps (.expire ids)) rs ∧ Observations k s rs es qs later := by
  cases h with
  | cons first rest =>
    refine ⟨_, _, _, rfl, ?_, first.trace, rest⟩
    rw [first.ids]
    simp [operations, List.filterMap_map, Function.comp_def, releasedId]

/-- A running instruction is justified in the store at its program point.
The owner chooses an allocation identity independently of rustc region IDs. -/
structure AtPoint (loans : Svr.Spec.Schedule) (b : Body) (c : Control) (s : Store)
    (ps : Permissions) (es : Events) (qs : Permissions) : Prop where
  memory : ∀ k, Realizes k b.slots.length (cells k b.slots.length s) s (liveRefs loans c ps) ps
  initialized : Initialized c ps
  releases : ∀ k, ∃ finals, Observations k s ps (auditStep loans c.pc es) qs finals

theorem Covers.atPoint {loans b c ps es qs} (h : Covers loans b c ps)
    (p : Permits ps (auditStep loans c.pc es) qs) (s : Store) :
    AtPoint loans b c s ps es qs :=
  ⟨fun k => h.realizes k s, h.2, p.observe s⟩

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
