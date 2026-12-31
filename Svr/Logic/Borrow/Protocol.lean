import Svr.Semantics.Run
import Svr.Logic.Derived.Observation
import Svr.Logic.Borrow.Schedule
import Svr.Logic.Places.State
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
  ∀ p ∈ ps, LocationType.Full c.storage p.view

def Covers (loans : Svr.Spec.Schedule) (b : Body) (c : Control) (ps : Permissions) :=
  Agrees b.fields.length (liveRefs loans c ps) ps ∧ Initialized c ps ∧
    ∀ r ∈ c.registers, Memory.RegisterFits b r

instance (loans : Svr.Spec.Schedule) (b : Body) (c : Control) (ps : Permissions) : Decidable (Covers loans b c ps) := by
  unfold Covers Initialized
  infer_instance

/-- Each capability points into the current Radium allocations. The
observation of every live field is justified by its bytes and decoder. -/
def observeCells (h : Radium.Heap) (f : Frame) (i : Nat) := (Fields.load h f.fields i).getD 0

def Resident (h : Radium.Heap) (f : Frame) (i : Nat) (z : Int) :=
  ∃ x v, f.fields[i]? = some x ∧ Svr.Logic.Memory.At h x.region v ∧
    x.type.decode v = some z

structure Realization (loans : Svr.Spec.Schedule) (b : Body) (c : Control)
    (h : Radium.Heap) (f : Frame) (ps : Permissions) : Prop where
  covers : Covers loans b c ps
  ready : Svr.Logic.Memory.Ready h f.fields
  pointers : ∀ r ∈ c.registers, Memory.PointsInto b f r
  contents : ∀ i ∈ c.storage.initialized, Resident h f i (observeCells h f i)

theorem Covers.realizes {loans b c ps f h s} (cov : Covers loans b c ps)
    (physical : Svr.Logic.Memory.Holds b f h c s) : Realization loans b c h f ps := by
  refine ⟨cov,physical.ready,fun r hr => physical.placed.pointer (cov.2.2 r hr),?_⟩
  intro i hi
  obtain ⟨x,hx,r⟩ := Svr.Logic.Memory.Knows.field physical.known hi
  obtain ⟨_,v,a⟩ := physical.ready.valid _ (List.mem_of_getElem? hx)
  refine ⟨x,v,hx,a,?_⟩
  simpa [observeCells,physical.known i hi, Field.load,a.read] using r

/-- Dereferencing requires a physical register and a logical capability. -/
theorem Covers.located {loans b c ps f h} (p : Realization loans b c h f ps)
    {shared : Bool} {holder offset width : Nat} {owner : Option Token} {span : Span}
    (physical : address c.storage c.refs ⟨some holder, offset⟩ width = .ok span.base)
    (access : Permitted ps shared (some holder) offset width owner span) :
    ∃ r ∈ c.refs, r.holder = holder ∧ holder ∉ c.storage.vacant ∧
      Memory.PointsInto b f r ∧ owner = some (reference loans r).token ∧ span.Inside ⟨r.base, r.width⟩ ∧
      ∀ i < width, span.base+i ∈ c.storage.initialized ∧
        Resident h f (span.base+i) (observeCells h f (span.base+i)) := by
  rcases access.1 with ⟨bad, _⟩ | ⟨perm, hp, eq, _, _, token, le, rfl⟩
  · contradiction
  have mem : perm.reference ∈ liveRefs loans c ps :=
    p.covers.1.2.symm ▸ List.mem_map_of_mem hp
  obtain ⟨reg, active, same⟩ := List.mem_map.mp mem
  have view : LifetimeLogic.Span.mk reg.base reg.width = perm.view :=
    congrArg Reference.view same
  have holderEq : reg.holder = holder :=
    (congrArg Reference.holder same).trans (Option.some.inj eq).symm
  have present : holder ∉ c.storage.vacant := by
    intro dead
    rw [retired_register dead] at physical
    contradiction
  have regMem := (List.mem_filter.mp active).1
  refine ⟨reg,regMem,holderEq,present,p.pointers reg ?_,?_,?_,?_⟩
  · simp [Control.registers,regMem,holderEq,present]
  · rw [same]; exact token
  · rw [view]; simp only [Span.Inside]; constructor <;> omega
  · intro i lt
    have init := p.covers.2.1 perm hp (perm.view.base + (offset+i))
      (LocationType.mem_fields.mpr (by omega))
    rw [← Nat.add_assoc] at init
    exact ⟨init,p.contents _ init⟩

/-- Bits left by a previous borrow give no permission to use the register. -/
theorem absent_forbids {ps : Permissions} {holder offset width : Nat} {shared owner span}
    (absent : ∀ p ∈ ps, p.holder ≠ holder) :
    ¬Permitted ps shared (some holder) offset width owner span := by
  intro permitted
  rcases permitted.1 with ⟨bad, _⟩ | ⟨p, hp, eq, _⟩
  · contradiction
  exact absent p hp (Option.some.inj eq).symm

def roots (b : Body) : Permissions :=
  b.cfg.signature.bindings.reverse.map fun r =>
    ⟨.input r.holder, none, r.holder, ⟨r.base,r.width⟩, ⟨r.base,r.width⟩, true,
      b.cfg.declarations[r.holder]?.any RustType.sharedRef⟩

def acquire (b : Body) : List Operation :=
  b.cfg.signature.bindings.map fun r =>
    .borrow (.input r.holder) r.holder none r.base ⟨r.base,r.width⟩ true
      (b.cfg.declarations[r.holder]?.any RustType.sharedRef)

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
inductive Observations (k : Region) (s : Nat → Int) :
    Permissions → Notices → Permissions → List (FinalValue Int) → Prop where
  | nil (ps) : Observations k s ps [] ps []
  | cons {ps qs rs e es now later} :
      Observed k s ps (operations ps e) qs now → Observations k s qs es rs later →
      Observations k s ps (e :: es) rs (now ++ later)

theorem Permits.observe {ps qs : Permissions} {es : Notices}
    (h : Permits ps es qs) (s : Nat → Int) (k : Region) :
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

private def noRelease : Notice → Prop
  | .perform op => releasedId op = none
  | .expire _ => False

private theorem noFinals {k s ps qs es finals} (h : Observations k s ps es qs finals)
    (safe : ∀ e ∈ es, noRelease e) : finals = [] := by
  induction h with
  | nil => rfl
  | @cons ps qs rs e es now later step _ ih =>
    have first := safe e (by simp)
    have next := ih (fun x hx => safe _ (by simp [hx]))
    have ids := step.ids
    cases e with
    | expire => contradiction
    | perform op =>
      change releasedId op = none at first
      simp [operations, first] at ids
      simp [ids,next]

theorem Observations.live {k s ps qs loans pc es finals}
    (h : Observations k s ps (auditStep loans pc es) qs finals)
    {v : FinalValue Int} (mem : v ∈ finals) :
    ∃ p ∈ ps, p.token = .loan v.id ∧ v.view = p.view := by
  have safe : ∀ e ∈ requests loans es, noRelease e := by
    intro e he
    obtain ⟨event,_,rfl⟩ := List.mem_map.mp he
    cases event <;> rfl
  have activations : ∀ e ∈ loans.filterMap (fun loan =>
      if loan.activation == some pc then some (Notice.perform (.activate loan.id)) else none)
        ++ requests loans es, noRelease e := by
    intro e he
    rcases List.mem_append.mp he with a | b
    · obtain ⟨l,_,eq⟩ := List.mem_filterMap.mp a
      split at eq <;> cases eq
      rfl
    · exact safe e b
  simp only [auditStep,enter,List.append_assoc] at h
  split at h
  · rw [noFinals h activations] at mem; contradiction
  · cases h with
    | cons step rest =>
      rw [noFinals rest activations,List.append_nil] at mem
      exact step.released (is := Permissions.ending ps _) rfl mem

/-- Releases are observations of the current heap before this step.
The result includes a physical witness for every byte range observed. -/
structure AtPoint (loans : Svr.Spec.Schedule) (b : Body) (c : Control)
    (h : Radium.Heap) (f : Frame) (ps : Permissions) (es : Events) (qs : Permissions) : Prop where
  memory : Realization loans b c h f ps
  releases : ∀ k, ∃ finals, Observations k (observeCells h f) ps (auditStep loans c.pc es) qs finals

theorem AtPoint.reads {loans b c h f ps es qs k finals}
    (a : AtPoint loans b c h f ps es qs)
    (recorded : Observations k (observeCells h f) ps (auditStep loans c.pc es) qs finals)
    {v : FinalValue Int} (mem : v ∈ finals) :
    v.region = k ∧ ∀ i < v.view.width, ∃ z, v.data[i]? = some z ∧ Resident h f (v.view.base+i) z := by
  obtain ⟨p,hp,_,eq⟩ := recorded.live mem
  obtain ⟨region,data⟩ := recorded.reads mem
  refine ⟨region, ?_⟩
  intro i hi
  refine ⟨_,by rw [data]; simp [hi], a.memory.contents _ ?_⟩
  rw [eq] at hi ⊢
  exact a.memory.covers.2.1 p hp _ (LocationType.mem_fields.mpr (by omega))

theorem Covers.atPoint {loans b c ps es qs f h s} (cov : Covers loans b c ps)
    (p : Permits ps (auditStep loans c.pc es) qs) (physical : Svr.Logic.Memory.Holds b f h c s) :
    AtPoint loans b c h f ps es qs :=
  ⟨cov.realizes physical, p.observe _⟩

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

def Returned (layout : Signature) (ps : Permissions) : Prop :=
  if layout.returnsRef || (layout.result.optionalLoan && ps.head?.any (·.holder == 0)) then
    match layout.bindings, ps with
    | [r], p :: more =>
      p.holder = 0 ∧ p.view.width = (if layout.returnsRef then 1 else r.width) ∧ p.view.Inside ⟨r.base,r.width⟩ ∧
        Chain r.holder p.token (p :: more)
    | _, _ => False
  else ∀ p ∈ ps, p.parent = none ∧ p.ready = true ∧ (match p.token with
    | .input _ => true
    | _ => false) = true

instance (layout : Signature) (ps : Permissions) : Decidable (Returned layout ps) := by
  unfold Returned
  split
  · split <;> infer_instance
  · infer_instance

end Svr.Logic
