import LifetimeLogic.Soundness

/-! A capability graph describes a single allocation. Its generation is
chosen by the owner independently of any compiler region number. Actual
references carry a holder and view. The possibly larger footprint remains
in the authority until the loan ends. -/
namespace LifetimeLogic

def Span.Inside (inner outer : Span) : Prop :=
  outer.base ≤ inner.base ∧ inner.base + inner.width ≤ outer.base + outer.width

instance (a b : Span) : Decidable (a.Inside b) := by unfold Span.Inside; infer_instance

/-- Parents occur strictly later in the list. This gives acyclicity without
requiring siblings to be popped in stack order. -/
def ExtendsGraph (size : Nat) (p : Permission) (older : Permissions) : Prop :=
  p.view.width > 0 ∧ p.view.Inside p.footprint ∧ p.footprint.base + p.footprint.width ≤ size ∧
  (p.parent = none ∨ ∃ q ∈ older, p.parent = some q.token ∧ q.ready = true ∧
    p.footprint.Inside q.view ∧ (q.readOnly = true → p.readOnly = true)) ∧
  ∀ q ∈ older, p.token ≠ q.token ∧ p.holder ≠ q.holder ∧
    (p.parent = q.parent → p.footprint.overlaps q.footprint = false ∨
      (p.readOnly = true ∧ Permissions.blocksRead q = false))

instance (n : Nat) (p : Permission) (ps : Permissions) : Decidable (ExtendsGraph n p ps) := by
  unfold ExtendsGraph
  infer_instance

def Forest (size : Nat) : Permissions → Prop
  | [] => True
  | p :: ps => ExtendsGraph size p ps ∧ Forest size ps

instance forestDec (size : Nat) (ps : Permissions) : Decidable (Forest size ps) :=
  match ps with
  | [] => isTrue trivial
  | p :: ps =>
    have := forestDec size ps
    show Decidable (ExtendsGraph size p ps ∧ Forest size ps) from inferInstance

structure Reference where
  token : Token
  holder : Nat
  view : Span
  deriving DecidableEq

def Permission.reference (p : Permission) : Reference := ⟨p.token, p.holder, p.view⟩

def Agrees (size : Nat) (rs : List Reference) (ps : Permissions) : Prop :=
  Forest size ps ∧ rs = ps.map Permission.reference

instance (n : Nat) (rs : List Reference) (ps : Permissions) : Decidable (Agrees n rs ps) := by
  unfold Agrees; infer_instance

variable {V : Type} {size : Nat} {rs : List Reference} {ps qs : Permissions}

structure Address where
  region : Region
  slot : Nat
  deriving DecidableEq

abbrev Memory (V : Type) := Address → Option V

def cells (k : Region) (size : Nat) (s : Nat → V) : Memory V :=
  fun a => if a.region = k ∧ a.slot < size then some (s a.slot) else none

structure Realizes (k : Region) (size : Nat) (mem : Memory V) (s : Nat → V)
    (rs : List Reference) (ps : Permissions) : Prop where
  graph : Agrees size rs ps
  contents : ∀ i < size, mem ⟨k,i⟩ = some (s i)

theorem Agrees.realizes (h : Agrees size rs ps) (k : Region) (s : Nat → V) :
    Realizes k size (cells k size s) s rs ps :=
  ⟨h, fun i hi => by simp [cells, hi]⟩

theorem Realizes.empty (k : Region) (size : Nat) (s : Nat → V) :
    Realizes k size (cells k size s) s [] [] :=
  Agrees.realizes (show Agrees size [] [] from ⟨trivial, rfl⟩) k s

theorem stale {old now : Region} (h : old.generation ≠ now.generation) (n i : Nat) (s : Nat → V) :
    cells now n s ⟨old,i⟩ = none := by
  have ne : old ≠ now := fun e => h (congrArg Region.generation e)
  simp [cells, ne]

theorem Forest.member (h : Forest size ps) {p : Permission} (hp : p ∈ ps) :
    p.view.Inside p.footprint ∧ p.footprint.base + p.footprint.width ≤ size := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    rcases List.mem_cons.mp hp with rfl | mem
    · exact ⟨h.1.2.1, h.1.2.2.1⟩
    · exact ih h.2 mem

/-- A permitted dereference has a live reference and reads the actual
cell of this allocation. No claim about a future final value is needed. -/
theorem Realizes.located {k : Region} {mem : Memory V} {s : Nat → V}
    (h : Realizes k size mem s rs ps) {shared : Bool} {holder offset width : Nat}
    {owner : Option Token} {span : Span}
    (allowed : Permitted ps shared (some holder) offset width owner span) :
    ∃ r ∈ rs, r.holder = holder ∧ owner = some r.token ∧ span.Inside r.view ∧
      ∀ i < width, mem ⟨k,span.base+i⟩ = some (s (span.base+i)) := by
  rcases allowed.1 with ⟨bad, _⟩ | ⟨p, hp, eq, _, _, token, le, rfl⟩
  · contradiction
  obtain ⟨⟨lo, hi⟩, bound⟩ := h.graph.1.member hp
  refine ⟨p.reference, h.graph.2.symm ▸ List.mem_map_of_mem hp,
    (Option.some.inj eq).symm, token, ?_, ?_⟩
  · simp only [Span.Inside, Permission.reference]; constructor <;> omega
  · intro i lt
    apply h.contents
    change p.view.base + offset + i < size
    omega

/-- Final observations are indexed by allocation and loan. Recording
the entire view also covers tuple reborrows. -/
structure FinalValue (V : Type) where
  region : Region
  id : Nat
  view : Span
  data : List V

def observe (k : Region) (s : Nat → V) (id : Nat) (p : Permission) : FinalValue V :=
  ⟨k, id, p.view, (List.range p.view.width).map (fun i => s (p.view.base+i))⟩

def releasedId : Operation → Option Nat
  | .release id => some id
  | _ => none

/-- The release event reads the current store before this instruction's
writes. Moves, narrowing and recovery transfer an unresolved obligation. -/
inductive Observed (k : Region) (s : Nat → V) :
    Permissions → List Operation → Permissions → List (FinalValue V) → Prop where
  | nil (base : Permissions) : Observed k s base [] base []
  | pending {ps qs rs : Permissions} {op ops finals} :
      Legal ps op qs → releasedId op = none → Observed k s qs ops rs finals →
      Observed k s ps (op :: ops) rs finals
  | release {ps qs rs : Permissions} {id ops finals p} :
      Legal ps (.release id) qs → p ∈ ps → p.token = .loan id → Observed k s qs ops rs finals →
      Observed k s ps (.release id :: ops) rs (observe k s id p :: finals)

theorem Trace.observe {ops : List Operation} (h : Trace ps ops qs) (k : Region) (s : Nat → V) :
    ∃ finals, Observed k s ps ops qs finals := by
  induction h with
  | nil => exact ⟨[], .nil _⟩
  | cons step _ ih =>
    obtain ⟨finals, later⟩ := ih
    cases step with
    | release mem id ready none =>
      exact ⟨_, .release (.release mem id ready none) mem id later⟩
    | access a => exact ⟨_, .pending (.access a) rfl later⟩
    | borrow a b c d => exact ⟨_, .pending (.borrow a b c d) rfl later⟩
    | activate a b c d => exact ⟨_, .pending (.activate a b c d) rfl later⟩
    | recover a b c d e => exact ⟨_, .pending (.recover a b c d e) rfl later⟩
    | move a b c d e f g => exact ⟨_, .pending (.move a b c d e f g) rfl later⟩

namespace Observed

variable {k : Region} {s : Nat → V} {ops : List Operation} {finals : List (FinalValue V)}

theorem trace (h : Observed k s ps ops qs finals) : Trace ps ops qs := by
  induction h with
  | nil => exact .nil _
  | pending step _ _ ih | release step _ _ _ ih => exact .cons step ih

/-- Exactly the releases produce observations, in the order they occur. -/
theorem ids (h : Observed k s ps ops qs finals) :
    finals.map FinalValue.id = ops.filterMap releasedId := by
  induction h with
  | nil => rfl
  | pending _ none _ ih => simp [none, ih]
  | release _ _ _ _ ih => simp [observe, releasedId, ih]

theorem reads (h : Observed k s ps ops qs finals) {v : FinalValue V} (mem : v ∈ finals) :
    v.region = k ∧ v.data = (List.range v.view.width).map (fun i => s (v.view.base + i)) := by
  induction h with
  | nil => contradiction
  | pending _ _ _ ih => exact ih mem
  | release _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨rfl, rfl⟩
    · exact ih later

/-- A batch of expirations only removes permissions. Every observed
view therefore belongs to a capability held on entry to the batch. -/
theorem released {is : List Nat} (h : Observed k s ps ops qs finals)
    (only : ops = is.map Operation.release) {v : FinalValue V} (mem : v ∈ finals) :
    ∃ p ∈ ps, p.token = .loan v.id ∧ v.view = p.view := by
  induction h generalizing is with
  | nil => contradiction
  | pending _ none _ _ =>
    cases is with
    | nil => contradiction
    | cons i is => cases only; contradiction
  | release step hp token _ ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨_, hp, token, rfl⟩
      · obtain ⟨p, present, same, view⟩ := ih (List.cons.inj only).2 rest
        cases step
        exact ⟨p, (List.mem_filter.mp present).1, same, view⟩

end Observed

end LifetimeLogic
