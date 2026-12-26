import Alaya.Examples.ProofExecution
import Svr.Contract
import Svr.Audit

/-! Denotation of finite proof programs. Keep Alaya's two continuations
for fallthrough and return. Contracts close the first one with False.
All variables here denote mathematical values. -/
namespace Svr.Script
open Alaya.Examples

variable {A B V : Type} {K : V → Prop}

abbrev Program := Block
def wp (s : Program V) (K : V → Prop) := Block.obligations s False K

theorem weakest (s : Program V) (K : V → Prop) (P : Prop) :
    (P → Block.Safe s False K) ↔ (P → wp s K) :=
  Block.weakest s False K P

def Checks (c : Contract A B) (body : A → Program B) :=
  ∀ x, c.pre x → wp (body x) (c.post x)

theorem valid {c : Contract A B} {body : A → Program B} (h : Checks c body) : c.Valid :=
  fun x hp => Block.returns _ (h x hp)

def ret (v : V) : Program V := .ret v
def abbrevValue (x : A) (rest : A → Program V) := rest x
def establish (p : Prop) (rest : Program V) : Program V := .seq (.haveFact p) rest

theorem wp_return (v : V) : wp (ret v) K ↔ K v := Iff.rfl
theorem wp_let (x : A) (rest : A → Program V) :
    wp (abbrevValue x rest) K ↔ wp (rest x) K := Iff.rfl
theorem wp_establish (p : Prop) (rest : Program V) :
    wp (establish p rest) K ↔ p ∧ (p → wp rest K) := Iff.rfl

/-- Validity is required at the point of linking. The precondition must
be proved even for a call whose result is discarded. -/
def invoke (c : Contract A B) (cert : c.Valid) (x : A) (rest : B → Program V) : Program V :=
  .seq (.call (c.pre x) (∃ b, c.post x b) (cert x)) (.choose (c.post x) rest)

theorem wp_call (c : Contract A B) (cert : c.Valid) (x : A) (rest : B → Program V) :
    wp (invoke c cert x rest) K ↔ c.call x (fun b => wp (rest b) K) :=
  ⟨fun h => ⟨h.1, (h.2 (cert x h.1)).2⟩,
   fun h => ⟨h.1, fun witness => ⟨witness, h.2⟩⟩⟩

/-- Expose a locally checked contract to its continuation. The enclosing
postcondition has no slot for the local proof or its witnesses. -/
def localContract (c : Contract A B) (body : A → Program B)
    (rest : c.Valid → Program V) : Program V :=
  establish (Checks c body) (.choose (fun _ : PLift c.Valid => True) (fun h => rest h.down))

theorem wp_local (c : Contract A B) (body : A → Program B) (rest : c.Valid → Program V) :
    wp (localContract c body rest) K ↔ Checks c body ∧ ∀ h, wp (rest h) K :=
  ⟨fun h => ⟨h.1, fun v => (h.2 h.1).2 ⟨v⟩ trivial⟩,
   fun h => ⟨h.1, fun checked => ⟨⟨⟨valid checked⟩, trivial⟩, fun v _ => h.2 v.down⟩⟩⟩

/-- Coverage is supplied by a logical eliminator. Multiple applicable arms
all have to work. There is no implicit induction hypothesis here. -/
def eliminate (applies : A → Prop) (_cover : ∃ i, applies i)
    (arm : A → Program V) : Program V := .choose applies arm

theorem wp_eliminate (applies : A → Prop) (cover : ∃ i, applies i) (arm : A → Program V) :
    wp (eliminate applies cover arm) K ↔ ∀ i, applies i → wp (arm i) K :=
  ⟨And.right, And.intro cover⟩

def branch (p : Prop) (cover : p ∨ ¬p) (yes no : Program V) : Program V :=
  .split p cover yes no

theorem wp_branch (p : Prop) (cover : p ∨ ¬p) (yes no : Program V) :
    wp (branch p cover yes no) K ↔ (p → wp yes K) ∧ (¬p → wp no K) := Iff.rfl

/-- The assertion rule used when assembling Alaya derivations. -/
theorem cut (p q : Prop) (steps : p ∧ (p → q)) : q :=
  Block.establishes (establish p (.ret ())) steps

/-- The demonic continuation is essential. An existential alone does not
justify a continuation established only at one preferred value. -/
theorem any_witness (A : Type) (P : A → Prop) (q : Prop)
    (witness : ∃ x, P x) (next : ∀ x, P x → q) : q :=
  Block.establishes (.choose P (fun _ => .ret ())) ⟨witness, next⟩

theorem reject_cherry_pick :
    let c : Contract Unit Bool := ⟨fun _ => True, fun _ _ => True⟩
    let v : c.Valid := fun _ _ => ⟨true, trivial⟩
    ¬ wp (invoke c v () ret) (· = true) := by
  intro c v h
  exact Bool.false_ne_true ((wp_call c v () ret).mp h |>.2 false trivial)

theorem no_ignored_assertion : ¬ wp (establish False (ret ())) (fun _ => True) :=
  fun h => h.1

theorem missing_return : ¬ wp (V := V) .skip K := fun h => h

run_meta Svr.audit [``weakest, ``valid, ``wp_call, ``wp_establish, ``wp_local,
  ``wp_eliminate, ``wp_branch, ``cut, ``any_witness, ``reject_cherry_pick,
  ``no_ignored_assertion, ``missing_return]

end Svr.Script
