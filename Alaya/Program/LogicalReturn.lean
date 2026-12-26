import Alaya.Program.Basic

/-! Returning by proof. Logical witnesses may be abstract even if the
object language has no closed term of their type. All operations here
are in the finite symbolic semantics of Alaya. -/
namespace Alaya.Program

variable {A B : Type}

/-- A Unit theorem has no computational result. -/
theorem theorem_iff (p : Prop) :
    wp (ret ()) (fun _ => p) ↔ p := Iff.rfl

/-- Close a returning branch by establishing its existential goal.
The binder is internal to the block. There is no projection to a value. -/
def conclude (post : B → Prop) : Block B := .choose post ret

theorem conclude_wp (post K : B → Prop) :
    wp (conclude post) K ↔ (∃ r, post r) ∧ ∀ r, post r → K r := Iff.rfl

theorem conclude_post (post : B → Prop) :
    wp (conclude post) post ↔ ∃ r, post r :=
  ⟨And.left, fun h => ⟨h, fun _ hr => hr⟩⟩

/-- Every admissible value is possible, even if there is another proof
of existence giving a different witness. -/
theorem conclude_returns (post : B → Prop) (r : B) :
    Block.Run (conclude post) (.returned r) ↔ post r := by
  constructor
  · intro h
    cases h with
    | choose hr branch => cases branch; exact hr
  · exact fun hr => .choose hr (.ret r)

theorem conclude_fails (post : B → Prop) :
    Block.Run (conclude post) .failed ↔ ¬ ∃ r, post r := by
  constructor
  · intro h
    cases h with
    | choose _ branch => cases branch
    | empty h => exact h
  · exact Block.Run.empty

/-- Semantic completeness for an arbitrary pure relational contract,
including empty result types and preconditions that can never hold. -/
theorem checks_iff (c : Contract A B) :
    Checks c (fun x => conclude (c.post x)) ↔ c.Valid :=
  ⟨valid, fun h x hp => (conclude_post _).mpr (h x hp)⟩

theorem continuation_iff (c : Contract A B) (x : A) (hp : c.pre x)
    (h : c.Valid) (K : B → Prop) :
    wp (conclude (c.post x)) K ↔ c.call x K :=
  ⟨fun w => ⟨hp, w.2⟩, fun w => ⟨h x w.1, w.2⟩⟩

/-- Partial correctness alone cannot justify returning by existence.
The precondition is inhabited, but no execution returns normally. -/
theorem insufficient_for_existence :
    ∃ (c : Contract Unit Empty) (run : Unit → Empty → Prop),
      c.pre () ∧ c.Refines run ∧ ¬ Checks c (fun x => conclude (c.post x)) := by
  let c : Contract Unit Empty := ⟨fun _ => True, fun _ _ => True⟩
  refine ⟨c, fun _ _ => False, trivial, fun _ _ _ h => h.elim, ?_⟩
  intro ok
  obtain ⟨e, _⟩ := valid ok () trivial
  exact nomatch e

/-- An existential does not determine the result of a runtime call. -/
theorem insufficient_for_runtime :
    ∃ (c : Contract Unit Bool) (run : Unit → Bool → Prop),
      Checks c (fun x => conclude (c.post x)) ∧ (∀ x, ∃ b, run x b) ∧ ¬ c.Refines run := by
  let c : Contract Unit Bool := ⟨fun _ => True, fun _ b => b = true⟩
  refine ⟨c, fun _ b => b = false, (checks_iff _).mpr (fun _ _ => ⟨true, rfl⟩),
    fun _ => ⟨false, rfl⟩, ?_⟩
  exact fun h => Bool.false_ne_true (h () false trivial rfl)

end Alaya.Program
