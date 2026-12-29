import Svr.Validation.Borrow.Interface

/-! This is the one proof of the client. The only callee information in
scope is the public interface. The implementation link comes afterwards. -/
namespace Svr.Borrow.Client

structure Program where
  increment : Nat

def render (p : Program) :=
  "use crate::larger_mut;\n\n/// Requires the maximum to be smaller than i32::MAX.\n" ++
  "#[alaya::requires(p.0 < i32::MAX && p.1 < i32::MAX)]\n" ++
  "#[alaya::ensures(\n" ++
  "    (old(p.0) >= old(p.1) && p.0 == old(p.0) + 1 && p.1 == old(p.1)) ||\n" ++
  "    (old(p.1) >= old(p.0) && p.1 == old(p.1) + 1 && p.0 == old(p.0))\n)]\n" ++
  "pub fn increase_max(p: &mut (i32, i32)) {\n    *larger_mut(p) += " ++
  toString p.increment ++ ";\n}\n"

def source := include_str "../../../examples/borrowing/src/client.rs"
def code : Program := ⟨1⟩
theorem linked : render code = source := by decide +kernel

/-- The continuation requires a checked addition and handles every allowed
final pair. Field selection and the result of the call are both abstract. -/
def wp (program : Program) (callee : Svr.Spec.Contract Pair View) (p : Pair) (K : Pair → Prop) :=
  callee.call p fun r =>
    let z := r.entry + program.increment
    word z ∧ (∃ q, r.ends z q) ∧ ∀ q, r.ends z q → K q

theorem verified : render code = source ∧
    ∀ p, increase.pre p → wp code larger p (increase.post p) := by
  refine ⟨linked, ?_⟩
  rintro p ⟨hp, bound⟩
  refine ⟨hp, ?_⟩
  rintro r ⟨maximal, i, entry, writes, final⟩
  change word (r.entry + 1) ∧ (∃ q, r.ends (r.entry + 1) q) ∧ _
  have range : word (r.entry + 1) := by
    unfold valid word at hp
    unfold maximum at bound maximal
    unfold word
    omega
  refine ⟨range, writes _ range, ?_⟩
  intro q ends
  obtain ⟨_, hq, relation⟩ := final _ _ ends
  refine ⟨hq, ?_⟩
  change Final p i (r.entry + 1) q at relation
  cases i <;> simp only [get, Final] at relation entry <;>
    unfold maximum at maximal ⊢ <;> omega

theorem contract_of_callable (h : larger.Valid) : increase.Valid := by
  intro p hp
  obtain ⟨r, _, _, ⟨q, hq⟩, finish⟩ := larger.call_sound h (verified.2 p hp)
  exact ⟨q, finish q hq⟩

run_meta Alaya.Language.audit [``linked, ``verified, ``contract_of_callable]

end Svr.Borrow.Client
