import Svr.Proof.Mixed

/-! A successful book check contains actual successful actions for its programs. -/
namespace Svr.Proofs.Review
open Alaya Alaya.Proof Alaya.Proof.Acceptance
open Lean (MetaM Name)

variable {s : Session} {w w' : World} {i : Input} {out : Name}
    {book : Book} {submitted : Option (List Answer)} {result : CheckedModule}

def theoremName (out : Name) (p : Program) : Name :=
  out ++ Name.mkSimple ((p.law.id.splitOn "::").getLast?.getD p.law.id)

theorem first {p : Program} {ps} (head : book.programs = p :: ps)
    (run : Runs s (verifyBook i book submitted out) w result w') :
    ∃ tree action u answer v,
      review i p submitted (theoremName out p) = .ok (tree, action) ∧
      Runs s action u answer v := by
  unfold verifyBook at run
  dsimp only at run
  split at run
  case isFalse =>
    obtain ⟨_, _, err, _⟩ := bind_ok run
    exact (failed err).elim
  obtain ⟨_, _, _, rest⟩ := bind_ok run
  obtain ⟨_, _, loop, _⟩ := bind_ok rest
  rw [head, List.forIn_cons] at loop
  obtain ⟨_, _, body, _⟩ := bind_ok loop
  dsimp only [List.foldl_nil] at body
  split at body
  · rename_i pair ok
    obtain ⟨⟨tree, action⟩, u, selected, continued⟩ := bind_ok body
    cases (pure_ok selected).1
    obtain ⟨answer, v, success, _⟩ := bind_ok continued
    exact ⟨tree, action, u, answer, v, ok, success⟩
  · obtain ⟨_, _, err, _⟩ := bind_ok body
    exact (failed err).elim

end Svr.Proofs.Review
