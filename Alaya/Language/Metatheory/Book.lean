import Alaya.Language.Metatheory.SequenceReview

/-! A successful book check contains actual successful actions for its programs. -/
namespace Alaya.Language.Review
open Alaya Alaya.Proof Alaya.Proof.Acceptance
open Lean (MetaM Name)

variable {s : Session} {w w' : World} {i : Input} {out : Name}
    {book : Book} {submitted : Option (List Answer)} {result : CheckedModule}

theorem first {p : Program} {ps} (head : book.programs = p :: ps)
    (run : Runs s (verifyBook i book submitted out) w result w') :
    ∃ tree action u answer v,
      review i p submitted (theoremName out p) = .ok (tree, action) ∧
      Runs s action u answer v := by
  obtain ⟨_, steps, _⟩ := sequence run
  rw [head] at steps
  cases steps with
  | cons ready success _ => exact ⟨_, _, _, _, _, ready, success⟩

end Alaya.Language.Review
