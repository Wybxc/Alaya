import AlayaTest.Math.Inputs
import Alaya.Library.Prelude
import Alaya.Module.Linking
import Alaya.Typing.Checker

namespace AlayaTest.Math.Modules
open Alaya Alaya.Prelude

/-- Select only arithmetic and logical declarations in the combined type table. -/
def arithmetic : Library model := ⟨logic ++ arith⟩

def reverseLib : Library model := ⟨logic ++ lists ++ arith⟩

theorem intoLeft : arithmetic.sig.consts ⊆ lib.sig.consts := by
  simp only [Library.sig, arithmetic, lib, List.map_append]
  exact List.subset_append_left _ _

theorem intoRight : arithmetic.sig.consts ⊆ reverseLib.sig.consts := by
  simp only [Library.sig, arithmetic, reverseLib, List.map_append]
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ h

/-- The original proof depends on arithmetic alone. -/
def source := readTerm arithmetic.sig 0 [] Inputs.addZero .prop
theorem original : closed arithmetic.interp source := Nat.add_zero

/-- Restrict each linked interpretation to the actual old interface. -/
theorem left_compatible :
    restrict intoLeft lib.interp = arithmetic.interp := by
  unfold restrict Library.interp
  apply congrArg (Interpretation.mk (s := arithmetic.sig) model)
  funext c
  rcases c with ⟨c, hc⟩
  repeat
    rcases List.mem_cons.mp hc with e | hc
    · subst c; rfl
  exact False.elim (List.not_mem_nil hc)

theorem right_compatible :
    restrict intoRight reverseLib.interp = arithmetic.interp := by
  unfold restrict Library.interp
  apply congrArg (Interpretation.mk (s := arithmetic.sig) model)
  funext c
  rcases c with ⟨c, hc⟩
  repeat
    rcases List.mem_cons.mp hc with e | hc
    · subst c; rfl
  exact False.elim (List.not_mem_nil hc)

theorem reuse {ys : List (Decl types)} (h : arithmetic.sig.consts ⊆ ys)
    (J : Interpretation ⟨types, ys⟩) (hc : restrict h J = arithmetic.interp) :
    closed J (source.promote h) := by
  apply (denote_promote h J Fin.elim0 source (Env.empty (I := J) (η := Fin.elim0))
    (Env.empty (I := restrict h J) (η := Fin.elim0)) (fun v => nomatch v)).mpr
  change closed (restrict h J) source
  rw [hc]
  exact original

theorem linkedLeft : closed lib.interp (source.promote intoLeft) :=
  reuse intoLeft lib.interp left_compatible
theorem linkedRight : closed reverseLib.interp (source.promote intoRight) :=
  reuse intoRight reverseLib.interp right_compatible

end AlayaTest.Math.Modules
