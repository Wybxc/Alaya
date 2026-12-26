import Alaya.Library.Arithmetic
import Alaya.Library.List

/-! The default environment combines independently usable libraries. -/

namespace Alaya.Prelude

def types : TypeSig := Lists.listD :: Arithmetic.types
def model : TypeInterp types := Arithmetic.model.extend Lists.listD (fun args => List (args ⟨0, by decide⟩))

def nat {n : Nat} : Ty types n :=
  .con ⟨Arithmetic.natD, by simp [types, Arithmetic.types]⟩ Fin.elim0
def bool {n : Nat} : Ty types n :=
  .con ⟨Booleans.boolD, by simp [types, Arithmetic.types, Booleans.types]⟩ Fin.elim0
def list {n : Nat} (a : Ty types n) : Ty types n :=
  .con ⟨Lists.listD, by simp [types]⟩ (tabulate _ (fun _ => a))

theorem acceptsArithmetic : TypeCompatible (S := Arithmetic.types) (T := types)
    (by simp [types]) Arithmetic.model model :=
  TypeInterp.extend_compatible (d := Lists.listD) Arithmetic.model
    (fun args => List (args ⟨0, by decide⟩))
    (by decide)

theorem acceptsLists : TypeCompatible (S := Lists.types) (T := types)
    (by simp [Lists.types, types]) Lists.model model := by
  rintro ⟨d, hd⟩ args
  obtain rfl := List.mem_singleton.mp hd
  rfl

def logic := HOL.entries model
def arith := Arithmetic.entries.map (Entry.lift acceptsArithmetic)
def lists := Lists.entries.map (Entry.lift acceptsLists)

/-- The default library for unqualified `quote%` and `unquote%`. -/
def lib : Library model := ⟨logic ++ arith ++ lists⟩
abbrev sig := lib.sig
abbrev I := lib.interp

end Alaya.Prelude
