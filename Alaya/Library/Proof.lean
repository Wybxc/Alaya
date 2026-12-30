import Alaya.Library.Collections
import Alaya.Proof.Quote

/-! An explicit rule catalog for the standalone verifier. The client sees the
object-language schemas, and can only reference the subset the caller allows. -/

namespace Alaya.Proof

namespace Catalog

theorem listInduction (A : Type) (P : List A → Prop) (nil : P [])
    (step : ∀ x xs, P xs → P (x :: xs)) : ∀ xs, P xs :=
  List.rec (motive := P) nil step

theorem recurseNil (A B : Type) (base : B) (step : A → List A → B → B) :
    Collections.recurse A B base step [] = base := rfl
theorem recurseCons (A B : Type) (base : B) (step : A → List A → B → B) (x : A) (xs : List A) :
    Collections.recurse A B base step (x :: xs) =
      step x xs (Collections.recurse A B base step xs) := rfl

-- State overloaded operations with the exact native binding used in the IR.
theorem nilAppend (A : Type) (xs : List A) : List.append [] xs = xs := rfl
theorem consAppend (A : Type) (x : A) (xs ys : List A) :
    List.append (x :: xs) ys = x :: List.append xs ys := rfl
theorem appendAssoc (A : Type) (xs ys zs : List A) :
    List.append (List.append xs ys) zs = List.append xs (List.append ys zs) :=
  List.append_assoc _ _ _
theorem appendNil (A : Type) (xs : List A) : List.append xs [] = xs :=
  List.append_nil _
theorem reverseCons (A : Type) (x : A) (xs : List A) :
    List.reverse (x :: xs) = List.append (List.reverse xs) [x] := List.reverse_cons
theorem lengthCons (A : Type) (x : A) (xs : List A) :
    List.length (x :: xs) = Nat.succ (List.length xs) := rfl
theorem filterCons (A : Type) (p : A → Bool) (x : A) (xs : List A) :
    List.filter p (x :: xs) =
      Booleans.choose _ (x :: List.filter p xs) (List.filter p xs) (p x) := List.filter_cons

theorem boolInduction (P : Bool → Prop) (t : P true) (f : P false) : ∀ b, P b
  | true => t
  | false => f
theorem yes (A : Type) (a b : A) : Booleans.choose A a b true = a := rfl
theorem no (A : Type) (a b : A) : Booleans.choose A a b false = b := rfl

theorem leRefl (n : Nat) : Nat.le n n := Nat.le_refl n
theorem leStep (n m : Nat) : Nat.le n m → Nat.le n (Nat.succ m) := Nat.le_succ_of_le
theorem succLe (n m : Nat) : Nat.le n m → Nat.le (Nat.succ n) (Nat.succ m) := Nat.succ_le_succ
theorem intAddZero (n : Int) : Int.add n (Int.ofNat 0) = n := Int.add_zero n
theorem intLeRefl (n : Int) : Int.le n n := Int.le_refl n
theorem intLeTrans (a b c : Int) : Int.le a b → Int.le b c → Int.le a c :=
  fun h k => Int.le_trans h k
theorem ltOne (n : Int) : Int.lt n (Int.add n (Int.ofNat 1)) := Int.lt_add_one_iff.mpr (Int.le_refl n)
theorem leOfLt (a b : Int) : Int.lt a b → Int.le a b := fun h => Int.le_of_lt h
theorem leCases (a b : Int) (P : Prop) (left : Int.le a b → P) (right : Int.lt b a → P) : P := by
  by_cases h : a ≤ b
  · exact left h
  · exact right (Int.lt_of_not_ge h)

def rules : List Rule := [
  rule%[Collections.lib] "List.induction" listInduction,
  rule%[Collections.lib] "List.recurse_nil" recurseNil,
  rule%[Collections.lib] "List.recurse_cons" recurseCons,
  rule%[Collections.lib] "True.intro" True.intro,
  rule%[Collections.lib] "Nat.add_zero" Nat.add_zero,
  rule%[Collections.lib] "Nat.zero_add" Nat.zero_add,
  rule%[Collections.lib] "Nat.add_comm" Nat.add_comm,
  rule%[Collections.lib] "Int.add_zero" intAddZero,
  rule%[Collections.lib] "List.nil_append" nilAppend,
  rule%[Collections.lib] "List.cons_append" consAppend,
  rule%[Collections.lib] "List.append_assoc" appendAssoc,
  rule%[Collections.lib] "List.append_nil" appendNil,
  rule%[Collections.lib] "List.map_nil" List.map_nil,
  rule%[Collections.lib] "List.map_cons" List.map_cons,
  rule%[Collections.lib] "List.reverse_nil" List.reverse_nil,
  rule%[Collections.lib] "List.reverse_cons" reverseCons,
  rule%[Collections.lib] "List.length_nil" List.length_nil,
  rule%[Collections.lib] "List.length_cons" lengthCons,
  rule%[Collections.lib] "List.filter_nil" List.filter_nil,
  rule%[Collections.lib] "List.filter_cons" filterCons,
  rule%[Collections.lib] "Bool.induction" boolInduction,
  rule%[Collections.lib] "Bool.cases_true" yes,
  rule%[Collections.lib] "Bool.cases_false" no,
  rule%[Collections.lib] "Nat.le_refl" leRefl,
  rule%[Collections.lib] "Nat.le_step" leStep,
  rule%[Collections.lib] "Nat.succ_le_succ" succLe,
  rule%[Collections.lib] "Int.le_refl" intLeRefl,
  rule%[Collections.lib] "Int.le_trans" intLeTrans,
  rule%[Collections.lib] "Int.lt_add_one" ltOne,
  rule%[Collections.lib] "Int.le_of_lt" leOfLt,
  rule%[Collections.lib] "Int.le_cases" leCases
]

def standard : Environment :=
  ⟨Integers.types, Integers.model, Collections.lib, ``Collections.lib, rules⟩

end Catalog
end Alaya.Proof
