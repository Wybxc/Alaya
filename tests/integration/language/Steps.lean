import Alaya.Language.Checking.Module

namespace Steps
open Alaya.Language
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

run_meta do
  let _ ← explicitBook {basis := Standard.profile}
    (include_str "../../../target/alaya/books/steps.json") `Steps.Checked

theorem chain (a b c d : Int) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d :=
  Checked.chain a b c d ab bc cd

theorem strict (a b c : Int) (ab : a ≤ b) (bc : b < c) : a < c ∧ b < c :=
  Checked.strict a b c ab bc

theorem map_back (A B : Type) (f : A → B) (a b c : A)
    (ab : a = b) (bc : b = c) : f c = f a :=
  Checked.map_back A B f a b c ab bc

theorem lift (p : Prop) (h : p) : ∀ n : Nat, n = n → p := Checked.lift p h

theorem pointwise (f g : Nat → Int) (h : ∀ n, f n = g n) : f = g :=
  Checked.pointwise f g h

theorem reduce (a b : Nat) (h : (fun x => x) a = b) : a = b := Checked.reduce a b h

theorem decide (p q r : Prop) (yes : p → q) (no : ¬p → r) (to_q : r → q) : q :=
  Checked.decide p q r yes no to_q

run_meta audit [``chain, ``strict, ``map_back, ``lift, ``pointwise, ``reduce, ``decide,
  ``Checked.map_back.accounted, ``Checked.decide.accounted]
end Steps
