import Svr.Proof.Module

/-! Reconstruct the proof of each statement from its authored program
alone. No receipt files or heuristic search enter this build target. -/
namespace EvidenceBook
open Svr.Proofs

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/authored/program.json") `EvidenceBook.Checked
  unless result.exports.length == 13 do throwError "missing proof from the explicit book"

theorem chain (a b c : Nat) (ab : a = b) (bc : b = c) : a = c :=
  Checked.chain a b c ab bc

theorem apply (p q : Prop) (hp : p) (step : p → q) : q :=
  Checked.apply p q hp step

theorem map_back (A B : Type) (f : A → B) (a b c : A)
    (ab : a = b) (bc : b = c) : f c = f a :=
  Checked.map_back A B f a b c ab bc

theorem lift (p : Prop) (hp : p) : ∀ x : Nat, x = x → p :=
  Checked.lift p hp

theorem forget (test : Nat → Prop) (q : Prop) (h : ∃ n, test n ∧ q) : q :=
  Checked.forget test q h

theorem swap (p q : Prop) (pq : p ∧ q) : q ∧ p :=
  Checked.swap p q pq

theorem package (n : Nat) (test : Nat → Prop) (h : test n) : ∃ x, test x :=
  Checked.package n test h

theorem pointwise (f g : Nat → Int) (same : ∀ n, f n = g n) : f = g :=
  Checked.pointwise f g same

theorem climb (a b c : Int) (ab : a ≤ b) (bc : b ≤ c) : a ≤ c ∧ b ≤ c :=
  Checked.climb a b c ab bc

theorem next (start : Int) : ∃ n, start < n :=
  Checked.next start

theorem reduce (a b : Nat) (h : (fun x => x) a = b) : a = b :=
  Checked.reduce a b h

theorem cases (p q r : Prop) (h : p ∨ q) (l : p → r) (g : q → r) : r ∧ (p ∨ q) :=
  Checked.cases p q r h l g

theorem backwards (T : Type) (a b c : T) (ab : a = b) (bc : b = c) : c = a :=
  Checked.backwards T a b c ab bc

run_meta Svr.audit [``chain, ``apply, ``map_back, ``lift, ``forget, ``swap, ``package, ``pointwise,
  ``climb, ``next, ``reduce, ``cases, ``backwards, ``Checked.cases.accounted]
#print axioms chain
#print axioms pointwise
#print axioms Checked.cases.accounted

end EvidenceBook
