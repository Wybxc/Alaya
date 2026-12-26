import Alaya.Examples.Arithmetic
import Svr.Tree.Registry
import Alaya.Protocol.Wire
import Svr.Audit

/-! Acceptance checks at the pinned Alaya boundary. The signatures, term
checker, quotation machinery and Tree extension all come from upstream. -/
namespace Svr.Baseline
open Alaya Alaya.Prelude

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def triples := quote% (fun n : Nat => ∃ k : Nat, n = 3 * k)
def readTriples := readTerm sig 0 [] triples (nat ⇒ᵀ .prop)
def multiples : Nat → Prop := unquote% triples
def correspondence : ClosedCorrespondence I triples (nat ⇒ᵀ .prop) multiples :=
  Correspondence.ofCheck rfl rfl

theorem two : closed I Examples.evenTerm (2 : Nat) ∧ ¬ closed I readTriples (2 : Nat) :=
  Examples.two_not_three

theorem changed : closed I Examples.evenTerm ≠ closed I readTriples :=
  fun h => two.2 (Eq.mp (congrFun h (2 : Nat)) two.1)

theorem original : (quote% (fun n : Nat => ∃ k : Nat, n = 2 * k)) = Inputs.even := rfl

private def inspect (raw : Raw) : Except String RawTy := do
  let (n, input) ← Wire.decode (Wire.encode 0 raw)
  unless n == 0 && input == raw do throw "wrong serialization"
  let c ← (check sig n [] input).mapError Wire.diagnostic
  unless c.term.erase == input do throw "checker changed the input"
  return c.ty.erase

#guard (inspect Inputs.sample).toOption == some (Inputs.L Inputs.B)
#guard match inspect Inputs.badSample with
  | .error e => e == "type: expected List Nat, got List Bool"
  | .ok _ => false

/-- Schema adapted from Alaya/Examples/TreeFacts.lean, Apache-2.0.
Same first-order schema as the original Alaya induction fact. Check
the exact binder positions separately from the reflection elaborator. -/
private def treeLaw : Raw :=
  let a := RawTy.param 0
  let t := RawTy.con "Tree" [a]
  let implies := fun l r => Inputs.bin "Imp" l r
  let leaf := Raw.app (.const "Tree.leaf" [a]) (.var 0)
  let step := Inputs.bin "Tree.node" (.var 1) (.var 0) [a]
  let app := Raw.app (.var 2)
  let base := Inputs.all a (.app (.var 1) leaf)
  let node := Inputs.all t (Inputs.all t
    (implies (app (.var 1)) (implies (app (.var 0)) (app step))))
  Inputs.all (.arr t .prop)
    (implies base (implies node (Inputs.all t (.app (.var 1) (.var 0)))))

#guard TreeRegistry.rules.any fun r =>
  r.id == "Tree.induction" && r.params == 1 && r.statement == treeLaw
#guard (check Trees.sig 1 [] Trees.sizeIR).toOption.isSome
#guard (check sig 1 [] Trees.sizeIR).toOption.isNone
#guard (Examples.evenTerm.lift Trees.embedding).erase == Inputs.even

theorem nonempty (A : Type) (t : Trees.Tree A) : 0 < Trees.size t := by
  cases t with
  | leaf x => rw [Trees.size_leaf]; exact Nat.zero_lt_succ _
  | node l r => rw [Trees.size_node]; exact Nat.zero_lt_succ _

run_meta Svr.audit [``Examples.checkedEven, ``correspondence, ``two, ``changed, ``original, ``nonempty]

end Svr.Baseline
