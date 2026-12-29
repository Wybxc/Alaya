import Alaya.Protocol.Wire
import Alaya.Language.Metatheory.Elaboration.Frontier

/-! Generate small, typed Rust exercises from the *uncompressed*
specification. The Python driver uses the same terms and reason order
when it calls the independent Rust elaborator. -/

open Lean Alaya Alaya.Language.Congruence Alaya.Language.Congruence.Placement

namespace Oracle

-- The shell declares f : A -> A -> A, a b : A in that order.
private def a := Raw.var 1
private def b := Raw.var 0
private def pair (u v : Raw) := Raw.app (.app (.var 2) u) v

private def test : Test String where
  rigid p := p != "auto()"
  fits p x y :=
    match p with
    | "ab" => x == a && y == b
    | "ba" => x == b && y == a
    | _ => true

private def inputs : Nat → List (List String)
  | 0 => [[]]
  | n + 1 => (inputs n).flatMap fun tail => ["ab", "ba", "auto()"].map (· :: tail)

private def examples : List (Raw × Raw) := [
  (a, a), (a, b), (pair a a, pair a b), (pair a a, pair b a),
  (pair a a, pair b b), (pair a b, pair b a), (pair a a, b),
  (pair (pair a b) b, pair (pair a a) a),
  (pair a (pair a b), pair b (pair b a)),
  (pair (pair a b) (pair b a), pair (pair b a) (pair a b))]

private def positions (rs : List (Reason String)) : Json :=
  toJson (rs.map fun r => (r.evidence, Wire.encodeTerm r.lhs, Wire.encodeTerm r.rhs))

private def sample (lhs rhs : Raw) (ps : List String) : Json :=
  let expected := match choices test lhs rhs ps with
    | [] => Json.str "none"
    | [t] => positions t.reasons
    | _ => Json.str "many"
  toJson [Wire.encodeTerm lhs, Wire.encodeTerm rhs, toJson ps, expected]

def suite : Json := toJson (examples.flatMap fun (lhs, rhs) =>
  [1, 2, 3].flatMap fun n =>
    ((inputs n).filter fun ps => ps.contains "auto()").map (sample lhs rhs))

end Oracle

def main : IO Unit := IO.println Oracle.suite.compress
