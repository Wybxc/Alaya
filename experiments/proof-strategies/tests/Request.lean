import Alaya.Library.Proof
import Alaya.Protocol.Proof

/-! Example verifier. The solver only gets a JSON copy of this request.
Run with `lake env lean --run experiments/proof-strategies/tests/Request.lean` after building the checker. -/
open Alaya

def request : Proof.Claim := {
  name := "erase_right_zeros"
  allowed := ["Nat.add_zero"]
  target := quote%[Collections.lib] (∀ x y : Nat, (x + 0) * ((y + 0) + 0) = x * y)
}

def main : IO Unit := IO.println (Proof.Protocol.encodeClaim request).compress
