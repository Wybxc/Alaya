import Alaya.Semantics.Denotation

namespace Alaya

set_option genSizeOf false in
/-- A checked proposition, its erasure equation and a Lean proof of its denotation. -/
structure Evidence {s : Signature} (I : Interpretation s) (target : Raw) where
  statement : Term s 0 [] .prop
  faithful : statement.erase = target
  proof : closed I statement

end Alaya
