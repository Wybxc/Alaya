import Svr.Proof.Expression
import Alaya.Evidence.Quotation

namespace Svr.Evidence
export Alaya.Evidence (InBounds label inside param operator declare bindProof quoteProof holeFree
  roundtrip_head quote_exact relative_complete same_validator)

namespace InBounds
export Alaya.Evidence.InBounds (mk result parent scope child rec recOn casesOn)
end InBounds
end Svr.Evidence
