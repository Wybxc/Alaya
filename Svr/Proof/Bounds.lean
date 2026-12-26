import Svr.Proof.Quotation
import Alaya.Evidence.Bounds

namespace Svr.Evidence
export Alaya.Evidence (Ordered compile_ordered compiled_complete)

namespace Ordered
export Alaya.Evidence.Ordered (mk result frames steps inBounds rec recOn casesOn)
end Ordered
end Svr.Evidence
