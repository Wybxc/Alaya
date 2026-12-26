import Lean.Elab.Deriving.ToExpr
import Alaya.Syntax.Raw

namespace Alaya

deriving instance Lean.ToExpr for RawTy, RawArgs
deriving instance Lean.ToExpr for Raw

end Alaya
