import Alaya.Syntax.Raw

/-! Optional laws for the boolean comparisons used during replay. -/

namespace Alaya

instance : LawfulBEq RawTy := instLawfulBEq
instance : LawfulBEq RawArgs := instLawfulBEq

deriving instance ReflBEq, LawfulBEq for Raw

end Alaya
