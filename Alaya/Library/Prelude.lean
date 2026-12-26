import Alaya.Library.Arithmetic
import Alaya.Library.List

/-! The default library used by the reflection notation. -/

namespace Alaya.Prelude

/-- Combine the logic, arithmetic and list entries in one library. -/
def lib : Library model := ⟨logic ++ arith ++ lists⟩
abbrev sig := lib.sig
abbrev I := lib.interp

end Alaya.Prelude
