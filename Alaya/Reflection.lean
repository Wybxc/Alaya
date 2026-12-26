import Alaya.Reflection.Correspondence
import Alaya.Reflection.Elab
import Alaya.Library.Prelude

/-! Reflection with the default library. Use the bracketed forms to select another library. -/

macro "native% " source:term:arg : term => `(native%[Alaya.Prelude.lib] $source)
macro "reify% " source:term:arg : term => `(reify%[Alaya.Prelude.lib] $source)
