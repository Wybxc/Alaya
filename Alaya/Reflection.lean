import Alaya.Reflection.Correspondence
import Alaya.Reflection.Elab
import Alaya.Library.Prelude

/-! Reflection with the default library. Use the bracketed forms to select another library. -/

macro "unquote% " source:term:arg : term => `(unquote%[Alaya.Prelude.lib] $source)
macro "quote% " source:term:arg : term => `(quote%[Alaya.Prelude.lib] $source)
