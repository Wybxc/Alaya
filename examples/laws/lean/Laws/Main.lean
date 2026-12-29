import Laws.Math.Profile
import Svr.Verify
import Laws.Runtime.Smart
import Laws.Transform.Law
import Laws.Stlc.Profile
import Laws.Tree.Registry

open Alaya.Language

/-- The six environments used by this project's proof modules. -/
def main := Svr.Verify.libraries [
  ("expressions", Laws.Math.profile, #[`Laws.Math.Profile]),
  ("stlc", Laws.Stlc.Registry.profile, #[`Laws.Stlc.Profile]),
  ("substitution", Laws.Transform.lawBasis, #[`Laws.Transform.Law]),
  ("zero", Laws.Runtime.Smart.profile, #[`Laws.Runtime.Smart]),
  ("simplify", Laws.Runtime.lawBasis, #[`Laws.Runtime.Law]),
  ("trees", Laws.Tree.Registry.profile, #[`Laws.Tree.Registry])]
