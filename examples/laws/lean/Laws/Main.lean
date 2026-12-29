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
  ("stlc", Svr.Stlc.Registry.profile, #[`Laws.Stlc.Profile]),
  ("substitution", Svr.Substitution.lawBasis, #[`Laws.Transform.Law]),
  ("zero", Svr.Owned.Smart.profile, #[`Laws.Runtime.Smart]),
  ("simplify", Svr.Owned.lawBasis, #[`Laws.Runtime.Law]),
  ("trees", Svr.TreeRegistry.profile, #[`Laws.Tree.Registry])]
