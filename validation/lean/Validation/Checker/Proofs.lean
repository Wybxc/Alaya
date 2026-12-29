import Validation.Math.Profile
import Svr.Verify
import Validation.Runtime.Smart
import Validation.Transform.Law
import Validation.Stlc.Profile
import Validation.Tree.Registry
import Validation.Limits.Public

open Alaya.Language

-- Development profiles have no dependency on frozen Rust proof inputs.
-- The acceptance build installs the actual Rust provider in Runtime.Correct.
def main := Svr.Verify.libraries [
  ("expressions", Validation.Math.profile, #[`Validation.Math.Profile]),
  ("stlc", Svr.Stlc.Registry.profile, #[`Validation.Stlc.Profile]),
  ("substitution", Svr.Substitution.lawBasis, #[`Validation.Transform.Law]),
  ("zero", Svr.Owned.Smart.profile, #[`Validation.Runtime.Smart]),
  ("simplify", Svr.Owned.lawBasis, #[`Validation.Runtime.Law]),
  ("trees", Svr.TreeRegistry.profile, #[`Validation.Tree.Registry]),
  ("limits", Svr.Limits.profile, #[`Validation.Limits.Public])]
