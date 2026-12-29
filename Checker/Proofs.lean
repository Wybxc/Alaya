import Svr.Verify
import Svr.Validation.Runtime.Smart
import Svr.Validation.Transform.Law
import Svr.Validation.Stlc.Profile
import Svr.Validation.Tree.Registry
import Svr.Validation.Limits.Public

open Alaya.Language

-- Development profiles have no dependency on frozen Rust proof inputs.
-- The acceptance build installs the actual Rust provider in Runtime.Correct.
def main := Svr.Verify.libraries [
  ("stlc", Svr.Stlc.Registry.profile, #[`Svr.Validation.Stlc.Profile]),
  ("substitution", Svr.Substitution.lawBasis, #[`Svr.Validation.Transform.Law]),
  ("zero", Svr.Owned.Smart.profile, #[`Svr.Validation.Runtime.Smart]),
  ("simplify", Svr.Owned.lawBasis, #[`Svr.Validation.Runtime.Law]),
  ("trees", Svr.TreeRegistry.profile, #[`Svr.Validation.Tree.Registry]),
  ("limits", Svr.Limits.profile, #[`Svr.Validation.Limits.Public])]
