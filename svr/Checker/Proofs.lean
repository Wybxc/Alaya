import Alaya.Language.Cli
import Svr.Runtime.Smart
import Svr.Transform.Law
import Svr.Stlc.Profile
import Svr.Tree.Registry
import Svr.Link.Public

open Alaya.Language

-- Development profiles have no dependency on frozen Rust proof inputs.
-- The acceptance build installs the actual Rust provider in Runtime.Correct.
def main := Cli.libraries [
  ("stlc", Svr.Stlc.Registry.profile, #[`Svr.Stlc.Profile]),
  ("substitution", Svr.Substitution.lawBasis, #[`Svr.Transform.Law]),
  ("zero", Svr.Owned.Smart.profile, #[`Svr.Runtime.Smart]),
  ("simplify", Svr.Owned.lawBasis, #[`Svr.Runtime.Law]),
  ("trees", Svr.TreeRegistry.profile, #[`Svr.Tree.Registry]),
  ("limits", Svr.Limits.profile, #[`Svr.Link.Public])]
