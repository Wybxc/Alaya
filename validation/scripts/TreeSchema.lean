import Alaya.Examples.TreeFacts
import Svr.Validation.Tree.Registry

open Alaya.Trees

-- Compare the locally reflected binder positions with the upstream schema.
#guard Svr.TreeRegistry.rules.any fun r =>
  r.id == "Tree.induction" && r.params == 1 && r.statement == inductionLaw
