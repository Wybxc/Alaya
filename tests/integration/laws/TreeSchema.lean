import Support.TreeFacts
import Laws.Tree.Registry

open Support.TreeFacts

-- Compare the locally reflected binder positions with the upstream schema.
#guard Laws.Tree.Registry.rules.any fun r =>
  r.id == "Tree.induction" && r.params == 1 && r.statement == inductionLaw
