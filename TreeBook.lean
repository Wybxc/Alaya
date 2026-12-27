import Svr.Tree.Registry
import Alaya.Language.Module

namespace TreeBook
open Alaya.Language Svr.TreeRegistry Alaya.Trees
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  let _ ← fromWire {basis := profile}
    (include_str "proofs/trees/program.json")
    (include_str "proofs/trees/evidence.json") `TreeBook.Checked

theorem mirror_twice (A : Type) (t : Tree A) : mirror (mirror t) = t :=
  Checked.mirror_twice A t

theorem mirror_size (A : Type) (t : Tree A) : size (mirror t) = size t :=
  Checked.mirror_size A t

run_meta Alaya.Language.audit [``mirror_twice, ``mirror_size]
#print axioms mirror_size

end TreeBook
