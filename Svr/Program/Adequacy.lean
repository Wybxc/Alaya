import Svr.Program.Lower
import Svr.Program.Run

/-! The certificate refers to the entire decoded graph, including NLL facts
and proof positions. An error in permission replay has no successful run. -/
namespace Svr.Program
open Svr.Semantics
open Svr.Logic

def Translation.run (t : Translation) (machine : Machine) (s : Store) : Option Store :=
  match t.lower with
  | .error _ => none
  | .ok code => code.erase.exec machine s

theorem Translation.implements {lib : List Provider} (t : Translation) (f : Function)
    (link : Linked lib) (decoded : t.lower = .ok f.body) (checked : f.Correct lib) :
    Implements f.signature.contract (t.run link.machine) := by
  intro s pre
  rw [run, decoded]
  exact f.implements link checked s pre

theorem Translation.reject {t : Translation} {e : String} (err : t.lower = .error e)
    (m : Machine) (s : Store) : t.run m s = none := by
  rw [run, err]

run_meta Alaya.Language.audit [``Translation.implements, ``Translation.reject,
  ``LifetimeLogic.Permissions.released, ``LifetimeLogic.Permissions.suspended,
  ``LifetimeLogic.Permissions.no_live_child, ``LifetimeLogic.Permissions.restored,
  ``Semantics.implements, ``Semantics.refines]

end Svr.Program
