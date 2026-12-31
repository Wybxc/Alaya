import Svr.Logic.Program.Access
import Svr.Logic.MutRef.Field

/-! The operation on a returned reference is an ordinary load or store.
Ending its borrow consumes the restoration wand. It requires no special
machine instruction and recovers the original fields at their addresses. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Field Fields)
open Noel Ghost Jingle.Std Connectives
open scoped Noel.Logic
open LifetimeLogic

variable [m : Model] {E : CoPset} {n : Nat}
  {xs : Fields} {vs : List Int} {x : Field} {v : Int} {i : Nat}

abbrev contents (n : Nat) (xs : Fields) (vs : List Int) :=
  space n ∗ₙ Memory.fields resources xs vs

theorem writeRelease (atField : xs[i]? = some x) (atIndex : vs[i]? = some v)
    (z : Int) (valid : x.type.lo ≤ z ∧ z ≤ x.type.hi) :
    contents n xs vs ⊢ₙ twp world E (.write x z) (fun r =>
      Connectives.pure (Svr.Semantics.Values.get r.observation 0 = z) ∗ₙ contents n xs (vs.set i z)) := by
  refine Complete.trans (BI.sep_mono_right (Memory.lend atField atIndex)) ?_
  refine Complete.trans BI.sep_assoc.mpr ?_
  refine Complete.trans (BI.sep_mono_left (write z valid)) (twp_post_frame world ?_)
  intro r
  refine Complete.trans BI.sep_assoc.mp (BI.sep_mono_right ?_)
  exact Complete.trans BI.sep_assoc.mp (BI.sep_mono_right Borrow.release)

theorem readModifyRelease (atField : xs[i]? = some x) (atIndex : vs[i]? = some v)
    (change : Int → Int) (valid : x.type.lo ≤ change v ∧ change v ≤ x.type.hi) :
    contents n xs vs ⊢ₙ twp world E
      (.seq (.read x) fun before => .write x (change (Svr.Semantics.Values.get before.observation 0))) (fun r =>
        Connectives.pure (Svr.Semantics.Values.get r.observation 0 = change v) ∗ₙ
          contents n xs (vs.set i (change v))) := by
  refine Complete.trans (BI.sep_mono_right (Memory.lend atField atIndex)) ?_
  refine Complete.trans BI.sep_assoc.mpr ?_
  refine Complete.trans (BI.sep_mono_left BI.sep_symm) ?_
  refine Complete.trans BI.sep_assoc.mp ?_
  refine sequence (mode := .total) (Complete.trans (BI.sep_mono_left (read x v)) (twp_frame world _)) ?_
  intro before
  refine BI.pure_elim (Svr.Semantics.Values.get before.observation 0 = v) ?_ fun eq => ?_
  · exact Complete.trans (BI.sep_mono_right BIAffine.drop) (Complete.trans BI.sep_emp.mp
      (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp))
  rw [(BI.pure_emp eq).to_eq,BI.emp_sep.to_eq,eq]
  refine Complete.trans BI.sep_assoc.mpr (Complete.trans (BI.sep_mono_left BI.sep_symm) ?_)
  refine Complete.trans (BI.sep_mono_left (write _ valid)) (twp_post_frame world ?_)
  intro r
  refine Complete.trans BI.sep_assoc.mp (BI.sep_mono_right ?_)
  exact Complete.trans BI.sep_assoc.mp (BI.sep_mono_right Borrow.release)

end Svr.Logic.Spatial
