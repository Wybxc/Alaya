import Svr.Logic.Program.Access
import Svr.Logic.MutRef.Field
import Noel.Carol.Tactics
import Alaya.Language.Audit

/-! Use a borrowed field across two physical operations, then close the loan. -/
namespace SvrTest.ProofMode
open Svr.Logic.Spatial Svr.Semantics.Boundary
open Svr.Semantics (Fields Field)
open Noel Noel.Carol Jingle.BI Jingle.Std
open scoped Noel.Logic

variable [Model] {xs : Fields} {vs : List Int} {i : Nat} {x : Field} {v : Int}

theorem changeOne (atField : xs[i]? = some x) (readValue : vs[i]? = some v)
    (w : Int) (fits : x.type.lo ≤ w ∧ w ≤ x.type.hi) (n : Nat) (R : SpatialProp) (E : CoPset) :
    (space n ∗ₙ Svr.Logic.Memory.fields resources xs vs) ∗ₙ R ⊢ₙ
      twp world E (.seq (.write x w) fun _ => .read x) (fun r =>
        Connectives.pure (r.observation.get 0 = w) ∗ₙ
          (space n ∗ₙ Svr.Logic.Memory.fields resources xs (vs.set i w)) ∗ₙ R) := by
  iintro ⟨⟨Hstack, Hxs⟩, HR⟩
  ihave Hloan := Svr.Logic.Memory.lend atField readValue $$ Hxs
  isimp only [LifetimeLogic.Borrow.during] at Hloan
  icases Hloan with ⟨Hx, Hclose⟩
  wp_apply (Svr.Logic.Spatial.write (x := x) (v := v) (n := n) (E := E) w fits)
    using [Hstack Hx] as u ⟨%hu, Hstack, Hx⟩
  fail_if_success wp_apply (Svr.Logic.Spatial.read (E := E) x v) using [Hx] as stale Hbad
  wp_apply (Svr.Logic.Spatial.read (E := E) x w) using [Hx] as r ⟨%hr, Hx⟩
  iframe HR Hstack
  isplitr [Hclose Hx]
  · ipureintro
    exact hr
  isimp only [LifetimeLogic.Borrow.restore] at Hclose
  iapply Hclose
  iframe

run_meta Alaya.Language.audit [``changeOne]
end SvrTest.ProofMode
