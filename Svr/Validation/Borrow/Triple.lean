import Svr.Validation.Borrow.Authority

namespace Svr.Borrow.Authority

theorem step_triple {s t : State} {k : Region} {p : Pair} {i : Side} {γ : Name} {a : Action}
    (inv : Tracks k p i s) (ok : step s γ a = .ok t) :
    Triple s (step s γ a) (Tracks k p i) :=
  let after := inv.preserved ok
  Triple.intro ok (inv.identity.trans after.identity.symm) after

run_meta Alaya.Language.audit [``Triple.sound, ``Triple.frame, ``Triple.bind, ``Triple.no_failure, ``step_triple]

end Svr.Borrow.Authority
