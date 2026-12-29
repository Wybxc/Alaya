import BorrowTest.Borrow.Observation
import LifetimeLogic.Noel

namespace BorrowTest.Borrow.Authority

instance : LifetimeLogic.Authority.Located State where
  region := State.region
  Failure := Fault

abbrev Resource := LifetimeLogic.Authority.Resource State
abbrev Spatial := LifetimeLogic.Authority.Spatial State
export LifetimeLogic.Authority (own wp post exclusive inhabit strong adequate Triple)

namespace Triple
export LifetimeLogic.Authority.Triple (intro sound frame mono bind no_failure)
end Triple

run_meta Alaya.Language.audit [``exclusive, ``inhabit, ``strong, ``adequate]

end BorrowTest.Borrow.Authority
