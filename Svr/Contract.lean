import Alaya.Program.Contract

/-! Program verification and logical clients share the same relation. -/
namespace Svr
export Alaya.Program (Contract)
namespace Contract
export Alaya.Program.Contract (mk pre post rec recOn casesOn Valid Refines valid_of_total call call_sound)
end Contract
end Svr
