import Alaya.Program.Basic
import Svr.Contract
import Svr.Audit

/-! Compatibility names for the pure Alaya program interface. -/
namespace Svr.Script
abbrev Program := Alaya.Program.Block
export Alaya.Program (wp weakest Checks valid ret abbrevValue establish wp_return wp_let
  wp_establish invoke wp_call localContract wp_local eliminate wp_eliminate branch wp_branch
  cut any_witness reject_cherry_pick no_ignored_assertion missing_return)
end Svr.Script
