import Svr.Link.Assemble
import Svr.Model.Selection

namespace LimitProvider
open Svr.Limits

def header := include_str "proofs/limits/public/api.json"
def source := include_str "../examples/limits/src/implementation.rs"
def dispatch := include_str "../examples/limits/src/lib.rs"

run_meta do
  let _ ← verifyProvider header source dispatch

open Svr.Model.Selection

def program : Implementation.Program :=
  (Implementation.parse source).toOption.get (by rfl)

/-- A value call carries the returned machine word and the implementation's
selected interpretation of the trait clause. It transfers no loan. -/
def Combines (d : Dictionary) (f : Client.Fn) : Prop :=
  d.footprint = .value ∧ ∃ accepts, meaning .combine d = some accepts ∧
    ∀ x y, Client.word x → Client.word y → Client.word (f x y) ∧ accepts x y (f x y)

private theorem of_provider {v : Revision} {f : Client.Fn} (h : Client.Implements v f) :
    Combines instances.combine f := by
  refine ⟨rfl, _, combine_meaning, ?_⟩
  intro x y hx hy
  obtain ⟨law, word⟩ := h x y
  refine ⟨word hx hy, ?_⟩
  cases v with
  | bounds => exact law
  | exact => exact law.2

theorem combined : Combines instances.combine (Implementation.run program) :=
  of_provider VerifiedProvider.2.2

run_meta Alaya.Language.audit [``combined]
#print axioms combined
#print axioms Svr.Limits.VerifiedProvider

end LimitProvider
