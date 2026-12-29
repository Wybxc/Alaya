import CompilerTest.Selection

namespace CompilerTest.Model.Selection

/-- Matching the same mathematical bound does not make two dictionaries
interchangeable, even when both are implemented by the same Rust type. -/
theorem wrong_trait : meaning .larger instances.combine = none := rfl

/-- A true ghost formula cannot authorize a different runtime function. -/
theorem wrong_target :
    meaning .larger instances.larger
      (dispatch.map fun c => {c with target := Service.first.symbol}) = none := rfl

theorem ambiguous_dispatch :
    meaning .first instances.first (dispatch ++ dispatch) = none := rfl

end CompilerTest.Model.Selection
