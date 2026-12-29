import Svr.Verify
import Svr.ProofMode.Basis

/-- Standard host for proof modules and executable Rust programs. -/
def main := Svr.Verify.libraries [("bi", Svr.ProofMode.profile, #[`Svr.ProofMode.Basis])]
