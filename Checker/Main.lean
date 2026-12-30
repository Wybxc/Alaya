import Svr.Verify
import Alaya.BI.Basis

/-- Standard host for proof modules and executable Rust programs. -/
def main := Svr.Verify.libraries [("bi", Alaya.BI.profile, #[`Alaya.BI.Basis])]
