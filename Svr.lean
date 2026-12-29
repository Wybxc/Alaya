import Svr.Rust
import Svr.Semantics
import Svr.Logic
import Svr.VC
import Svr.Spec
import Svr.Link
import Svr.Protocol
import Svr.Verification
import Svr.Verify

/-! Self-verified Rust. The verifier joins the executable language, program
semantics and proof language. Program certificates are checked against the original control flow. -/
