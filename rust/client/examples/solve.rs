//! Consume one verifier-owned claim on stdin. Emit only a certificate.
//! This procedure knows a rewrite rule, not a fixed target expression.
use alaya::{Claim, Result, Tactic};
use alaya_examples::surface::strip_zeros;

fn main() -> Result<()> {
    let input = std::io::read_to_string(std::io::stdin()).map_err(|e| e.to_string())?;
    let claim = Claim::decode(&input)?;
    let mut p = Tactic::new(&claim)?;
    while p.raw_goal().bind("Forall").is_ok() {
        p.intro()?;
    }
    strip_zeros(&mut p)?;
    serde_json::to_writer(std::io::stdout(), &p.finish()?).map_err(|e| e.to_string())
}
