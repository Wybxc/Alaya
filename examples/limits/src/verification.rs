//! Public mathematical API. Neither proofs nor contracts require the solver.
use alaya::logic;

include!("laws.rs");

#[logic(id = "limits.cap")]
pub fn cap(a: Int, b: Int, top: Int) -> Prop {
    a <= top && b <= top
}
